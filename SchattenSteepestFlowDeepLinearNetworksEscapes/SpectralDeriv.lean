/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import SchattenSteepestFlowDeepLinearNetworksEscapes.LayerNorm

/-!
# Differentiability of spectral functions

A function `f` of one variable with `f 0 = 0` and a continuous derivative on `[0, ∞)` acts on the singular
values of a matrix. The resulting map of matrices is strictly differentiable at every matrix. This replaces
the Daleckii–Krein theorem in Section 4 of the written proof: `f` is approximated by odd polynomials, for
which the map is a polynomial, and the error is a map with a small Lipschitz constant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-- A map that can be approximated by strictly differentiable maps, up to errors with small Lipschitz
constants near the point, is strictly differentiable. -/
theorem exists_strict_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x : E}
    (H : ∀ ε > (0 : ℝ), ∃ (g : E → F) (D : E →L[ℝ] F), HasStrictFDerivAt g D x ∧
      ∀ᶠ q : E × E in 𝓝 (x, x), ‖(f q.1 - g q.1) - (f q.2 - g q.2)‖ ≤ ε * ‖q.1 - q.2‖) :
    ∃ D : E →L[ℝ] F, HasStrictFDerivAt f D x := by
  have hs : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose g D hD hg using fun n : ℕ => H _ (hs n)
  have hcmp : ∀ m n : ℕ, ‖D m - D n‖ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    intro m n
    refine ((hD m).hasFDerivAt.sub (hD n).hasFDerivAt).le_of_lip' (by positivity) ?_
    have h1 : Tendsto (fun y : E => (y, x)) (𝓝 x) (𝓝 (x, x)) := (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [h1.eventually (hg m), h1.eventually (hg n)] with y h2 h3
    have h4 : (g m - g n) y - (g m - g n) x = ((f y - g n y) - (f x - g n x)) - ((f y - g m y) - (f x - g m x)) := by
      simp only [Pi.sub_apply]; abel
    rw [h4, add_mul, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add h3 h2)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq D := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) (fun n m N hn hm => ?_) (by
      simpa using hlim.const_mul 2)
    rw [dist_eq_norm]
    refine (hcmp n m).trans ?_
    have h1 : ∀ k : ℕ, N ≤ k → 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun k hk => by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    linarith [h1 n hn, h1 m hm]
  obtain ⟨D₀, hD₀⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨D₀, .of_isLittleO ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc0
  obtain ⟨n, hn1, hn2⟩ := ((hD₀.eventually (Metric.ball_mem_nhds D₀ (show 0 < c / 4 by positivity))).and
    (hlim.eventually (gt_mem_nhds (show 0 < c / 4 by positivity)))).exists
  rw [dist_eq_norm] at hn1
  filter_upwards [hg n, (hD n).isLittleO.def (show 0 < c / 4 by positivity)] with q h1 h2
  have h3 := (D n - D₀).le_of_opNorm_le hn1.le (q.1 - q.2)
  calc ‖f q.1 - f q.2 - D₀ (q.1 - q.2)‖
      = ‖((f q.1 - g n q.1) - (f q.2 - g n q.2)) + (g n q.1 - g n q.2 - D n (q.1 - q.2)) + (D n - D₀) (q.1 - q.2)‖ := by
        rw [_root_.sub_apply]; congr 1; abel
    _ ≤ c / 4 * ‖q.1 - q.2‖ + c / 4 * ‖q.1 - q.2‖ + c / 4 * ‖q.1 - q.2‖ :=
        (norm_add₃_le).trans (add_le_add (add_le_add (h1.trans (by gcongr)) h2) h3)
    _ ≤ _ := by nlinarith [norm_nonneg (q.1 - q.2)]

variable {m n : ℕ}

theorem sfun_congr {f g : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (hfg : ∀ i, i < svdK A → f (sval A i) = g (sval A i)) :
    sfun f A = sfun g A := by
  unfold sfun
  congr 1
  funext i
  exact hfg i i.2

theorem sfun_add (f g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : sfun (fun x => f x + g x) A = sfun f A + sfun g A :=
  dec_add _ _ _ _

theorem sfun_smul (c : ℝ) (f : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : sfun (fun x => c * f x) A = c • sfun f A :=
  dec_smul _ _ _ _

theorem sfun_sub (f g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : sfun (fun x => f x - g x) A = sfun f A - sfun g A := by
  have h1 := sfun_add f (fun x => (-1) * g x) A
  rw [sfun_smul, neg_one_smul] at h1
  rw [sub_eq_add_neg, ← h1]
  exact sfun_congr fun i _ => by ring

theorem sfun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    sfun (fun x => ∑ i ∈ s, f i x) A = ∑ i ∈ s, sfun (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold sfun dec
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← sfun_add]
    exact sfun_congr fun i _ => Finset.sum_insert ha

/-- Odd powers. -/
theorem sfun_odd_pow (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : sfun (fun x => x ^ (2 * k + 1)) A = A * (Aᵀ * A) ^ k := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, pow_zero, Matrix.mul_one]
    exact svd_eq A
  | succ k ih =>
    have h1 : Aᵀ * A = dec (svdV A) (fun i : Fin (svdK A) => sval A i * sval A i) (svdV A) := by
      conv_lhs => rw [← svd_eq A]
      rw [dec_transpose, dec_mul_dec (svdU_orth A)]
    rw [pow_succ, ← Matrix.mul_assoc, ← ih, h1]
    unfold sfun
    rw [dec_mul_dec (svdV_orth A)]
    congr 1
    funext i
    ring

/-- The map of matrices, as a map of arrays of entries. -/
def smap (f : ℝ → ℝ) (A : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ := sfun f (Matrix.of A)

theorem contDiff_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ} {N : WithTop ℕ∞}
    {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiff ℝ N fun x => A x i j) (hB : ∀ i j, ContDiff ℝ N fun x => B x i j) (i : Fin m) (j : Fin l) :
    ContDiff ℝ N fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

theorem contDiff_smap_odd (k : ℕ) {N : WithTop ℕ∞} : ContDiff ℝ N (smap (m := m) (n := n) fun x => x ^ (2 * k + 1)) := by
  have h0 : ∀ i j, ContDiff ℝ N fun A : Fin m → Fin n → ℝ => (Matrix.of A) i j := fun i j => by
    simp only [Matrix.of_apply]; fun_prop
  have h1 : ∀ k i j, ContDiff ℝ N fun A : Fin m → Fin n → ℝ => (((Matrix.of A)ᵀ * Matrix.of A) ^ k : Matrix (Fin n) (Fin n) ℝ) i j := by
    intro k
    induction k with
    | zero => intro i j; simp only [pow_zero]; exact contDiff_const
    | succ k ih =>
      intro i j
      simp only [pow_succ]
      exact contDiff_mul_entries ih (fun i j => contDiff_mul_entries (fun i j => by
        simp only [Matrix.transpose_apply]; exact h0 _ _) h0 i j) i j
  have h2 : (smap (m := m) (n := n) fun x => x ^ (2 * k + 1)) =
      fun A i j => (Matrix.of A * ((Matrix.of A)ᵀ * Matrix.of A) ^ k) i j := by
    funext A; unfold smap; rw [sfun_odd_pow]
  rw [h2]
  exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_mul_entries h0 (h1 k) i j

theorem norm_le_nF (A : Matrix (Fin m) (Fin n) ℝ) : ‖(fun i j => A i j : Fin m → Fin n → ℝ)‖ ≤ nF A :=
  (pi_norm_le_iff_of_nonneg (nF_nonneg A)).2 fun i => (pi_norm_le_iff_of_nonneg (nF_nonneg A)).2 fun j => abs_entry_le_nF A i j

theorem nF_le_norm (A : Matrix (Fin m) (Fin n) ℝ) : nF A ≤ √((m : ℝ) * n) * ‖(fun i j => A i j : Fin m → Fin n → ℝ)‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), frob_eq_sum]
  calc ∑ i, ∑ j, A i j * A i j ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖(fun i j => A i j : Fin m → Fin n → ℝ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (fun j => A i j) j).trans (norm_le_pi_norm (fun i j => A i j : Fin m → Fin n → ℝ) i)) 2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- An odd polynomial whose derivative is close to that of `f`. -/
theorem exists_odd_approx {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Ici 0)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R,
      |(f a - ∑ k ∈ Finset.range N, c k * a ^ (2 * k + 1)) - (f b - ∑ k ∈ Finset.range N, c k * b ^ (2 * k + 1))| ≤
        ε * |a - b| := by
  have h1 : ContinuousOn (fun y => f' √y) (Icc 0 (R ^ 2)) :=
    hf'.comp Real.continuous_sqrt.continuousOn fun y _ => Real.sqrt_nonneg y
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 (R ^ 2) _ h1 ε hε
  refine ⟨P.natDegree + 1, fun k => P.coeff k / (2 * k + 1), fun a ha b hb => ?_⟩
  have hd : ∀ x ∈ Icc (0 : ℝ) R, HasDerivWithinAt
      (fun x => f x - ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k / (2 * k + 1) * x ^ (2 * k + 1))
      (f' x - P.eval (x ^ 2)) (Icc 0 R) x := by
    intro x hx
    refine ((hf x hx.1).sub ?_).hasDerivWithinAt
    rw [Polynomial.eval_eq_sum_range]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h2 := (hasDerivAt_pow (2 * k + 1) x).const_mul (P.coeff k / (2 * k + 1))
    convert h2 using 1
    push_cast
    rw [← pow_mul]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have h3 := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε) hd (fun x hx => by
    have h4 := hP (x ^ 2) ⟨sq_nonneg _, pow_le_pow_left₀ hx.1 hx.2 2⟩
    rw [Real.sqrt_sq hx.1, abs_sub_comm] at h4
    exact h4.le) hb ha
  exact h3

/-- **Spectral functions are strictly differentiable.** -/
theorem exists_strict_smap {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Ici 0)) (G₀ : Fin m → Fin n → ℝ) :
    ∃ D : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℝ), HasStrictFDerivAt (smap f) D G₀ := by
  refine exists_strict_of_approx fun ε hε => ?_
  set R : ℝ := nF (Matrix.of G₀) + 1 with hR
  have hR0 : 0 < R := by have := nF_nonneg (Matrix.of G₀); linarith
  set K : ℝ := √((m : ℝ) * n) + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N, c, hc⟩ := exists_odd_approx hf0 hf hf' hR0 (show 0 < ε / K by positivity)
  set g : ℝ → ℝ := fun x => ∑ k ∈ Finset.range N, c k * x ^ (2 * k + 1) with hg
  have hgs : ∀ A : Fin m → Fin n → ℝ, smap g A = ∑ k ∈ Finset.range N, c k • smap (fun x => x ^ (2 * k + 1)) A := by
    intro A
    unfold smap
    rw [hg, sfun_sum]
    exact Finset.sum_congr rfl fun k _ => sfun_smul _ _ _
  have hgd : ContDiff ℝ 1 (smap (m := m) (n := n) g) := by
    have : smap (m := m) (n := n) g = fun A => ∑ k ∈ Finset.range N, c k • smap (fun x => x ^ (2 * k + 1)) A := funext hgs
    rw [this]
    exact ContDiff.sum fun k _ => (contDiff_smap_odd k).const_smul _
  refine ⟨smap g, fderiv ℝ (smap g) G₀, hgd.contDiffAt.hasStrictFDerivAt one_ne_zero, ?_⟩
  have hcont : Continuous fun A : Fin m → Fin n → ℝ => nF (Matrix.of A) := by
    simp only [nF_eq]
    exact continuous_schatten (p := 2) (by norm_num)
  have hnear : ∀ᶠ A : Fin m → Fin n → ℝ in 𝓝 G₀, nF (Matrix.of A) < R :=
    hcont.tendsto G₀ |>.eventually (gt_mem_nhds (by linarith))
  rw [nhds_prod_eq]
  filter_upwards [hnear.prod_mk hnear] with q hq
  set u : ℝ → ℝ := fun x => f (min x R) - g (min x R) with hu
  have hu0 : u 0 = 0 := by
    simp only [hu, min_eq_left hR0.le, hf0, hg]
    simp
  have hlip := sfun_lipschitz hu0 (show 0 ≤ ε / K by positivity) (fun a b ha hb => by
    have h1 := hc (min a R) ⟨le_min ha hR0.le, min_le_right _ _⟩ (min b R) ⟨le_min hb hR0.le, min_le_right _ _⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_min_sub_min_le_max a R b R |>.trans (by simp)) (Matrix.of q.1) (Matrix.of q.2)
  have hsm : ∀ A : Fin m → Fin n → ℝ, nF (Matrix.of A) < R → sfun u (Matrix.of A) = sfun f (Matrix.of A) - sfun g (Matrix.of A) := by
    intro A hA
    rw [← sfun_sub]
    refine sfun_congr fun i _ => ?_
    have : sval (Matrix.of A) i ≤ R := by
      have h2 := sval_le_schatten (p := 2) (by norm_num) (Matrix.of A) i
      rw [← nF_eq] at h2
      linarith
    simp only [hu, min_eq_left this]
  rw [hsm _ hq.1, hsm _ hq.2] at hlip
  calc ‖(smap f q.1 - smap g q.1) - (smap f q.2 - smap g q.2)‖
      ≤ nF ((sfun f (Matrix.of q.1) - sfun g (Matrix.of q.1)) - (sfun f (Matrix.of q.2) - sfun g (Matrix.of q.2))) :=
        norm_le_nF _
    _ ≤ _ := hlip
    _ ≤ ε / K * (√((m : ℝ) * n) * ‖q.1 - q.2‖) := by gcongr; exact nF_le_norm (Matrix.of q.1 - Matrix.of q.2)
    _ ≤ ε / K * (K * ‖q.1 - q.2‖) := by gcongr; linarith
    _ = _ := by field_simp

end SchattenSteepestFlowDeepLinearNetworksEscapes
