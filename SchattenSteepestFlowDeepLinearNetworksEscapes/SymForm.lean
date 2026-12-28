/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SchattenSteepestFlowDeepLinearNetworksEscapes.DirDeriv
public import SchattenSteepestFlowDeepLinearNetworksEscapes.EarlyMonotone

/-!
# The symmetric structure of the linearised early flow

Let `S` be the derivative of the gradients `W ↦ (G_l(W))_l` (the second derivative of `⟨M, P(W)⟩`) and `T`
the derivative of the early velocity field where all gradients are nonzero and this derivative exists. Both
numbers `⟨S a, b⟩` and `⟨S a, T b⟩` are symmetric in `a` and `b`. Under a local lower bound for the pairing
of gradient and velocity differences with constant `c`, `⟨S a, T a⟩` is at least `c * |T a| ^ 2`;
`LevelRepel.level_coercive` supplies a positive constant `c` on positive levels under `RankCond`. The written
proof does not use this structure; it serves the repelling argument that replaces its Lemma 5.2.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

theorem line_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {T : E →L[ℝ] F} {y : E} (hT : HasFDerivAt f T y) (X : E) : HasDerivAt (fun τ : ℝ => f (y + τ • X)) (T X) 0 := hT.hasLineDerivAt X

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The entry `(i, j)` of a matrix, given as an array, as a linear functional. -/
def matL {m n : ℕ} (i : Fin m) (j : Fin n) : (Fin m → Fin n → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)

theorem matL_apply {m n : ℕ} (i : Fin m) (j : Fin n) (X : Fin m → Fin n → ℝ) : matL i j X = X i j := rfl

/-- The entry `(l, i, j)` of the weights as a linear functional. -/
def entryL (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) : Layers h →L[ℝ] ℝ :=
  (matL i j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun l : Fin L => Fin (h l.succ) → Fin (h l.castSucc) → ℝ) l)

theorem entryL_apply (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (X : Layers h) : entryL l i j X = X l i j := rfl

/-- The sum of the Frobenius inner products of all layers. -/
def ipL (h : Fin (L + 1) → ℕ) : Layers h →L[ℝ] Layers h →L[ℝ] ℝ :=
  ∑ l : Fin L, ∑ i : Fin (h l.succ), ∑ j : Fin (h l.castSucc), (entryL l i j).smulRight (entryL l i j)

theorem ipL_apply (X Y : Layers h) : ipL h X Y = ∑ l, frob (lay X l) (lay Y l) := by
  simp only [ipL, _root_.sum_apply, frob_eq_sum, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, entryL_apply, lay, Matrix.of_apply]

theorem ipL_symm (X Y : Layers h) : ipL h X Y = ipL h Y X := by
  rw [ipL_apply, ipL_apply]; exact Finset.sum_congr rfl fun l _ => frob_comm _ _

theorem ipL_self (X : Layers h) : ipL h X X = ∑ l, nF (lay X l) ^ 2 := by
  rw [ipL_apply]; exact Finset.sum_congr rfl fun l _ => (nF_sq _).symm

theorem norm_sq_le_ipL (X : Layers h) : 1 * ‖X‖ ^ 2 ≤ ipL h X X := by
  rw [one_mul, ← Real.le_sqrt (norm_nonneg _) (by rw [ipL_self]; positivity)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => (norm_le_nF (lay X l)).trans ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [ipL_self]
  exact Finset.single_le_sum (f := fun l => nF (lay X l) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)

/-- The gradients of `⟨M, P⟩` in all layers, as weights. -/
def gradL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : Layers h := fun l i j => grad M W l i j

theorem lay_gradL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    lay (gradL M W) l = grad M W l := rfl

theorem contDiff_gradL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {N : WithTop ℕ∞} :
    ContDiff ℝ N (gradL (h := h) M) := contDiff_pi.2 fun l => contDiff_grad M l

/-- The second derivative of `⟨M, P⟩`, as the derivative of the gradients. -/
def hessL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (y : Layers h) : Layers h →L[ℝ] Layers h := fderiv ℝ (gradL M) y

theorem hasFDerivAt_gradL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (y : Layers h) :
    HasFDerivAt (gradL M) (hessL M y) y := ((contDiff_gradL (N := 1) M).differentiable one_ne_zero y).hasFDerivAt

theorem contDiff_hessL (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : ContDiff ℝ 1 (hessL (h := h) M) :=
  (contDiff_gradL (N := 2) M).fderiv_right (by norm_num)

theorem contDiff_align (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {N : WithTop ℕ∞} :
    ContDiff ℝ N fun W : Layers h => frob M (net W) := by
  simp only [frob_eq_sum, net_eq_pre]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pre _ _ _)

/-- `gradL` is the gradient. -/
theorem hasFDerivAt_align (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    HasFDerivAt (fun W : Layers h => frob M (net W)) (ipL h (gradL M W)) W := by
  have h1 := ((contDiff_align (N := 1) (h := h) M).differentiable one_ne_zero W).hasFDerivAt
  have h2 : fderiv ℝ (fun W : Layers h => frob M (net W)) W = ipL h (gradL M W) := by
    refine ContinuousLinearMap.ext fun X => ?_
    have h3 : HasDerivAt (fun s : ℝ => W + s • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add W
    have h4 := (show HasFDerivAt (fun W : Layers h => frob M (net W)) _ (W + (0 : ℝ) • X) by simpa using h1).comp_hasDerivAt (0 : ℝ) h3
    have h5 := hasDerivAt_pot M 0 (W := fun s : ℝ => W + s • X) (X := X) (t := 0) fun l i j =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 l) i) j
    simp only [pot_zero] at h5
    rw [h4.unique h5, dpot, ipL_apply]
    simp only [zero_smul, add_zero, res_zero, lay_gradL]
  rw [← h2]; exact h1

theorem hessL_symm (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (y a b : Layers h) :
    ipL h (hessL M y a) b = ipL h (hessL M y b) a := by
  have h1 : HasFDerivAt (fun W => ipL h (gradL M W)) ((ipL h).comp (hessL M y)) y :=
    (ipL h).hasFDerivAt.comp y (hasFDerivAt_gradL M y)
  exact second_derivative_symmetric (fun W => hasFDerivAt_align M W) h1 a b

variable {m n : ℕ}

/-- The dual norm is differentiable at nonzero matrices, and its gradient is the steepest direction. -/
theorem hasFDerivAt_dnorm {p : ℝ≥0} (hp : 1 < p) {G : Fin m → Fin n → ℝ} (hG : Matrix.of G ≠ 0)
    {A : (Fin m → Fin n → ℝ) →L[ℝ] ℝ} (hA : ∀ X, A X = frob (Matrix.of X) (sdir p (Matrix.of G))) :
    HasFDerivAt (fun G : Fin m → Fin n → ℝ => dnorm p (Matrix.of G)) A G := by
  refine .of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun G : Fin m → Fin n → ℝ => nF (sdir p (Matrix.of G) - sdir p (Matrix.of G))) G := by
    simp only [sub_self]; exact continuousAt_const
  set k : ℝ := √((m : ℝ) * n) + 1 with hk
  have hk0 : 0 < k := by positivity
  have h1 : ∀ᶠ G' : Fin m → Fin n → ℝ in 𝓝 G, nF (sdir p (Matrix.of G') - sdir p (Matrix.of G)) < c / k := by
    have h2 : ContinuousAt (fun G : Matrix (Fin m) (Fin n) ℝ => sdir p G) (Matrix.of G) :=
      (continuousOn_sdir hp).continuousAt (isOpen_compl_singleton.mem_nhds hG)
    have h3 : ContinuousAt (fun X : Matrix (Fin m) (Fin n) ℝ => nF (sdir p X - sdir p (Matrix.of G))) (Matrix.of G) := by
      have h4 : Continuous fun X : Matrix (Fin m) (Fin n) ℝ => nF X := by
        simp only [nF_eq]; exact continuous_schatten (p := 2) (by norm_num)
      exact (h4.continuousAt).comp (h2.sub continuousAt_const)
    have h5 : nF (sdir p (Matrix.of G) - sdir p (Matrix.of G)) < c / k := by rw [sub_self, nF_zero]; positivity
    exact h3.eventually (gt_mem_nhds h5)
  filter_upwards [h1] with G' h2
  have e1 : A (G' - G) = frob (Matrix.of G' - Matrix.of G) (sdir p (Matrix.of G)) := hA _
  have l1 : 0 ≤ dnorm p (Matrix.of G') - dnorm p (Matrix.of G) - A (G' - G) := by
    rw [e1, frob_sub_left, (sdir_spec (coe_gt hp) (Matrix.of G)).2]
    linarith [frob_le_dnorm (coe_gt hp) (Matrix.of G') (sdir_spec (coe_gt hp) (Matrix.of G)).1]
  have l2 : dnorm p (Matrix.of G') - dnorm p (Matrix.of G) - A (G' - G) ≤
      frob (Matrix.of G' - Matrix.of G) (sdir p (Matrix.of G') - sdir p (Matrix.of G)) := by
    rw [e1, frob_sub_right, frob_sub_left _ _ (sdir p (Matrix.of G')), (sdir_spec (coe_gt hp) (Matrix.of G')).2]
    linarith [frob_le_dnorm (coe_gt hp) (Matrix.of G) (sdir_spec (coe_gt hp) (Matrix.of G')).1]
  rw [Real.norm_of_nonneg l1]
  have h6 : nF (Matrix.of G' - Matrix.of G) ≤ k * ‖G' - G‖ :=
    (nF_le_norm (Matrix.of G' - Matrix.of G)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc _ ≤ _ := l2
    _ ≤ nF (Matrix.of G' - Matrix.of G) * nF (sdir p (Matrix.of G') - sdir p (Matrix.of G)) := frob_le_nF _ _
    _ ≤ (k * ‖G' - G‖) * (c / k) := by
        have := nF_nonneg (sdir p (Matrix.of G') - sdir p (Matrix.of G))
        gcongr
    _ = _ := by field_simp

theorem dirL_critical {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h}
    (hy : y ∈ criticalSet p M) (l : Fin L) : grad M y l ≠ 0 ∧ dirL p M y l = y l := by
  obtain ⟨⟨X, h1⟩, h2⟩ := hy l
  have h3 : grad M y l ≠ 0 := by
    intro h0
    rw [layerPairing_eq, h0, frob_zero_left] at h1
    exact h1 rfl
  refine ⟨h3, ?_⟩
  obtain ⟨h4, h5⟩ := (isSteepest_iff_dnorm (coe_gt hp) _ _ l _).1 h2
  have h6 := eq_sdir (coe_gt hp) ENNReal.coe_ne_top h3 h4 h5
  exact h6.symm

theorem eventually_grad_ne {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h} (hG : ∀ l, grad M y l ≠ 0) :
    ∀ᶠ W : Layers h in 𝓝 y, ∀ l, grad M W l ≠ 0 :=
  eventually_all.2 fun l => (continuous_grad_right M l).continuousAt.eventually_ne (hG l)

/-- **Symmetry of the mixed form `⟨hessL a, T b⟩`.** -/
theorem hess_dir_symm {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h}
    (hG : ∀ l, grad M y l ≠ 0) {T : Layers h →L[ℝ] Layers h} (hT : HasFDerivAt (fun W => dirL p M W) T y) (a b : Layers h) :
    ipL h (hessL M y a) (T b) = ipL h (hessL M y b) (T a) := by
  set v : Layers h := dirL p M y with hv
  set f : Layers h → ℝ := fun W => ∑ l, dnorm p (grad M W l) - ipL h (gradL M W) v with hf
  set f' : Layers h → Layers h →L[ℝ] ℝ := fun W => ((ipL h).flip (dirL p M W - v)).comp (hessL M W) with hf'
  have h1 : ∀ᶠ W in 𝓝 y, HasFDerivAt f (f' W) W := by
    filter_upwards [eventually_grad_ne hG] with W hW
    have h2 : ∀ l, HasFDerivAt (fun W : Layers h => dnorm p (grad M W l))
        ((∑ i, ∑ j, dirL p M W l i j • entryL l i j).comp (hessL M W)) W := by
      intro l
      set A : (Fin (h l.succ) → Fin (h l.castSucc) → ℝ) →L[ℝ] ℝ :=
        ∑ i, ∑ j, dirL p M W l i j • matL i j with hA
      have h3 : HasFDerivAt (fun G : Fin (h l.succ) → Fin (h l.castSucc) → ℝ => dnorm p (Matrix.of G)) A (gradL M W l) := by
        refine hasFDerivAt_dnorm hp (hW l) fun X => ?_
        simp only [hA, _root_.sum_apply, frob_eq_sum, _root_.smul_apply, smul_eq_mul, matL_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      have h4 := h3.comp W ((hasFDerivAt_pi'.1 (hasFDerivAt_gradL M W)) l)
      refine HasFDerivAt.congr_fderiv h4 (ContinuousLinearMap.ext fun X : Layers h => ?_)
      simp only [hA, ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply]
      rfl
    have h5 := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => h2 l
    have h6 : HasFDerivAt (fun W => ipL h (gradL M W) v) (((ipL h).flip v).comp (hessL M W)) W :=
      ((ipL h).flip v).hasFDerivAt.comp W (hasFDerivAt_gradL M W)
    have h7 := h5.sub h6
    refine HasFDerivAt.congr_fderiv h7 (ContinuousLinearMap.ext fun X : Layers h => ?_)
    simp only [hf', ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.flip_apply,
      map_sub, _root_.smul_apply, smul_eq_mul, entryL_apply]
    congr 1
    rw [ipL_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [frob_eq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h8 : HasFDerivAt (fun W => (ipL h).flip (dirL p M W - v)) ((ipL h).flip.comp T) y :=
    (ipL h).flip.hasFDerivAt.comp y (hT.sub_const v)
  have h9 : HasFDerivAt (hessL M) (fderiv ℝ (hessL M) y) y :=
    ((contDiff_hessL M).differentiable one_ne_zero y).hasFDerivAt
  have h10 := h8.clm_comp h9
  have h11 := second_derivative_symmetric_of_eventually h1 h10 b a
  have h12 : ∀ c d : Layers h, (((ContinuousLinearMap.compL ℝ (Layers h) (Layers h) ℝ) ((ipL h).flip (dirL p M y - v))).comp
      (fderiv ℝ (hessL M) y) + ((ContinuousLinearMap.compL ℝ (Layers h) (Layers h) ℝ).flip (hessL M y)).comp ((ipL h).flip.comp T)) c d =
      ipL h (hessL M y d) (T c) := by
    intro c d
    rw [hv, sub_self, map_zero, map_zero, ContinuousLinearMap.zero_comp]
    rw [_root_.add_apply, _root_.add_apply, _root_.zero_apply, _root_.zero_apply, zero_add]
    rfl
  rw [h12, h12] at h11
  exact h11

/-- A bound for difference quotients passes to the derivatives. -/
theorem hess_dir_coercive {p : ℝ≥0} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h}
    {T : Layers h →L[ℝ] Layers h} (hT : HasFDerivAt (fun W => dirL p M W) T y) {c : ℝ}
    (hc : ∀ᶠ W in 𝓝 y, c * ipL h (dirL p M W - dirL p M y) (dirL p M W - dirL p M y) ≤
      ipL h (gradL M W - gradL M y) (dirL p M W - dirL p M y)) (a : Layers h) :
    c * ipL h (T a) (T a) ≤ ipL h (hessL M y a) (T a) := by
  have s1 := (hT.hasLineDerivAt a).tendsto_slope_zero
  have s2 := ((hasFDerivAt_gradL M y).hasLineDerivAt a).tendsto_slope_zero
  have hc2 : Continuous fun q : Layers h × Layers h => ipL h q.1 q.2 := (ipL h).continuous₂
  have t1 := ((hc2.tendsto _).comp (s1.prodMk_nhds s1)).const_mul c
  have t2 := (hc2.tendsto _).comp (s2.prodMk_nhds s1)
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  have h1 : Tendsto (fun t : ℝ => y + t • a) (𝓝[≠] 0) (𝓝 y) := by
    have : Tendsto (fun t : ℝ => y + t • a) (𝓝 0) (𝓝 (y + (0 : ℝ) • a)) := (by fun_prop : Continuous fun t : ℝ => y + t • a).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually hc] with t ht
  simp only [Function.comp_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  have h2 : 0 ≤ t⁻¹ * t⁻¹ := mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ht h2]

end SchattenSteepestFlowDeepLinearNetworksEscapes
