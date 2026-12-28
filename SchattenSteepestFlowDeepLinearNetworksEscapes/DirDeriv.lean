/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SpectralDeriv
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Young
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Minor

/-!
# The velocity field near weights with regular gradients

For finite `p > 1` and weights where every layer gradient is nonzero, the early velocity field
`W ↦ (Φ_p(G_l(W)))_l` is strictly differentiable if `p ≤ 2`, or if every layer gradient there attains a
common rank bound `r` that bounds its rank at all weights (for instance, the positive rank of the target).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-- `f` has a strict derivative at `x`. -/
def SD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : Prop := ∃ D : E →L[ℝ] F, HasStrictFDerivAt f D x

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E}

theorem SD.mul {f g : E → ℝ} (hf : SD f x) (hg : SD g x) : SD (fun y => f y * g y) x :=
  let ⟨_, h1⟩ := hf; let ⟨_, h2⟩ := hg; ⟨_, h1.mul h2⟩

theorem SD.sum {ι : Type*} {s : Finset ι} {f : ι → E → F} (hf : ∀ i ∈ s, SD (f i) x) : SD (fun y => ∑ i ∈ s, f i y) x := by
  classical
  choose! D hD using hf
  exact ⟨_, HasStrictFDerivAt.fun_sum hD⟩

theorem SD.pi {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : E → (i : ι) → F i} (hf : ∀ i, SD (fun y => f y i) x) : SD f x := by
  choose D hD using hf
  exact ⟨_, hasStrictFDerivAt_pi.2 hD⟩

theorem SD.apply {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : E → (i : ι) → F i} (hf : SD f x) (i : ι) : SD (fun y => f y i) x := by
  obtain ⟨D, hD⟩ := hf
  exact ⟨_, hasStrictFDerivAt_pi'.1 hD i⟩

theorem SD.comp {f : F → G} {g : E → F} (hf : SD f (g x)) (hg : SD g x) : SD (fun y => f (g y)) x :=
  let ⟨_, h1⟩ := hf; let ⟨_, h2⟩ := hg; ⟨_, h1.comp x h2⟩

theorem SD.rpow_inv {f : E → ℝ} (hf : SD f x) (h0 : 0 < f x) (c : ℝ) : SD (fun y => (f y ^ c)⁻¹) x := by
  have h1 : SD (fun u : ℝ => (u ^ c)⁻¹) (f x) :=
    ⟨_, (((Real.contDiffAt_rpow_const (n := 1) (p := c) (Or.inl h0.ne')).inv
      (Real.rpow_pos_of_pos h0 _).ne')).hasStrictFDerivAt one_ne_zero⟩
  exact h1.comp hf

theorem SD.congr {f g : E → F} (hf : SD f x) (hfg : f =ᶠ[𝓝 x] g) : SD g x :=
  let ⟨_, h1⟩ := hf; ⟨_, h1.congr_of_eventuallyEq hfg⟩

theorem _root_.ContDiff.sd {f : E → F} (hf : ContDiff ℝ 1 f) : SD f x :=
  ⟨_, hf.contDiffAt.hasStrictFDerivAt one_ne_zero⟩

end

/-- The power `x ^ a`, cut off smoothly below `m`. -/
def cutPow (a m x : ℝ) : ℝ := Real.smoothTransition ((2 * x - m) / m) * x ^ a

theorem cutPow_eq {a m x : ℝ} (hm : 0 < m) (hx : m ≤ x) : cutPow a m x = x ^ a := by
  unfold cutPow
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_div_iff₀ hm]; linarith

theorem cutPow_zero {a m x : ℝ} (hm : 0 < m) (hx : x ≤ m / 2) : cutPow a m x = 0 := by
  unfold cutPow
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le

theorem contDiff_cutPow {a m : ℝ} (hm : 0 < m) : ContDiff ℝ 1 (cutPow a m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (m / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy using cutPow_zero hm (le_of_lt hy)
  · have hx : 0 < x := by linarith
    refine ContDiffAt.mul ?_ (Real.contDiffAt_rpow_const (Or.inl hx.ne'))
    exact (Real.smoothTransition.contDiff.contDiffAt).comp x (by fun_prop)

variable {m n : ℕ}

theorem frob_sfun (f : ℝ → ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    frob G (sfun f G) = ∑ i : Fin (svdK G), sval G i * f (sval G i) := frob_svd G _

/-- The steepest direction in terms of any function that agrees with the power at the singular values. -/
theorem sdir_eq_smul_sfun {p : ℝ≥0} (hp : 1 < p) {f : ℝ → ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hf : ∀ i, i < svdK G → f (sval G i) = sval G i ^ (1 / ((p : ℝ) - 1))) :
    sdir p G = (frob G (sfun f G) ^ (1 / (p : ℝ)))⁻¹ • sfun f G := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : sfun f G = sfun (fun x => x ^ (1 / ((p : ℝ) - 1))) G := sfun_congr hf
  rw [sdir, ite_eq_right ENNReal.coe_ne_top, toReal_nn, h1, frob_sfun]
  congr 3
  rw [sum_sval_svd G (f := fun x => x ^ ((p : ℝ) / (p - 1))) (Real.zero_rpow (by positivity))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := svdK_pos G i.2
  nth_rewrite 2 [← Real.rpow_one (sval G i)]
  rw [← Real.rpow_add h2]
  congr 1
  field_simp
  ring

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem contDiff_grad (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) {N : WithTop ℕ∞} :
    ContDiff ℝ N fun W : Layers h => (fun i j => grad M W l i j : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [grad, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun k _ => (ContDiff.sum fun k' _ => (contDiff_suf _ _ _).mul contDiff_const).mul (contDiff_pre _ _ _)

theorem continuous_grad_right (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) :
    Continuous fun W : Layers h => grad M W l :=
  continuous_pi fun i => continuous_pi fun j => ((continuous_apply j).comp ((continuous_apply i).comp
    (contDiff_grad (N := 1) M l).continuous))

theorem sd_dir_of_eventually {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {y : Layers h} {l : Fin L}
    (hG : grad M y l ≠ 0) {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Ici 0)) (hev : ∀ᶠ W : Layers h in 𝓝 y, ∀ i, i < svdK (grad M W l) →
      f (sval (grad M W l) i) = sval (grad M W l) i ^ (1 / ((p : ℝ) - 1))) :
    SD (fun W : Layers h => dirL p M W l) y := by
  have h1 : SD (fun W : Layers h => (fun i j => grad M W l i j : Fin (h l.succ) → Fin (h l.castSucc) → ℝ)) y := (contDiff_grad M l).sd
  have h2 : SD (fun W : Layers h => smap f (fun i j => grad M W l i j)) y :=
    SD.comp (exists_strict_smap hf0 hf hf' _) h1
  have h3 : SD (fun W : Layers h => frob (grad M W l) (sfun f (grad M W l))) y := by
    simp only [frob_eq_sum]
    exact SD.sum fun i _ => SD.sum fun j _ => ((h1.apply i).apply j).mul ((h2.apply i).apply j)
  have h4 : 0 < frob (grad M y l) (sfun f (grad M y l)) := by
    rw [frob_sfun]
    have hk : 0 < svdK (grad M y l) := svdK_pos_of_ne hG
    refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    rw [hev.self_of_nhds i i.2]
    have := svdK_pos (grad M y l) i.2
    positivity
  have h5 := h3.rpow_inv h4 (1 / (p : ℝ))
  have h6 : SD (fun W : Layers h => (fun i j => (frob (grad M W l) (sfun f (grad M W l)) ^ (1 / (p : ℝ)))⁻¹ *
      smap f (fun i j => grad M W l i j) i j : Fin (h l.succ) → Fin (h l.castSucc) → ℝ)) y :=
    SD.pi fun i => SD.pi fun j => h5.mul ((h2.apply i).apply j)
  refine h6.congr ?_
  filter_upwards [hev] with W hW
  unfold dirL
  rw [sdir_eq_smul_sfun hp hW]
  rfl

/-- **The velocity field is strictly differentiable.** -/
theorem strict_dirL {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {y : Layers h}
    (hG : ∀ l, grad M y l ≠ 0) (hc : p ≤ 2 ∨ ∀ l, svdK (grad M y l) = r ∧ ∀ W : Layers h, svdK (grad M W l) ≤ r) :
    ∃ T : Layers h →L[ℝ] Layers h, HasStrictFDerivAt (fun W => dirL p M W) T y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine SD.pi fun l => ?_
  rcases hc with hc | hc
  · have hp3 : (p : ℝ) ≤ 2 := by exact_mod_cast hc
    have ha : 1 ≤ 1 / ((p : ℝ) - 1) := by rw [le_div_iff₀ hp2]; linarith
    refine sd_dir_of_eventually hp M (hG l) (f := fun x => x ^ (1 / ((p : ℝ) - 1)))
      (f' := fun x => 1 / ((p : ℝ) - 1) * x ^ (1 / ((p : ℝ) - 1) - 1)) (Real.zero_rpow (by positivity))
      (fun x _ => Real.hasDerivAt_rpow_const (Or.inr ha)) ?_ (Eventually.of_forall fun W i _ => rfl)
    exact (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  · obtain ⟨h1, h2⟩ := hc l
    have hr : 0 < r := h1 ▸ svdK_pos_of_ne (hG l)
    have h3 : 0 < sval (grad M y l) (r - 1) := svdK_pos _ (by omega)
    set m := sval (grad M y l) (r - 1) / 2 with hm
    have hm0 : 0 < m := by positivity
    have hC := contDiff_cutPow (a := 1 / ((p : ℝ) - 1)) hm0
    refine sd_dir_of_eventually hp M (hG l) (f := cutPow (1 / ((p : ℝ) - 1)) m) (f' := deriv (cutPow (1 / ((p : ℝ) - 1)) m))
      (cutPow_zero hm0 (by positivity)) (fun x _ => (hC.differentiable one_ne_zero x).hasDerivAt)
      (hC.continuous_deriv le_rfl).continuousOn ?_
    have hcont : Continuous fun W : Layers h => sval (grad M W l) (r - 1) :=
      (continuous_sval _).comp (continuous_grad_right M l)
    filter_upwards [(hcont.tendsto y).eventually (lt_mem_nhds (show m < sval (grad M y l) (r - 1) by linarith))] with W hW i hi
    exact cutPow_eq hm0 (hW.le.trans (sval_antitone _ (by have := h2 W; omega)))

end SchattenSteepestFlowDeepLinearNetworksEscapes
