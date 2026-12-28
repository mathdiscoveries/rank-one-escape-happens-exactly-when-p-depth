/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SchattenSteepestFlowDeepLinearNetworksEscapes.UniqueAE
public import SchattenSteepestFlowDeepLinearNetworksEscapes.DirDeriv

/-!
# Solutions with nonzero gradients

For `1 < p < ∞`, along a solution of the early flow whose layer gradients never vanish on `[0, ∞)`, the
velocity is a continuous function of the weights. So the differential equation holds at every time `t ≥ 0`,
with derivatives from the right.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

theorem IsAC.hasDerivWithinAt {f g : ℝ → ℝ} (hf : IsAC f) (hg : ContinuousOn g (Ici 0))
    (h : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), deriv f t = g t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Ici t) t := by
  have h1 : ∀ u ∈ Ici t, f u = f t + ∫ x in t..u, g x := by
    intro u hu
    have h2 := (hf.on ht hu).integral_deriv_eq_sub
    have h3 : ∫ x in t..u, deriv f x = ∫ x in t..u, g x := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Ici] at h
      filter_upwards [h] with x hx hxm
      rw [uIoc_of_le hu] at hxm
      exact hx (ht.trans hxm.1.le)
    rw [← h3, h2]; ring
  have hc : ContinuousOn g (Ici t) := hg.mono (Ici_subset_Ici.2 ht)
  have h4 : HasDerivWithinAt (fun u => ∫ x in t..u, g x) (g t) (Ici t) t := by
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t) IntervalIntegrable.refl ?_ ?_
    · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t
    · exact (hc t self_mem_Ici).mono Ioi_subset_Ici_self
  refine ((h4.const_add (f t)).congr h1 (h1 t self_mem_Ici))

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Where the gradients do not vanish the velocity depends continuously on the weights. -/
theorem continuousAt_dirL {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h}
    (hG : ∀ l, grad M y l ≠ 0) : ContinuousAt (fun W : Layers h => dirL p M W) y := by
  refine continuousAt_pi.2 fun l => ?_
  have h1 : ContinuousAt (fun G : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ => sdir p G) (grad M y l) :=
    (continuousOn_sdir hp).continuousAt (isOpen_compl_singleton.mem_nhds (hG l))
  exact h1.comp (f := fun W : Layers h => grad M W l) (continuous_grad_right M l).continuousAt

/-- The differential equation at every time. -/
theorem GFlow.hasDerivWithinAt {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt W (dirL p M (W t)) (Ici t) t := by
  have hp1 := coe_gt hp
  have hc : ContinuousOn W (Ici 0) := (hW.speed hp1).continuousOn (zero_lt_one.trans hp1).ne'
  have hv : ContinuousOn (fun s => dirL p M (W s)) (Ici 0) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := fun W : Layers h => dirL p M W) (continuousAt_dirL hp (hG s hs)) (hc s hs)
  refine hasDerivWithinAt_pi.2 fun l => hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => ?_
  refine IsAC.hasDerivWithinAt (g := fun s => dirL p M (W s) l i j) (hW.1.entry l i j) ?_ ?_ ht
  · have hc3 : Continuous fun X : Layers h => X l i j := by fun_prop
    exact hc3.comp_continuousOn hv
  · filter_upwards [hW.2, ae_restrict_mem measurableSet_Ici] with s h1 h2
    have h3 := early_velocity hp (h1 l) (hG s h2 l)
    exact congrFun (congrFun h3 i) j

theorem dirL_smul {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {a : ℝ} (ha : 0 < a) (W : Layers h) :
    dirL p M (a • W) = dirL p M W := by
  funext l
  have h1 : grad M (a • W) l = a ^ (L - 1) • grad M W l := grad_smul M a W l
  have hb : 0 < a ^ (L - 1) := by positivity
  rw [dirL, dirL, h1]
  by_cases h0 : grad M W l = 0
  · rw [h0, smul_zero]
  · have h2 : a ^ (L - 1) • grad M W l ≠ 0 := smul_ne_zero hb.ne' h0
    symm
    refine eq_sdir (coe_gt hp) ENNReal.coe_ne_top h2 (sdir_spec (coe_gt hp) _).1 ?_
    rw [dnorm_smul (coe_gt hp) hb.le, frob_smul_left, (sdir_spec (coe_gt hp) _).2]

end SchattenSteepestFlowDeepLinearNetworksEscapes
