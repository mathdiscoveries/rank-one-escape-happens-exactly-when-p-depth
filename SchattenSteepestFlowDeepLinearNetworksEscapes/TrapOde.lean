/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Chebyshev
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapAngles
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Smooth

/-!
# The decay of the angles

For `L ≥ 2`, finite `p > 1`, a `PairTarget` with `s₁ > s₂ > 0`, and an early-flow solution with all gradients
nonzero on `[0, ∞)` whose rescaled curve `scaled W` is `Trapped` at `s₂`, the two endpoint projections and the
hidden differences of `uh` and `bh` satisfy, in the variable `log t` and up to `o(ang)`, the linear system of
Lemma 7.3 of the written proof. All its modes but one decay at least like `t⁻²`, and the remaining mode grows;
this gives `ang = O(t ^ (-2 + η))` for every `η > 0` along the given solution, the analogue of
Lemma 7.4 of the written proof for the propagated columns.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

/-- The derivative of an absolutely continuous function whose derivative is almost everywhere a continuous function. -/
theorem IsAC.hasDerivAt_of_ae {f g : ℝ → ℝ} (hf : IsAC f) (hg : ContinuousOn g (Ici 0))
    (h : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), deriv f t = g t) {t : ℝ} (ht : 0 < t) : HasDerivAt f (g t) t := by
  have h1 : ∀ u, 0 ≤ u → f u = f 0 + ∫ x in (0 : ℝ)..u, g x := by
    intro u hu
    have h2 := (hf.on le_rfl hu).integral_deriv_eq_sub
    have h3 : ∫ x in (0 : ℝ)..u, deriv f x = ∫ x in (0 : ℝ)..u, g x := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Ici] at h
      filter_upwards [h] with x hx hxm
      rw [uIoc_of_le hu] at hxm
      exact hx hxm.1.le
    rw [← h3, h2]; ring
  have h2 : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds ht)
  have h3 : IntervalIntegrable g volume 0 t := (hg.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have h4 : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have h5 := (intervalIntegral.integral_hasDerivAt_right h3 h4 h2).const_add (f 0)
  exact h5.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun u hu => h1 u hu.le)

/-- The scalar comparison behind the decay: `A` is the square of the growing mode, `B` the sum of the squares of the
decaying modes. -/
theorem decay_scalar {A B a b : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hB : ∀ t, 0 ≤ B t) (hA : ∀ t, 0 ≤ A t)
    (hA0 : Tendsto A atTop (𝓝 0)) (hB0 : Tendsto B atTop (𝓝 0))
    (hAd : ∀ᶠ t in atTop, HasDerivAt A (t⁻¹ * a t) t) (hBd : ∀ᶠ t in atTop, HasDerivAt B (t⁻¹ * b t) t)
    (ha : ∀ ε > 0, ∀ᶠ t in atTop, c * A t - ε * (A t + B t) ≤ a t) (hb : ∀ ε > 0, ∀ᶠ t in atTop, b t ≤ -4 * B t + ε * (A t + B t))
    {η : ℝ} (hη : 0 < η) : (fun t => A t + B t) =O[atTop] fun t => t ^ (-4 + η) := by
  set ε := min (min c 4 / 2) (η / 2) with hεdef
  have hm : 0 < min c 4 := lt_min hc (by norm_num)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 2 * ε ≤ c := by have := min_le_left (min c 4 / 2) (η / 2); have := min_le_left c 4; linarith
  have hε2 : 2 * ε ≤ 4 := by have := min_le_left (min c 4 / 2) (η / 2); have := min_le_right c 4; linarith
  have hε3 : 2 * ε ≤ η := by have := min_le_right (min c 4 / 2) (η / 2); linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hAd.and hBd).and ((ha ε hε).and (hb ε hε)))
  set T := max T₀ 1 with hTdef
  have hTpos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key : ∀ t, T ≤ t → 0 < t ∧ HasDerivAt A (t⁻¹ * a t) t ∧ HasDerivAt B (t⁻¹ * b t) t ∧ c * A t - ε * (A t + B t) ≤ a t ∧ b t ≤ -4 * B t + ε * (A t + B t) :=
    fun t ht => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hT₀ t ((le_max_left _ _).trans ht)
      exact ⟨hTpos.trans_le ht, h1, h2, h3, h4⟩
  have hD : MonotoneOn (fun t => A t - B t) (Ici T) := by
    have hd : ∀ t, T ≤ t → HasDerivAt (fun t => A t - B t) (t⁻¹ * a t - t⁻¹ * b t) t := fun t ht => (key t ht).2.1.sub (key t ht).2.2.1
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht; exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      obtain ⟨h0, -, -, h3, h4⟩ := key t (le_of_lt ht)
      rw [(hd t (le_of_lt ht)).deriv, ← mul_sub]
      refine mul_nonneg (inv_nonneg.2 h0.le) ?_
      nlinarith [hA t, hB t]
  have hAB : ∀ t, T ≤ t → A t ≤ B t := fun t ht => by
    have h1 : Tendsto (fun t => A t - B t) atTop (𝓝 0) := by simpa using hA0.sub hB0
    have h2 := ge_of_tendsto h1 ((eventually_ge_atTop t).mono fun s hs => hD ht (ht.trans hs : T ≤ s) hs)
    simp only at h2; linarith
  have hE : AntitoneOn (fun t => t ^ (4 - 2 * ε) * B t) (Ici T) := by
    have hd : ∀ t, T ≤ t → HasDerivAt (fun t => t ^ (4 - 2 * ε) * B t) ((4 - 2 * ε) * t ^ (4 - 2 * ε - 1) * B t + t ^ (4 - 2 * ε) * (t⁻¹ * b t)) t :=
      fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (key t ht).1.ne')).mul (key t ht).2.2.1
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht; exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      obtain ⟨h0, -, -, h3, h4⟩ := key t (le_of_lt ht)
      rw [(hd t (le_of_lt ht)).deriv, Real.rpow_sub_one h0.ne']
      have h5 : (4 - 2 * ε) * (t ^ (4 - 2 * ε) / t) * B t + t ^ (4 - 2 * ε) * (t⁻¹ * b t) = t ^ (4 - 2 * ε) * t⁻¹ * ((4 - 2 * ε) * B t + b t) := by
        field_simp
      rw [h5]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      nlinarith [hAB t (le_of_lt ht)]
  refine IsBigO.of_bound (2 * (T ^ (4 - 2 * ε) * B T)) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have h0 := (key t ht).1
  have h1 : t ^ (4 - 2 * ε) * B t ≤ T ^ (4 - 2 * ε) * B T := hE self_mem_Ici ht ht
  have h2 : B t = t ^ (-(4 - 2 * ε)) * (t ^ (4 - 2 * ε) * B t) := by
    rw [← mul_assoc, ← Real.rpow_add h0]; simp
  have h3 : t ^ (-(4 - 2 * ε)) ≤ t ^ (-4 + η) := Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans ht) (by linarith)
  have h4 : 0 ≤ T ^ (4 - 2 * ε) * B T := mul_nonneg (by positivity) (hB T)
  rw [Real.norm_of_nonneg (add_nonneg (hA t) (hB t)), Real.norm_of_nonneg (by positivity)]
  have h5 : B t ≤ T ^ (4 - 2 * ε) * B T * t ^ (-4 + η) := by
    rw [h2, mul_comm]; exact mul_le_mul h1 h3 (by positivity) h4
  linarith [hAB t ht]

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ} {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)}
  {p : ℝ≥0} {W : ℝ → Layers h}

/-- The weights divided by the time. -/
abbrev scaled (W : ℝ → Layers h) (t : ℝ) : Layers h := t⁻¹ • W t

theorem sdir_scaled (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {t : ℝ} (ht : 0 < t) (l : Fin L) :
    sdir p (grad M (scaled W t) l) = sdir p (grad M (W t) l) := by
  have h1 := congrFun (dirL_smul hp M (inv_pos.2 ht) (W t)) l
  exact h1

/-- The differential equation of one layer, at every positive time. -/
theorem GFlow.md_lay (hp : 1 < p) (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0) {t : ℝ} (ht : 0 < t) (l : Fin L) :
    MD (fun τ => lay (W τ) l) (sdir p (grad M (scaled W t) l)) t := by
  rw [sdir_scaled hp M ht]
  intro i j
  have hp1 := coe_gt hp
  have hc : ContinuousOn W (Ici 0) := (hW.speed hp1).continuousOn (zero_lt_one.trans hp1).ne'
  have hv : ContinuousOn (fun s => dirL p M (W s)) (Ici 0) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := fun W : Layers h => dirL p M W) (continuousAt_dirL hp (hG s hs)) (hc s hs)
  refine IsAC.hasDerivAt_of_ae (g := fun s => dirL p M (W s) l i j) (hW.1.entry l i j) ?_ ?_ ht
  · have hc3 : Continuous fun X : Layers h => X l i j := by fun_prop
    exact hc3.comp_continuousOn hv
  · filter_upwards [hW.2, ae_restrict_mem measurableSet_Ici] with s h1 h2
    have h3 := early_velocity hp (h1 l) (hG s h2 l)
    exact congrFun (congrFun h3 i) j

section Recursion
variable (hL : 2 ≤ L) (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0)
  (hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ (scaled W))

theorem bw_last_const (u : Col (h (Fin.last L))) {j : Fin (L + 1)} (hj : j = Fin.last L) : ∃ e : Col (h j), nF e = nF u ∧ ∀ Z : Layers h, bw u Z j = e := by
  subst hj; exact ⟨u, rfl, fun Z => bw_last u Z⟩

theorem fw_zero_const (v : Col (h 0)) {j : Fin (L + 1)} (hj : j = 0) : ∃ e : Col (h j), nF e = nF v ∧ ∀ Z : Layers h, fw v Z j = e := by
  subst hj; exact ⟨v, rfl, fun Z => fw_zero v Z⟩

theorem uh_succ {v : Col (h 0)} {Z : ℝ → Layers h} {l : Fin L} {t : ℝ} (h1 : fw v (Z t) l.castSucc ≠ 0) :
    uh v Z l.succ t = nrm (lay (Z t) l * uh v Z l.castSucc t) ∧ nF (lay (Z t) l * uh v Z l.castSucc t) = (nF (fw v (Z t) l.castSucc))⁻¹ * nF (fw v (Z t) l.succ) := by
  have h2 := inv_pos.2 (nF_pos h1)
  have h3 : lay (Z t) l * uh v Z l.castSucc t = (nF (fw v (Z t) l.castSucc))⁻¹ • fw v (Z t) l.succ := by rw [uh, nrm, Matrix.mul_smul, fw_succ]
  rw [h3, nrm_smul h2, nF_smul, abs_of_pos h2]
  exact ⟨rfl, rfl⟩

theorem bh_castSucc {u : Col (h (Fin.last L))} {Z : ℝ → Layers h} {l : Fin L} {t : ℝ} (h1 : bw u (Z t) l.succ ≠ 0) :
    bh u Z l.castSucc t = nrm ((lay (Z t) l)ᵀ * bh u Z l.succ t) ∧ nF ((lay (Z t) l)ᵀ * bh u Z l.succ t) = (nF (bw u (Z t) l.succ))⁻¹ * nF (bw u (Z t) l.castSucc) := by
  have h2 := inv_pos.2 (nF_pos h1)
  have h3 : (lay (Z t) l)ᵀ * bh u Z l.succ t = (nF (bw u (Z t) l.succ))⁻¹ • bw u (Z t) l.castSucc := by rw [bh, nrm, Matrix.mul_smul, bw_castSucc]
  rw [h3, nrm_smul h2, nF_smul, abs_of_pos h2]
  exact ⟨rfl, rfl⟩

include hL hp hT hW hG hZ

/-- The recursion of Lemma 7.3 from the input to the output. -/
theorem uh_deriv (j : Fin (L + 1)) : ∃ v : ℝ → Col (h j), (∀ᶠ t in atTop, MD (uh v₂ (scaled W) j) (t⁻¹ • v t) t) ∧
    (∀ᶠ t in atTop, frob (uh v₂ (scaled W) j t) (v t) = 0) ∧
    (j ≠ Fin.last L → Bo (ang u₁ u₂ v₁ v₂ (scaled W)) v ∧ (j ≠ 0 → Lo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => v t - (bh u₂ (scaled W) j t - uh v₂ (scaled W) j t))) ∧
    (j = Fin.last L → (fun t => frob (bw u₁ (scaled W t) j) (v t) - (s₁ / s₂ * frob v₁ (bh u₂ (scaled W) 0 t) - frob (bw u₁ (scaled W t) j) (uh v₂ (scaled W) j t)))
      =o[atTop] ang u₁ u₂ v₁ v₂ (scaled W)) := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨fun _ => 0, Eventually.of_forall fun t => ?_, Eventually.of_forall fun t => frob_zero_right _, fun _ => ⟨?_, fun h0 => absurd rfl h0⟩, fun h0 => ?_⟩
    · rw [smul_zero]
      exact (md_const v₂ t).congr (Eventually.of_forall fun s => uh_zero hT hZ s)
    · exact (isBigO_zero _ _).congr_left fun t => (nF_zero).symm
    · have := congrArg Fin.val h0; simp at this; omega
  | succ l ih =>
    obtain ⟨v, hv1, hv2, hv3, -⟩ := ih
    have hv3 := (hv3 (Fin.castSucc_ne_last l)).1
    have hΘ := ang_lo hT hZ
    have hν : (fun t => nF (lay (scaled W t) l * uh v₂ (scaled W) l.castSucc t) - 1) =o[atTop] One :=
      (near_one_mul (near_one_inv (trap_fw2 hZ l.castSucc)) (trap_fw2 hZ l.succ)).congr' ((trap_fw_ne hZ l.castSucc).mono fun t ht => by
        simp only [(uh_succ ht).2]) EventuallyEq.rfl
    have hN : ∀ᶠ t in atTop, uh v₂ (scaled W) l.succ t = nrm (lay (scaled W t) l * uh v₂ (scaled W) l.castSucc t) :=
      (trap_fw_ne hZ l.castSucc).mono fun t ht => (uh_succ ht).1
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ := trap_step hΘ (A := fun t => lay (scaled W t) l) (Wm := fun t => lay (W t) l) (J := fun t => sdir p (grad M (scaled W t) l))
      (U := uh v₂ (scaled W) l.castSucc) (v := v) (B := bh u₂ (scaled W) l.succ) (E := fun t => bw u₁ (scaled W t) l.succ)
      (μ := fun t => gain p (grad M (scaled W t) l) * lead s₂ u₂ v₂ (scaled W) l t) (κ := fun t => s₁ / s₂ * frob v₁ (bh u₂ (scaled W) 0 t))
      ((eventually_gt_atTop 0).mono fun t ht => by
        show lay (W t) l = t • (t⁻¹ • lay (W t) l)
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul])
      ((eventually_gt_atTop 0).mono fun t ht => hW.md_lay hp hG ht l) (uh_unit hZ _) hv1 hv2 hv3 (trap_lay hZ l) (bh_unit hZ _) (gain_lead hT hZ l)
      (psi_bo.const_mul_left _) (bw1_bo hT hZ _) (sdir_uh hp hT hZ hL l) hν ((trap_th hZ l.succ).congr (hN.mono fun t ht => by rw [ht]))
    refine ⟨w, ?_, ?_, fun h1 => ?_, fun h1 => ?_⟩
    · filter_upwards [hw1, eventually_nhds_of_atTop hN] with t h2 h3 using h2.congr h3
    · filter_upwards [hw2, hN] with t h2 h3; rw [h3]; exact h2
    · have h3 := hw3 ((trap_bw1 hZ h1).smul_wt (psi_bo.const_mul_left _)) ((th_bo (Fin.succ_ne_zero l) h1).congr (hN.mono fun t ht => by rw [ht]))
      have h4 : Lo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => w t - (bh u₂ (scaled W) l.succ t - uh v₂ (scaled W) l.succ t) := h3.congr (hN.mono fun t ht => by rw [ht])
      refine ⟨(h4.bo.add (th_bo (Fin.succ_ne_zero l) h1)).congr (Eventually.of_forall fun t => by abel), fun _ => h4⟩
    · obtain ⟨e, he1, he2⟩ := bw_last_const u₁ h1
      have h5 := hw4 e (Eventually.of_forall fun t => by rw [← he2 (scaled W t)]; exact bw1_bh_last hT hZ h1 t)
        (Eventually.of_forall fun t => by rw [he2]; exact frob_self_one (he1.trans hT.u11)) (by
          have h6 := (bw1_uh hT hZ l.succ).isBigO.add phi_bo
          refine h6.congr' ?_ EventuallyEq.rfl
          filter_upwards [hN] with t ht
          rw [← ht, he2]; ring)
      refine h5.congr' ?_ EventuallyEq.rfl
      filter_upwards [hN] with t ht
      rw [← ht, he2]

/-- The recursion of Lemma 7.3 from the output to the input. -/
theorem bh_deriv (j : Fin (L + 1)) : ∃ v : ℝ → Col (h j), (∀ᶠ t in atTop, MD (bh u₂ (scaled W) j) (t⁻¹ • v t) t) ∧
    (∀ᶠ t in atTop, frob (bh u₂ (scaled W) j t) (v t) = 0) ∧
    (j ≠ 0 → Bo (ang u₁ u₂ v₁ v₂ (scaled W)) v ∧ (j ≠ Fin.last L → Lo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => v t - (uh v₂ (scaled W) j t - bh u₂ (scaled W) j t))) ∧
    (j = 0 → (fun t => frob (fw v₁ (scaled W t) j) (v t) - (s₁ / s₂ * frob u₁ (uh v₂ (scaled W) (Fin.last L) t) - frob (fw v₁ (scaled W t) j) (bh u₂ (scaled W) j t)))
      =o[atTop] ang u₁ u₂ v₁ v₂ (scaled W)) := by
  induction j using Fin.reverseInduction with
  | last =>
    refine ⟨fun _ => 0, Eventually.of_forall fun t => ?_, Eventually.of_forall fun t => frob_zero_right _, fun _ => ⟨?_, fun h0 => absurd rfl h0⟩, fun h0 => ?_⟩
    · rw [smul_zero]
      exact (md_const u₂ t).congr (Eventually.of_forall fun s => bh_last hT hZ s)
    · exact (isBigO_zero _ _).congr_left fun t => (nF_zero).symm
    · have := congrArg Fin.val h0; simp at this; omega
  | cast l ih =>
    obtain ⟨v, hv1, hv2, hv3, -⟩ := ih
    have hv3 := (hv3 (Fin.succ_ne_zero l)).1
    have hΘ := ang_lo hT hZ
    have hν : (fun t => nF ((lay (scaled W t) l)ᵀ * bh u₂ (scaled W) l.succ t) - 1) =o[atTop] One :=
      (near_one_mul (near_one_inv (trap_bw2 hZ l.succ)) (trap_bw2 hZ l.castSucc)).congr' ((trap_bw_ne hZ l.succ).mono fun t ht => by
        simp only [(bh_castSucc ht).2]) EventuallyEq.rfl
    have hN : ∀ᶠ t in atTop, bh u₂ (scaled W) l.castSucc t = nrm ((lay (scaled W t) l)ᵀ * bh u₂ (scaled W) l.succ t) :=
      (trap_bw_ne hZ l.succ).mono fun t ht => (bh_castSucc ht).1
    have hlay : Lo One fun t => (lay (scaled W t) l)ᵀ - uh v₂ (scaled W) l.castSucc t * (bh u₂ (scaled W) l.succ t)ᵀ :=
      (trap_lay hZ l).transpose.congr (Eventually.of_forall fun t => by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose])
    have hth := fun j => (trap_th hZ j).neg
    have hthb : ∀ {j : Fin (L + 1)}, j ≠ 0 → j ≠ Fin.last L → Bo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => uh v₂ (scaled W) j t - bh u₂ (scaled W) j t := fun h0 h1 =>
      ((th_bo h0 h1).smul (c := fun _ => -1) (isBigO_const_const _ one_ne_zero _)).congr (Eventually.of_forall fun t => by module)
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ := trap_step hΘ (A := fun t => (lay (scaled W t) l)ᵀ) (Wm := fun t => (lay (W t) l)ᵀ) (J := fun t => (sdir p (grad M (scaled W t) l))ᵀ)
      (U := bh u₂ (scaled W) l.succ) (v := v) (B := uh v₂ (scaled W) l.castSucc) (E := fun t => fw v₁ (scaled W t) l.castSucc)
      (μ := fun t => gain p (grad M (scaled W t) l) * lead s₂ u₂ v₂ (scaled W) l t) (κ := fun t => s₁ / s₂ * frob u₁ (uh v₂ (scaled W) (Fin.last L) t))
      ((eventually_gt_atTop 0).mono fun t ht => by
        show (lay (W t) l)ᵀ = t • (t⁻¹ • lay (W t) l)ᵀ
        rw [Matrix.transpose_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul])
      ((eventually_gt_atTop 0).mono fun t ht => (hW.md_lay hp hG ht l).transpose) (bh_unit hZ _) hv1 hv2 hv3 hlay (uh_unit hZ _) (gain_lead hT hZ l)
      (phi_bo.const_mul_left _) (fw1_bo hT hZ _) (sdir_bh hp hT hZ hL l) hν ((hth l.castSucc).congr (hN.mono fun t ht => by rw [ht, neg_sub]))
    refine ⟨w, ?_, ?_, fun h1 => ?_, fun h1 => ?_⟩
    · filter_upwards [hw1, eventually_nhds_of_atTop hN] with t h2 h3 using h2.congr h3
    · filter_upwards [hw2, hN] with t h2 h3; rw [h3]; exact h2
    · have h3 := hw3 ((trap_fw1 hZ h1).smul_wt (phi_bo.const_mul_left _)) ((hthb h1 (Fin.castSucc_ne_last l)).congr (hN.mono fun t ht => by rw [ht]))
      have h4 : Lo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => w t - (uh v₂ (scaled W) l.castSucc t - bh u₂ (scaled W) l.castSucc t) := h3.congr (hN.mono fun t ht => by rw [ht])
      refine ⟨(h4.bo.add (hthb h1 (Fin.castSucc_ne_last l))).congr (Eventually.of_forall fun t => by abel), fun _ => h4⟩
    · obtain ⟨e, he1, he2⟩ := fw_zero_const v₁ h1
      have h5 := hw4 e (Eventually.of_forall fun t => by rw [← he2 (scaled W t)]; exact fw1_uh_zero hT hZ h1 t)
        (Eventually.of_forall fun t => by rw [he2]; exact frob_self_one (he1.trans hT.v11)) (by
          have h6 := (fw1_bh hT hZ l.castSucc).isBigO.add psi_bo
          refine h6.congr' ?_ EventuallyEq.rfl
          filter_upwards [hN] with t ht
          rw [← ht, he2]; ring)
      refine h5.congr' ?_ EventuallyEq.rfl
      filter_upwards [hN] with t ht
      rw [← ht, he2]

end Recursion

section Decay
variable (hL : 2 ≤ L) (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0)
  (hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ (scaled W))
include hL hp hT hW hG hZ

/-- Analogue of Lemma 7.4 for `ang` along one trapped solution. -/
theorem ang_decay {η : ℝ} (hη : 0 < η) : ang u₁ u₂ v₁ v₂ (scaled W) =O[atTop] fun t => t ^ (-2 + η) := by
  classical
  set Θ := ang u₁ u₂ v₁ v₂ (scaled W) with hΘdef
  choose v hv1 hv2 hv3 hv4 using uh_deriv hL hp hT hW hG hZ
  choose w hw1 hw2 hw3 hw4 using bh_deriv hL hp hT hW hG hZ
  set r := s₁ / s₂ with hr
  have hr1 : 1 < r := (one_lt_div hT.pos).2 hT.lt
  set φ : ℝ → ℝ := fun t => frob u₁ (uh v₂ (scaled W) (Fin.last L) t) with hφ
  set ψ : ℝ → ℝ := fun t => frob v₁ (bh u₂ (scaled W) 0 t) with hψ
  set a : ℝ → ℝ := fun t => frob u₁ (v (Fin.last L) t) with ha
  set b : ℝ → ℝ := fun t => frob v₁ (w 0 t) with hb
  have ha1 : (fun t => a t - (r * ψ t - φ t)) =o[atTop] Θ := (hv4 _ rfl).congr_left fun t => by rw [bw_last]
  have hb1 : (fun t => b t - (r * φ t - ψ t)) =o[atTop] Θ := (hw4 _ rfl).congr_left fun t => by rw [fw_zero]
  have hφd : ∀ᶠ t in atTop, HasDerivAt φ (t⁻¹ * a t) t := (hv1 (Fin.last L)).mono fun t ht => by
    have := (md_const u₁ t).frob ht
    rwa [frob_zero_left, zero_add, frob_smul_right] at this
  have hψd : ∀ᶠ t in atTop, HasDerivAt ψ (t⁻¹ * b t) t := (hw1 0).mono fun t ht => by
    have := (md_const v₁ t).frob ht
    rwa [frob_zero_left, zero_add, frob_smul_right] at this
  set mid : Finset (Fin (L + 1)) := Finset.univ.filter fun j => j ≠ 0 ∧ j ≠ Fin.last L with hmid
  set th : (j : Fin (L + 1)) → ℝ → Col (h j) := fun j t => bh u₂ (scaled W) j t - uh v₂ (scaled W) j t with hth
  set d : (j : Fin (L + 1)) → ℝ → Col (h j) := fun j t => w j t - v j t with hd
  have hthd : ∀ᶠ t in atTop, ∀ j, HasDerivAt (fun t => frob (th j t) (th j t)) (t⁻¹ * (2 * frob (th j t) (d j t))) t := by
    refine eventually_all.2 fun j => ?_
    filter_upwards [hv1 j, hw1 j] with t h1 h2
    have h3 := (h2.sub h1).frob (h2.sub h1)
    refine h3.congr_deriv ?_
    rw [← smul_sub, frob_smul_left, frob_smul_right, frob_comm (w j t - v j t)]; ring
  have hd1 : ∀ j ∈ mid, Lo Θ fun t => d j t + (2 : ℝ) • th j t := fun j hj => by
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hj).2
    refine (((hw3 j h0).2 h1).sub ((hv3 j h1).2 h0)).congr (Eventually.of_forall fun t => ?_)
    simp only [hd, hth]; module
  have hthb : ∀ j ∈ mid, Bo Θ (th j) := fun j hj => by
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hj).2
    exact th_bo h0 h1
  have hφb : φ =O[atTop] Θ := phi_bo
  have hψb : ψ =O[atTop] Θ := psi_bo
  have hΘ0 : Θ =o[atTop] One := ang_lo hT hZ
  set A : ℝ → ℝ := fun t => (φ t + ψ t) ^ 2 with hA
  set B : ℝ → ℝ := fun t => (φ t - ψ t) ^ 2 + ∑ j ∈ mid, frob (th j t) (th j t) with hB
  have hA0 : ∀ t, 0 ≤ A t := fun t => sq_nonneg _
  have hB0 : ∀ t, 0 ≤ B t := fun t => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => frob_self_nonneg _)
  have hΘAB : ∀ t, Θ t * Θ t ≤ 3 * (L + 1) * (A t + B t) := fun t => by
    have e1 : Θ t = |φ t| + |ψ t| + ∑ j ∈ mid, nF (th j t) := by rw [hΘdef, ang, hmid, Finset.sum_filter]
    have e2 : (∑ j ∈ mid, nF (th j t)) ^ 2 ≤ (L + 1) * ∑ j ∈ mid, frob (th j t) (th j t) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := mid) (f := fun j => nF (th j t))
      simp only [nF_sq] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => frob_self_nonneg _))
      have : mid.card ≤ L + 1 := (Finset.card_le_univ _).trans (by simp)
      exact_mod_cast this
    have e3 := Finset.sum_nonneg fun j (_ : j ∈ mid) => frob_self_nonneg (th j t)
    have e4 : φ t ^ 2 + ψ t ^ 2 = ((φ t + ψ t) ^ 2 + (φ t - ψ t) ^ 2) / 2 := by ring
    have e5 : (|φ t| + |ψ t| + ∑ j ∈ mid, nF (th j t)) ^ 2 ≤ 3 * (φ t ^ 2 + ψ t ^ 2 + (∑ j ∈ mid, nF (th j t)) ^ 2) := by
      have h1 := sq_abs (φ t); have h2 := sq_abs (ψ t)
      nlinarith [sq_nonneg (|φ t| - |ψ t|), sq_nonneg (|φ t| - ∑ j ∈ mid, nF (th j t)), sq_nonneg (|ψ t| - ∑ j ∈ mid, nF (th j t))]
    rw [← sq, e1]
    refine e5.trans ?_
    simp only [hA, hB]
    have hL' : (0 : ℝ) ≤ L := L.cast_nonneg
    nlinarith [mul_nonneg hL' (sq_nonneg (φ t + ψ t)), mul_nonneg hL' (sq_nonneg (φ t - ψ t)), sq_nonneg (φ t + ψ t), sq_nonneg (φ t - ψ t)]
  have hsq : (fun t => Θ t * Θ t) =O[atTop] fun t => A t + B t := IsBigO.of_bound (3 * (L + 1)) (Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (mul_self_nonneg _), Real.norm_of_nonneg (add_nonneg (hA0 t) (hB0 t))]; exact hΘAB t)
  have small : ∀ {f : ℝ → ℝ}, f =o[atTop] (fun t => Θ t * Θ t) → ∀ ε > 0, ∀ᶠ t in atTop, |f t| ≤ ε * (A t + B t) := fun hf ε hε => by
    filter_upwards [(hf.trans_isBigO hsq).bound hε] with t ht
    rwa [Real.norm_of_nonneg (add_nonneg (hA0 t) (hB0 t))] at ht
  have lim0 : ∀ {f : ℝ → ℝ}, f =O[atTop] Θ → Tendsto f atTop (𝓝 0) := fun hf => (isLittleO_one_iff ℝ).1 (hf.trans_isLittleO hΘ0)
  have hAlim : Tendsto A atTop (𝓝 0) := by simpa using ((lim0 hφb).add (lim0 hψb)).pow 2
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => ∑ j ∈ mid, frob (th j t) (th j t)) atTop (𝓝 (∑ j ∈ mid, 0)) := tendsto_finsetSum _ fun j hj => by
      have := (lim0 (hthb j hj)).pow 2
      simpa only [nF_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using this
    rw [Finset.sum_const_zero] at h1
    simpa using (((lim0 hφb).sub (lim0 hψb)).pow 2).add h1
  have e1 : (fun t => 2 * (φ t + ψ t) * ((a t - (r * ψ t - φ t)) + (b t - (r * φ t - ψ t)))) =o[atTop] fun t => Θ t * Θ t :=
    ((hφb.add hψb).const_mul_left 2).mul_isLittleO (ha1.add hb1)
  have e2 : (fun t => 2 * (φ t - ψ t) * ((a t - (r * ψ t - φ t)) - (b t - (r * φ t - ψ t)))) =o[atTop] fun t => Θ t * Θ t :=
    ((hφb.sub hψb).const_mul_left 2).mul_isLittleO (ha1.sub hb1)
  have e3 : (fun t => ∑ j ∈ mid, 2 * frob (th j t) (d j t + (2 : ℝ) • th j t)) =o[atTop] fun t => Θ t * Θ t :=
    IsLittleO.fun_sum fun j hj => ((frob_bound _ _).trans_isLittleO ((hthb j hj).mul_isLittleO (hd1 j hj))).const_mul_left 2
  have hdec := decay_scalar (A := A) (B := B) (a := fun t => 2 * (φ t + ψ t) * (a t + b t))
    (b := fun t => 2 * (φ t - ψ t) * (a t - b t) + ∑ j ∈ mid, 2 * frob (th j t) (d j t)) (c := 2 * (r - 1)) (by linarith) hB0 hA0 hAlim hBlim
    (by
      filter_upwards [hφd, hψd] with t h1 h2
      refine ((h1.add h2).pow 2).congr_deriv ?_
      simp; ring)
    (by
      filter_upwards [hφd, hψd, hthd] with t h1 h2 h3
      refine (((h1.sub h2).pow 2).add (HasDerivAt.fun_sum fun j (_ : j ∈ mid) => h3 j)).congr_deriv ?_
      rw [← Finset.mul_sum]
      simp; ring)
    (fun ε hε => by
      filter_upwards [small e1 ε hε] with t ht
      have := (abs_le.1 ht).1
      simp only [hA] at this ⊢
      nlinarith)
    (fun ε hε => by
      filter_upwards [small (e2.add e3) ε hε] with t ht
      have h1 := (abs_le.1 ht).2
      have h2 : ∑ j ∈ mid, 2 * frob (th j t) (d j t + (2 : ℝ) • th j t) = ∑ j ∈ mid, 2 * frob (th j t) (d j t) + 4 * ∑ j ∈ mid, frob (th j t) (th j t) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [frob_add_right, frob_smul_right]; ring
      rw [h2] at h1
      have h3 := mul_nonneg (show 0 ≤ r - 1 by linarith) (sq_nonneg (φ t - ψ t))
      simp only [hA, hB] at h1 ⊢
      nlinarith)
    (η := 2 * η) (by linarith)
  have h1 : (fun t => Θ t ^ 2) =O[atTop] fun t => (t ^ (-2 + η)) ^ 2 := by
    refine ((hsq.trans hdec).congr_left fun t => (sq _).symm).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    congr 1; push_cast; ring
  exact h1.of_pow two_ne_zero

/-- The part of a layer that its leading term leaves. -/
def dev (u₂ : Col (h (Fin.last L))) (v₂ : Col (h 0)) (W : ℝ → Layers h) (l : Fin L) (t : ℝ) : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ :=
  lay (W t) l - t • (bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ)

/-- Replacement for the second estimate of (7.3), bounding the Frobenius norm of the derivative of `dev`. -/
theorem dev_deriv (l : Fin L) : ∃ D' : ℝ → Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ, (∀ᶠ t in atTop, MD (dev u₂ v₂ W l) (D' t) t) ∧
    (fun t => nF (D' t)) =O[atTop] fun t => ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) + ang u₁ u₂ v₁ v₂ (scaled W) t := by
  obtain ⟨v, hv1, -, hv3, -⟩ := uh_deriv hL hp hT hW hG hZ l.castSucc
  obtain ⟨w, hw1, -, hw3, -⟩ := bh_deriv hL hp hT hW hG hZ l.succ
  have hv := (hv3 (Fin.castSucc_ne_last l)).1
  have hw := (hw3 (Fin.succ_ne_zero l)).1
  set b := bh u₂ (scaled W) l.succ
  set u := uh v₂ (scaled W) l.castSucc
  refine ⟨fun t => (sdir p (grad M (scaled W t) l) - b t * (u t)ᵀ) - (w t * (u t)ᵀ + b t * (v t)ᵀ), ?_, ?_⟩
  · filter_upwards [hv1, hw1, eventually_gt_atTop 0] with t h1 h2 h3
    have h4 := (hW.md_lay hp hG h3 l).sub (MD.smul (hasDerivAt_id t) (h2.mul h1.transpose))
    have h5 : sdir p (grad M (scaled W t) l) - ((1 : ℝ) • (b t * (u t)ᵀ) + id t • (t⁻¹ • w t * (u t)ᵀ + b t * (t⁻¹ • v t)ᵀ)) =
        (sdir p (grad M (scaled W t) l) - b t * (u t)ᵀ) - (w t * (u t)ᵀ + b t * (v t)ᵀ) := by
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_smul, id, mul_inv_cancel₀ (ne_of_gt h3), one_smul, one_smul, sub_sub]
    rw [← h5]; exact h4
  · have h1 : Bo (ang u₁ u₂ v₁ v₂ (scaled W)) fun t => w t * (u t)ᵀ + b t * (v t)ᵀ := by
      refine Bo.add ?_ ((bo_unit (bh_unit hZ _)).mul_bo hv.transpose)
      refine (mul_bound _ _).trans ((IsBigO.mul hw (bo_unit (uh_unit hZ _)).transpose).congr_right fun t => mul_one _)
    have h2 : (ang u₁ u₂ v₁ v₂ (scaled W)) =O[atTop] fun t => ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) + ang u₁ u₂ v₁ v₂ (scaled W) t :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t => by
        have h3 : 0 ≤ ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) := Real.rpow_nonneg (ratio_nonneg _) _
        have h4 := ang_nonneg (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (Z := scaled W) t
        rw [one_mul, Real.norm_of_nonneg h4, Real.norm_of_nonneg (add_nonneg h3 h4)]; linarith)
    exact Bo.sub (sdir_outer hp hT hZ l) (IsBigO.trans h1 h2)

end Decay

end SchattenSteepestFlowDeepLinearNetworksEscapes
