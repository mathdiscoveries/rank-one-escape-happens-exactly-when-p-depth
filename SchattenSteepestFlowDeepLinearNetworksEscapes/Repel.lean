/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Support

/-!
# Two trapped curves near a repelling set

A version of Lemma 5.2 of the written proof for curves with `W' = V(W / t)` in a real normed space
equipped with a coercive symmetric continuous bilinear form `I` (`c₀ * ‖a‖ ^ 2 ≤ I a a` for some
`c₀ > 0`). Assume that `K` is a compact set of fixed points of `V`, that `V` is strictly
differentiable at each `y ∈ K` with derivative `T y`, and that continuous bilinear forms `B y` vary
continuously on `K`, are symmetric on `K`, and satisfy the uniform growth inequality
`2 * μ * B y a a + κ * ‖a‖ ^ 2 ≤ 2 * B y a (T y a)` on `K` with `μ > 1` and `κ > 0` (taking the
place of the spectral splitting). Then for some `e > 0`, if two curves are `TrappedFrom K V e t₀`
for `t₀ > 0` and both scaled initial points are within `2 e` of the same `y ∈ K`, the form `B y` is
nonpositive on their difference at `t₀` (`no_trapped_pair`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform strict differentiability near a compact set. -/
theorem uniform_strict {K : Set E} (hK : IsCompact K) {V : E → E} {T : E → E →L[ℝ] E}
    (hT : ∀ y ∈ K, HasStrictFDerivAt V (T y) y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), (∀ y ∈ K, ∀ a b, ‖a - y‖ ≤ δ → ‖b - y‖ ≤ δ → ‖V a - V b - T y (a - b)‖ ≤ ε * ‖a - b‖) ∧
      ∀ y ∈ K, ∀ y' ∈ K, ‖y - y'‖ ≤ δ → ‖T y - T y'‖ ≤ ε := by
  have h1 : ∀ y ∈ K, ∃ ρ > (0 : ℝ), ∀ a b, ‖a - y‖ < ρ → ‖b - y‖ < ρ → ‖V a - V b - T y (a - b)‖ ≤ ε / 4 * ‖a - b‖ := by
    intro y hy
    have h2 := (hT y hy).isLittleO.def (c := ε / 4) (by positivity)
    rw [Metric.eventually_nhds_iff] at h2
    obtain ⟨ρ, hρ, h3⟩ := h2
    refine ⟨ρ, hρ, fun a b ha hb => h3 (y := (a, b)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨ha, hb⟩
  choose! ρ hρ h2 using h1
  have key : ∀ y ∈ K, ∀ y' ∈ K, ‖y' - y‖ < ρ y → ‖T y - T y'‖ ≤ ε / 2 := by
    intro y hy y' hy' hd
    refine ContinuousLinearMap.opNorm_le_of_nhds_zero (by positivity) ?_
    have h3 : ∀ᶠ v : E in 𝓝 0, ‖(y' + v) - y‖ < ρ y ∧ ‖(y' + v) - y'‖ < ρ y' := by
      have c1 : Tendsto (fun v : E => ‖(y' + v) - y‖) (𝓝 0) (𝓝 ‖(y' + 0) - y‖) :=
        ((continuous_const.add continuous_id).sub continuous_const).norm.tendsto 0
      have c2 : Tendsto (fun v : E => ‖(y' + v) - y'‖) (𝓝 0) (𝓝 ‖(y' + 0) - y'‖) :=
        ((continuous_const.add continuous_id).sub continuous_const).norm.tendsto 0
      exact (c1.eventually (gt_mem_nhds (by simpa using hd))).and (c2.eventually (gt_mem_nhds (by simpa using hρ y' hy')))
    filter_upwards [h3] with v hv
    have h4 := h2 y hy (y' + v) y' hv.1 hd
    have h5 := h2 y' hy' (y' + v) y' hv.2 (by simpa using hρ y' hy')
    rw [add_sub_cancel_left] at h4 h5
    have h6 : (T y - T y') v = (V (y' + v) - V y' - T y' v) - (V (y' + v) - V y' - T y v) := by
      simp only [_root_.sub_apply]; abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    linarith
  obtain ⟨F, hcov⟩ := hK.elim_nhds_subcover' (fun y _ => Metric.ball y (ρ y / 2))
    (fun y hy => Metric.ball_mem_nhds _ (by have := hρ y hy; positivity))
  obtain ⟨δ, hδ, h3⟩ : ∃ δ > (0 : ℝ), ∀ y ∈ F, δ ≤ ρ y / 4 := by
    by_cases hne : F.Nonempty
    · obtain ⟨m, hm, h4⟩ := F.exists_min_image (fun y => ρ y / 4) hne
      exact ⟨ρ m / 4, by have := hρ m m.2; positivity, h4⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, by simp [hne]⟩
  refine ⟨δ, hδ, fun y hy a b ha hb => ?_, fun y hy y' hy' hd => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    have hz0 := hρ z z.2
    have h4 := h3 z hz
    have ha' : ‖a - z‖ < ρ z := by
      calc ‖a - z‖ = ‖(a - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have hb' : ‖b - z‖ < ρ z := by
      calc ‖b - z‖ = ‖(b - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have h5 := h2 z z.2 a b ha' hb'
    have h6 := (T z - T y).le_of_opNorm_le (key z z.2 y hy (by linarith)) (a - b)
    calc ‖V a - V b - T y (a - b)‖ = ‖(V a - V b - T z (a - b)) + (T z - T y) (a - b)‖ := by
          rw [_root_.sub_apply]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 4 * ‖a - b‖ + ε / 2 * ‖a - b‖ := add_le_add h5 h6
      _ ≤ _ := by nlinarith [norm_nonneg (a - b)]
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    have hz0 := hρ z z.2
    have h4 := h3 z hz
    have h5 := key z z.2 y hy (by linarith)
    have h6 := key z z.2 y' hy' (by
      calc ‖y' - z‖ = ‖(y - z) - (y - y')‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ < _ := by linarith)
    calc ‖T y - T y'‖ = ‖(T z - T y') - (T z - T y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith

/-- The curve `W` solves `W' = V(W / t)` from the time `t₀` on, with derivatives from the right, and
`W(t) / t` stays within `e` of `K`. -/
def TrappedFrom (K : Set E) (V : E → E) (e t₀ : ℝ) (W : ℝ → E) : Prop :=
  ContinuousOn W (Ici t₀) ∧ ∀ t, t₀ ≤ t →
    (∃ y ∈ K, ‖t⁻¹ • W t - y‖ ≤ e) ∧ HasDerivWithinAt W (V (t⁻¹ • W t)) (Ici t) t

/-- The quotient `W(t) / t` moves little while `t` doubles. -/
theorem TrappedFrom.drift {K : Set E} {V : E → E} {T : E → E →L[ℝ] E} {e t₀ ε δ C : ℝ}
    (hT : ∀ y ∈ K, ∀ a b, ‖a - y‖ ≤ δ → ‖b - y‖ ≤ δ → ‖V a - V b - T y (a - b)‖ ≤ ε * ‖a - b‖)
    (hV : ∀ y ∈ K, V y = y) (hC : ∀ y ∈ K, ‖T y‖ ≤ C) (hδ : 0 ≤ δ) (heδ : e ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC0 : 0 ≤ C)
    (ht₀ : 0 < t₀) {W : ℝ → E} (hW : TrappedFrom K V e t₀ W) {t : ℝ} (ht : t₀ ≤ t) :
    ∀ τ ∈ Icc t (2 * t), ‖τ⁻¹ • W τ - t⁻¹ • W t‖ ≤ (C + 2) * e := by
  have ht0 : 0 < t := ht₀.trans_le ht
  have he : 0 ≤ e := by
    obtain ⟨⟨y, -, h1⟩, -⟩ := hW.2 t ht
    exact (norm_nonneg _).trans h1
  intro τ hτ
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun τ => τ⁻¹ • W τ) (a := t) (b := 2 * t)
    (f' := fun τ => τ⁻¹ • V (τ⁻¹ • W τ) + (-(τ ^ 2)⁻¹) • W τ) (C := (C + 2) * e / t) ?_ ?_ ?_ τ hτ
  · refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (mul_nonneg (by linarith) he)
  · exact (continuousOn_id.inv₀ fun x hx => (ht0.trans_le hx.1).ne').smul (hW.1.mono fun x hx => ht.trans hx.1)
  · intro x hx
    have hx0 : x ≠ 0 := (ht0.trans_le hx.1).ne'
    exact (hasDerivAt_inv hx0).hasDerivWithinAt.smul (hW.2 x (ht.trans hx.1)).2
  · intro x hx
    have hx0 : 0 < x := ht0.trans_le hx.1
    obtain ⟨⟨y, hy, h2⟩, -⟩ := hW.2 x (ht.trans hx.1)
    have h3 := hT y hy (x⁻¹ • W x) y (h2.trans heδ) (by simpa using hδ)
    rw [hV y hy] at h3
    have h4 := (T y).le_of_opNorm_le (hC y hy) (x⁻¹ • W x - y)
    have h5 : ‖V (x⁻¹ • W x) - x⁻¹ • W x‖ ≤ (C + 2) * e := by
      calc ‖V (x⁻¹ • W x) - x⁻¹ • W x‖
          = ‖(V (x⁻¹ • W x) - y - T y (x⁻¹ • W x - y)) + T y (x⁻¹ • W x - y) - (x⁻¹ • W x - y)‖ := by congr 1; abel
        _ ≤ ε * ‖x⁻¹ • W x - y‖ + C * ‖x⁻¹ • W x - y‖ + ‖x⁻¹ • W x - y‖ :=
            (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4)) le_rfl)
        _ ≤ (C + 2) * ‖x⁻¹ • W x - y‖ := by nlinarith [norm_nonneg (x⁻¹ • W x - y)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : x⁻¹ • V (x⁻¹ • W x) + (-(x ^ 2)⁻¹) • W x = x⁻¹ • (V (x⁻¹ • W x) - x⁻¹ • W x) := by
      rw [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg, sq, mul_inv]
    rw [h6, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ ht0 hx.1) h5 (norm_nonneg _) (by positivity)

/-- The growth of the quadratic form while `t` doubles. -/
theorem form_window {V : E → E} {T : E →L[ℝ] E} {B I : E →L[ℝ] E →L[ℝ] ℝ} {μ κ ε l C : ℝ}
    (hBs : ∀ a b, B a b = B b a) (hIs : ∀ a b, I a b = I b a) (hI0 : ∀ a, 0 ≤ I a a)
    (hmain : ∀ a, 2 * μ * B a a + κ * ‖a‖ ^ 2 ≤ 2 * B a (T a)) (hμ : 0 ≤ μ) (hl : 0 ≤ l)
    (hB : ‖B‖ ≤ C) (hI : ‖I‖ ≤ C) (hT : ‖T‖ ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h1 : 2 * C * ε + 2 * l * C * (C + 2) ≤ κ) {t : ℝ} (ht : 0 < t) {D D' : ℝ → E}
    (hDc : ContinuousOn D (Icc t (2 * t)))
    (hD : ∀ x ∈ Ico t (2 * t), HasDerivWithinAt D (D' x) (Ici x) x)
    (hD' : ∀ x ∈ Ico t (2 * t), ‖x • D' x - T (D x)‖ ≤ ε * ‖D x‖) :
    (2 : ℝ) ^ (2 * μ) * B (D t) (D t) + l * I (D (2 * t)) (D (2 * t)) ≤ B (D (2 * t)) (D (2 * t)) := by
  have hB2 : ∀ a b, |B a b| ≤ C * ‖a‖ * ‖b‖ := fun a b => by
    refine (B.le_opNorm₂ a b).trans ?_
    gcongr
  have hI2 : ∀ a b, |I a b| ≤ C * ‖a‖ * ‖b‖ := fun a b => by
    refine (I.le_opNorm₂ a b).trans ?_
    gcongr
  have hpos : ∀ x ∈ Icc t (2 * t), 0 < x := fun x hx => ht.trans_le hx.1
  have key := image_le_of_deriv_right_le_deriv_boundary (a := t) (b := 2 * t)
    (f := fun x => -(x ^ (-(2 * μ)) * (B (D x) (D x) - l * (x / t - 1) * I (D x) (D x))))
    (f' := fun x => -((-(2 * μ)) * x ^ (-(2 * μ) - 1) * (B (D x) (D x) - l * (x / t - 1) * I (D x) (D x)) +
      x ^ (-(2 * μ)) * ((B (D x) (D' x) + B (D' x) (D x)) - (l * (1 / t) * I (D x) (D x) +
        l * (x / t - 1) * (I (D x) (D' x) + I (D' x) (D x))))))
    (B := fun _ => -(t ^ (-(2 * μ)) * B (D t) (D t))) (B' := fun _ => 0) ?_ ?_ ?_ continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) ?_ (right_mem_Icc.2 (by linarith))
  · have h2 : (2 * t) / t - 1 = 1 := by field_simp; norm_num
    simp only [h2, mul_one] at key
    rw [Real.mul_rpow two_pos.le ht.le] at key
    have h3 : 0 < t ^ (-(2 * μ)) := Real.rpow_pos_of_pos ht _
    have h4 : 0 < (2 : ℝ) ^ (-(2 * μ)) := Real.rpow_pos_of_pos two_pos _
    have h5 : (2 : ℝ) ^ (2 * μ) * 2 ^ (-(2 * μ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
    have h7 : B (D t) (D t) ≤ 2 ^ (-(2 * μ)) * (B (D (2 * t)) (D (2 * t)) - l * I (D (2 * t)) (D (2 * t))) := by
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (Real.rpow_pos_of_pos two_pos (2 * μ)).le
    rw [← mul_assoc, h5, one_mul] at h8
    linarith
  · refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne') ?_)
    have c1 : ∀ A : E →L[ℝ] E →L[ℝ] ℝ, ContinuousOn (fun x => A (D x) (D x)) (Icc t (2 * t)) := fun A =>
      (A.continuous.comp_continuousOn hDc).clm_apply hDc
    exact (c1 B).sub ((continuousOn_const.mul ((continuousOn_id.div_const _).sub continuousOn_const)).mul (c1 I))
  · intro x hx
    have hx0 : 0 < x := ht.trans_le hx.1
    have d1 : ∀ A : E →L[ℝ] E →L[ℝ] ℝ, HasDerivWithinAt (fun x => A (D x) (D x)) (A (D x) (D' x) + A (D' x) (D x)) (Ici x) x :=
      fun A => A.hasDerivWithinAt_of_bilinear (hD x hx) (hD x hx)
    have d2 : HasDerivWithinAt (fun x : ℝ => x ^ (-(2 * μ))) (-(2 * μ) * x ^ (-(2 * μ) - 1)) (Ici x) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).hasDerivWithinAt
    have d3 : HasDerivWithinAt (fun x : ℝ => l * (x / t - 1)) (l * (1 / t)) (Ici x) x :=
      ((((hasDerivAt_id x).div_const t).sub_const 1).const_mul l).hasDerivWithinAt
    exact (d2.mul ((d1 B).sub (d3.mul (d1 I)))).neg
  · simp [ht.ne']
  · intro x hx
    have hx0 : 0 < x := ht.trans_le hx.1
    set a := D x with ha
    set r := x • D' x - T a with hr
    have hr1 : ‖r‖ ≤ ε * ‖a‖ := hD' x hx
    have hxD : x • D' x = T a + r := by rw [hr]; abel
    have e1 : x * (B a (D' x) + B (D' x) a) = 2 * B a (T a) + 2 * B a r := by
      rw [hBs (D' x) a]
      have : x * B a (D' x) = B a (T a) + B a r := by rw [← map_add, ← hxD, map_smul, smul_eq_mul]
      linarith
    have e2 : x * (I a (D' x) + I (D' x) a) = 2 * I a (T a) + 2 * I a r := by
      rw [hIs (D' x) a]
      have : x * I a (D' x) = I a (T a) + I a r := by rw [← map_add, ← hxD, map_smul, smul_eq_mul]
      linarith
    have hs0 : 0 ≤ x / t - 1 := by rw [sub_nonneg, le_div_iff₀ ht]; linarith [hx.1]
    have hs1 : x / t - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ ht]; linarith [hx.2]
    have hn := norm_nonneg a
    have b1 : |B a r| ≤ C * ε * ‖a‖ ^ 2 := (hB2 a r).trans (by
      calc C * ‖a‖ * ‖r‖ ≤ C * ‖a‖ * (ε * ‖a‖) := by gcongr
        _ = _ := by ring)
    have b2 : |I a a| ≤ C * ‖a‖ ^ 2 := (hI2 a a).trans (by rw [mul_assoc, sq])
    have b3 : |I a (T a)| ≤ C * C * ‖a‖ ^ 2 := (hI2 a _).trans (by
      calc C * ‖a‖ * ‖T a‖ ≤ C * ‖a‖ * (C * ‖a‖) := by
            gcongr; exact T.le_of_opNorm_le hT a
        _ = _ := by ring)
    have b4 : |I a r| ≤ C * ‖a‖ ^ 2 := (hI2 a r).trans (by
      calc C * ‖a‖ * ‖r‖ ≤ C * ‖a‖ * (1 * ‖a‖) := by gcongr; exact hr1.trans (by gcongr)
        _ = _ := by ring)
    have b5 := hmain a
    have b6 := hI0 a
    set s := x / t - 1 with hs
    have hxt : x * (l * (1 / t) * I a a) = l * (s + 1) * I a a := by rw [hs]; field_simp; ring
    have hP : x ^ (-(2 * μ)) = x * x ^ (-(2 * μ) - 1) := by
      rw [Real.rpow_sub_one hx0.ne']; field_simp
    have hP0 : 0 < x ^ (-(2 * μ) - 1) := Real.rpow_pos_of_pos hx0 _
    rw [hP]
    have goal : 0 ≤ -(2 * μ) * (B a a - l * s * I a a) + ((2 * B a (T a) + 2 * B a r) - (l * (s + 1) * I a a +
        l * s * (2 * I a (T a) + 2 * I a r))) := by
      have c1 : l * (s + 1) * I a a ≤ l * 2 * (C * ‖a‖ ^ 2) := by
        have : I a a ≤ C * ‖a‖ ^ 2 := (le_abs_self _).trans b2
        gcongr; linarith
      have c2 : l * s * (2 * I a (T a) + 2 * I a r) ≤ l * 1 * (2 * (C * C * ‖a‖ ^ 2) + 2 * (C * ‖a‖ ^ 2)) := by
        have h2 : 2 * I a (T a) + 2 * I a r ≤ 2 * (C * C * ‖a‖ ^ 2) + 2 * (C * ‖a‖ ^ 2) := by
          linarith [le_abs_self (I a (T a)), le_abs_self (I a r)]
        calc l * s * (2 * I a (T a) + 2 * I a r) ≤ l * s * (2 * (C * C * ‖a‖ ^ 2) + 2 * (C * ‖a‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hl hs0)
          _ ≤ _ := by gcongr
      have c3 : -(C * ε * ‖a‖ ^ 2) ≤ B a r := (abs_le.1 b1).1
      have c4 : 0 ≤ μ * (l * s * I a a) := by positivity
      have c5 : (2 * C * ε + 2 * l * C * (C + 2)) * ‖a‖ ^ 2 ≤ κ * ‖a‖ ^ 2 := by gcongr
      nlinarith
    have e3 : (-(2 * μ)) * x ^ (-(2 * μ) - 1) * (B a a - l * s * I a a) +
        x * x ^ (-(2 * μ) - 1) * ((B a (D' x) + B (D' x) a) - (l * (1 / t) * I a a +
        l * s * (I a (D' x) + I (D' x) a))) = x ^ (-(2 * μ) - 1) * (-(2 * μ) * (B a a - l * s * I a a) +
          ((x * (B a (D' x) + B (D' x) a)) - (x * (l * (1 / t) * I a a) + l * s * (x * (I a (D' x) + I (D' x) a))))) := by ring
    rw [neg_nonpos, e3, e1, e2, hxt]
    exact mul_nonneg hP0.le goal

theorem uniform_cont {F : Type*} [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ y ∈ K, ∀ y' ∈ K, ‖y - y'‖ < δ → ‖f y - f y'‖ < ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun y hy y' hy' h => by simpa only [dist_eq_norm] using h1 y hy y' hy' (by rwa [dist_eq_norm])⟩

/-- At a large distance the form is negative on differences of two fixed points, up to small errors. -/
theorem form_static {T : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ} {μ κ ε C η r R : ℝ}
    (hmain : ∀ a, 2 * μ * B a a + κ * ‖a‖ ^ 2 ≤ 2 * B a (T a)) (hμ : 1 < μ) (hκ : 0 < κ)
    (hB : ‖B‖ ≤ C) (hC : 0 ≤ C) (hε : 2 * C * ε ≤ κ / 2) (hη : 0 ≤ η) {v d : E} (hv : ‖v - T v‖ ≤ ε * ‖v‖)
    (hd : ‖d - v‖ ≤ η) (hr : 0 < r) (h1 : r ≤ ‖v‖) (h2 : ‖v‖ ≤ R) (h3 : ‖d‖ ≤ R)
    (h4 : 2 * (μ - 1) * (2 * (C * η * R)) < κ / 2 * r ^ 2) : B d d < 0 := by
  have hB2 : ∀ a b, |B a b| ≤ C * ‖a‖ * ‖b‖ := fun a b => by
    refine (B.le_opNorm₂ a b).trans ?_
    gcongr
  have hR : 0 ≤ R := (norm_nonneg v).trans h2
  have e1 : B v (T v) = B v v - B v (v - T v) := by rw [map_sub]; ring
  have b1 : |B v (v - T v)| ≤ C * ε * ‖v‖ ^ 2 := (hB2 _ _).trans (by
    calc C * ‖v‖ * ‖v - T v‖ ≤ C * ‖v‖ * (ε * ‖v‖) := by gcongr
      _ = _ := by ring)
  have e2 : B d d = B v v + B (d - v) v + B d (d - v) := by
    simp only [map_sub, _root_.sub_apply]; ring
  have b2 : |B (d - v) v| ≤ C * η * R := (hB2 _ _).trans (by gcongr)
  have b3 : |B d (d - v)| ≤ C * η * R := (hB2 _ _).trans (by
    calc C * ‖d‖ * ‖d - v‖ ≤ C * R * η := by gcongr
      _ = _ := by ring)
  have h5 := hmain v
  have h6 : 2 * C * ε * ‖v‖ ^ 2 ≤ κ / 2 * ‖v‖ ^ 2 := by gcongr
  have h7 : 2 * (μ - 1) * B v v ≤ -(κ / 2 * ‖v‖ ^ 2) := by nlinarith [(abs_le.1 b1).1]
  have h8 : κ / 2 * r ^ 2 ≤ κ / 2 * ‖v‖ ^ 2 := by gcongr
  have h9 : 2 * (μ - 1) * B d d < 0 := by
    have : 2 * (μ - 1) * B d d ≤ 2 * (μ - 1) * B v v + 2 * (μ - 1) * (2 * (C * η * R)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [e2]; linarith [le_abs_self (B (d - v) v), le_abs_self (B d (d - v))]
    linarith
  by_contra h10
  push Not at h10
  exact absurd h9 (not_lt.2 (mul_nonneg (by linarith) h10))

/-- **Repelling sets.** The form is not positive on the difference of two trapped curves. -/
theorem no_trapped_pair {K : Set E} (hK : IsCompact K) {V : E → E} {T : E → E →L[ℝ] E}
    (hT : ∀ y ∈ K, HasStrictFDerivAt V (T y) y) (hV : ∀ y ∈ K, V y = y)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hBc : ContinuousOn B K) (hBs : ∀ y ∈ K, ∀ a b, B y a b = B y b a)
    {I : E →L[ℝ] E →L[ℝ] ℝ} (hIs : ∀ a b, I a b = I b a) {c₀ : ℝ} (hc₀ : 0 < c₀) (hI0 : ∀ a, c₀ * ‖a‖ ^ 2 ≤ I a a)
    {μ κ : ℝ} (hμ : 1 < μ) (hκ : 0 < κ)
    (hmain : ∀ y ∈ K, ∀ a, 2 * μ * B y a a + κ * ‖a‖ ^ 2 ≤ 2 * B y a (T y a)) :
    ∃ e > (0 : ℝ), ∀ t₀ > (0 : ℝ), ∀ W W' : ℝ → E, TrappedFrom K V e t₀ W → TrappedFrom K V e t₀ W' →
      ∀ y ∈ K, ‖t₀⁻¹ • W t₀ - y‖ ≤ 2 * e → ‖t₀⁻¹ • W' t₀ - y‖ ≤ 2 * e →
        B y (W' t₀ - W t₀) (W' t₀ - W t₀) ≤ 0 := by
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ y ∈ K, ‖B y‖ ≤ C := hK.exists_bound_of_continuousOn (f := B) hBc
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ y ∈ K, ‖T y‖ ≤ C := by
    refine hK.exists_bound_of_continuousOn (f := T) ?_
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨δ, hδ, -, h1⟩ := uniform_strict hK hT (half_pos hε)
    refine ⟨δ, hδ, fun a ha hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    exact (h1 a ha y hy hd.le).trans_lt (by linarith)
  set C : ℝ := max 1 (max C₁ (max C₂ ‖I‖)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hCB : ∀ y ∈ K, ‖B y‖ ≤ C := fun y hy => (hC₁ y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCT : ∀ y ∈ K, ‖T y‖ ≤ C := fun y hy =>
    (hC₂ y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCI : ‖I‖ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set l : ℝ := κ / (4 * C * (C + 2)) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : 2 * l * C * (C + 2) = κ / 2 := by rw [hl]; field_simp; norm_num
  set ε : ℝ := min 1 (κ / (4 * C)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : 2 * C * ε ≤ κ / 2 := by
    calc 2 * C * ε ≤ 2 * C * (κ / (4 * C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨δ, hδ, hstr, -⟩ := uniform_strict hK hT hε0
  obtain ⟨δ', hδ', hBu⟩ := uniform_cont (F := E →L[ℝ] E →L[ℝ] ℝ) hK hBc (show 0 < l * c₀ by positivity)
  have hμ1 : 0 < μ - 1 := by linarith
  obtain ⟨e, he, he1, he2, he3⟩ : ∃ e > (0 : ℝ), (2 * C + 8) * e ≤ δ / 8 ∧ (C + 5) * e < δ' ∧
      2 * (μ - 1) * (2 * (C * (3 * e) * δ)) < κ / 2 * (δ / 8) ^ 2 := by
    refine ⟨min (δ / (8 * (2 * C + 8))) (min (δ' / (2 * (C + 5))) (κ / 2 * (δ / 8) ^ 2 / (2 * (12 * (μ - 1) * C * δ)))),
      by positivity, ?_, ?_, ?_⟩
    · calc _ ≤ (2 * C + 8) * (δ / (8 * (2 * C + 8))) := by gcongr; exact min_le_left _ _
        _ = _ := by field_simp
    · calc _ ≤ (C + 5) * (δ' / (2 * (C + 5))) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = δ' / 2 := by field_simp
        _ < _ := by linarith
    · set e := min (δ / (8 * (2 * C + 8))) (min (δ' / (2 * (C + 5))) (κ / 2 * (δ / 8) ^ 2 / (2 * (12 * (μ - 1) * C * δ))))
      have : e ≤ κ / 2 * (δ / 8) ^ 2 / (2 * (12 * (μ - 1) * C * δ)) := (min_le_right _ _).trans (min_le_right _ _)
      calc _ = 12 * (μ - 1) * C * δ * e := by ring
        _ ≤ 12 * (μ - 1) * C * δ * (κ / 2 * (δ / 8) ^ 2 / (2 * (12 * (μ - 1) * C * δ))) := by gcongr
        _ = κ / 2 * (δ / 8) ^ 2 / 2 := by field_simp
        _ < _ := half_lt_self (by positivity)
  have heδ : 10 * e ≤ δ / 8 := by nlinarith
  have hCe : 0 ≤ C * e := by positivity
  refine ⟨e, he, fun t₀ ht₀ W W' hW hW' y₀ hy₀ h1 h2 => ?_⟩
  by_contra hb
  push Not at hb
  set b := B y₀ (W' t₀ - W t₀) (W' t₀ - W t₀) with hbdef
  set D : ℝ → E := fun t => W' t - W t with hD
  have hZD : ∀ t, t⁻¹ • D t = t⁻¹ • W' t - t⁻¹ • W t := fun t => smul_sub _ _ _
  have hdrift : ∀ X, TrappedFrom K V e t₀ X → ∀ t, t₀ ≤ t → ∀ τ ∈ Icc t (2 * t), ‖τ⁻¹ • X τ - t⁻¹ • X t‖ ≤ (C + 2) * e :=
    fun X hX t ht => hX.drift hstr hV hCT hδ.le (by linarith) hε0.le hε1 hC0.le ht₀ ht
  have claim : ∀ k : ℕ, ∃ y ∈ K, ‖(2 ^ k * t₀)⁻¹ • W (2 ^ k * t₀) - y‖ ≤ 2 * e ∧
      ‖(2 ^ k * t₀)⁻¹ • D (2 ^ k * t₀)‖ ≤ δ / 4 ∧
      ((2 : ℝ) ^ (2 * μ)) ^ k * b ≤ B y (D (2 ^ k * t₀)) (D (2 ^ k * t₀)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨y₀, hy₀, ?_, ?_, ?_⟩
      · simpa using h1
      · rw [pow_zero, one_mul, hZD]
        calc _ = ‖(t₀⁻¹ • W' t₀ - y₀) - (t₀⁻¹ • W t₀ - y₀)‖ := by congr 1; abel
          _ ≤ 2 * e + 2 * e := (norm_sub_le _ _).trans (add_le_add h2 h1)
          _ ≤ _ := by linarith
      · simp [hbdef, hD]
    | succ k ih =>
      obtain ⟨y, hy, i1, i2, i3⟩ := ih
      set t : ℝ := 2 ^ k * t₀ with ht
      have ht2 : (2 : ℝ) ^ (k + 1) * t₀ = 2 * t := by rw [ht, pow_succ]; ring
      rw [ht2]
      have htt : t₀ ≤ t := by
        rw [ht]; exact le_mul_of_one_le_left ht₀.le (one_le_pow₀ one_le_two)
      have ht0 : 0 < t := ht₀.trans_le htt
      have hW1 := hdrift W hW t htt
      have hW2 := hdrift W' hW' t htt
      have hDz : ∀ τ ∈ Icc t (2 * t), ‖τ⁻¹ • D τ‖ ≤ δ / 2 := fun τ hτ => by
        calc ‖τ⁻¹ • D τ‖ = ‖t⁻¹ • D t + ((τ⁻¹ • W' τ - t⁻¹ • W' t) - (τ⁻¹ • W τ - t⁻¹ • W t))‖ := by
              rw [hZD, hZD]; congr 1; abel
          _ ≤ δ / 4 + ((C + 2) * e + (C + 2) * e) :=
              (norm_add_le _ _).trans (add_le_add i2 ((norm_sub_le _ _).trans (add_le_add (hW2 τ hτ) (hW1 τ hτ))))
          _ ≤ _ := by linarith
      have hWy : ∀ τ ∈ Icc t (2 * t), ‖τ⁻¹ • W τ - y‖ ≤ (C + 4) * e := fun τ hτ => by
        calc _ = ‖(τ⁻¹ • W τ - t⁻¹ • W t) + (t⁻¹ • W t - y)‖ := by congr 1; abel
          _ ≤ (C + 2) * e + 2 * e := (norm_add_le _ _).trans (add_le_add (hW1 τ hτ) i1)
          _ = _ := by ring
      have hW'y : ∀ τ ∈ Icc t (2 * t), ‖τ⁻¹ • W' τ - y‖ ≤ δ := fun τ hτ => by
        calc _ = ‖τ⁻¹ • D τ + (τ⁻¹ • W τ - y)‖ := by rw [hZD]; congr 1; abel
          _ ≤ δ / 2 + (C + 4) * e := (norm_add_le _ _).trans (add_le_add (hDz τ hτ) (hWy τ hτ))
          _ ≤ _ := by linarith
      have hwin := form_window (V := V) (T := T y) (B := B y) (I := I) (μ := μ) (κ := κ) (ε := ε) (l := l) (C := C)
        (hBs y hy) hIs (fun a => (by positivity : (0 : ℝ) ≤ c₀ * ‖a‖ ^ 2).trans (hI0 a)) (hmain y hy) (by linarith) hl0.le
        (hCB y hy) hCI (hCT y hy) hC0.le hε0.le hε1 (by linarith) ht0 (D := D)
        (D' := fun x => V (x⁻¹ • W' x) - V (x⁻¹ • W x))
        ((hW'.1.sub hW.1).mono fun x hx => htt.trans hx.1)
        (fun x hx => ((hW'.2 x (htt.trans hx.1)).2.sub (hW.2 x (htt.trans hx.1)).2)) (fun x hx => by
          have hx0 : 0 < x := ht0.trans_le hx.1
          have hx' : x ∈ Icc t (2 * t) := ⟨hx.1, hx.2.le⟩
          have q1 := hstr y hy (x⁻¹ • W' x) (x⁻¹ • W x) (hW'y x hx') ((hWy x hx').trans (by linarith))
          rw [← hZD] at q1
          have q2 : x • (V (x⁻¹ • W' x) - V (x⁻¹ • W x)) - T y (D x) =
              x • (V (x⁻¹ • W' x) - V (x⁻¹ • W x) - T y (x⁻¹ • D x)) := by
            rw [smul_sub x (V (x⁻¹ • W' x) - V (x⁻¹ • W x)), map_smul, smul_inv_smul₀ hx0.ne']
          rw [q2, norm_smul, Real.norm_of_nonneg hx0.le]
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hx0).le] at q1
          calc x * ‖V (x⁻¹ • W' x) - V (x⁻¹ • W x) - T y (x⁻¹ • D x)‖ ≤ x * (ε * (x⁻¹ * ‖D x‖)) := by gcongr
            _ = _ := by field_simp)
      obtain ⟨⟨y', hy', j1⟩, -⟩ := hW.2 (2 * t) (by linarith)
      have hend : 2 * t ∈ Icc t (2 * t) := ⟨by linarith, le_rfl⟩
      have hyy : ‖y - y'‖ < δ' := by
        calc _ = ‖((2 * t)⁻¹ • W (2 * t) - y') - ((2 * t)⁻¹ • W (2 * t) - y)‖ := by congr 1; abel
          _ ≤ e + (C + 4) * e := (norm_sub_le _ _).trans (add_le_add j1 (hWy _ hend))
          _ = (C + 5) * e := by ring
          _ < _ := he2
      have hBy : ‖B y - B y'‖ ≤ l * c₀ := by
        exact (hBu y hy y' hy' hyy).le
      have hnew : ((2 : ℝ) ^ (2 * μ)) ^ (k + 1) * b ≤ B y' (D (2 * t)) (D (2 * t)) := by
        set a := D (2 * t)
        have q1 : (B y - B y') a a ≤ l * c₀ * ‖a‖ ^ 2 := by
          refine (le_abs_self _).trans (((B y - B y').le_opNorm₂ a a).trans ?_)
          rw [mul_assoc, ← sq]; gcongr
        have q2 : l * (c₀ * ‖a‖ ^ 2) ≤ l * I a a := mul_le_mul_of_nonneg_left (hI0 a) hl0.le
        have q3 : (B y - B y') a a = B y a a - B y' a a := rfl
        have q4 : ((2 : ℝ) ^ (2 * μ)) ^ (k + 1) * b ≤ 2 ^ (2 * μ) * B y (D t) (D t) := by
          rw [pow_succ, mul_comm _ ((2 : ℝ) ^ (2 * μ)), mul_assoc]
          exact mul_le_mul_of_nonneg_left i3 (Real.rpow_pos_of_pos two_pos _).le
        linarith
      refine ⟨y', hy', j1.trans (by linarith), ?_, hnew⟩
      by_contra hbig
      push Not at hbig
      obtain ⟨⟨y'', hy'', j2⟩, -⟩ := hW'.2 (2 * t) (by linarith)
      have hvd : ‖(2 * t)⁻¹ • D (2 * t) - (y'' - y')‖ ≤ 3 * e := by
        rw [hZD]
        calc _ = ‖((2 * t)⁻¹ • W' (2 * t) - y'') - ((2 * t)⁻¹ • W (2 * t) - y')‖ := by congr 1; abel
          _ ≤ e + e := (norm_sub_le _ _).trans (add_le_add j2 j1)
          _ ≤ _ := by linarith
      have hv1 : δ / 8 ≤ ‖y'' - y'‖ := by
        have := norm_sub_norm_le ((2 * t)⁻¹ • D (2 * t)) (y'' - y')
        linarith
      have hv2 : ‖y'' - y'‖ ≤ δ := by
        have q1 := norm_sub_norm_le (y'' - y') ((2 * t)⁻¹ • D (2 * t))
        rw [norm_sub_rev (y'' - y')] at q1
        have q2 := hDz _ hend
        linarith
      have hst := form_static (B := B y') (T := T y') (d := (2 * t)⁻¹ • D (2 * t)) (v := y'' - y') (η := 3 * e)
        (r := δ / 8) (R := δ) (C := C) (ε := ε) (hmain y' hy') hμ hκ (hCB y' hy') hC0.le hε2 (by positivity) (by
          have := hstr y' hy' y'' y' hv2 (by simpa using hδ.le)
          rwa [hV y'' hy'', hV y' hy'] at this) hvd (by positivity) hv1 hv2 ((hDz _ hend).trans (by linarith)) he3
      have hpos : 0 < B y' (D (2 * t)) (D (2 * t)) := lt_of_lt_of_le (by positivity) hnew
      have hsm : B y' ((2 * t)⁻¹ • D (2 * t)) ((2 * t)⁻¹ • D (2 * t)) = (2 * t)⁻¹ * ((2 * t)⁻¹ * B y' (D (2 * t)) (D (2 * t))) := by
        simp [map_smul]
      rw [hsm] at hst
      exact absurd hst (not_lt.2 (by positivity))
  -- the growth contradicts the bound on the difference
  have hr : 1 < (2 : ℝ) ^ (2 * μ) / 4 := by
    rw [lt_div_iff₀ (by norm_num), one_mul]
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop (C * (δ / 4 * t₀) ^ 2 / b)) |>.exists
  obtain ⟨y, hy, -, i2, i3⟩ := claim k
  have ht0 : (0 : ℝ) < 2 ^ k * t₀ := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht0).le, inv_mul_le_iff₀ ht0] at i2
  have h3 : B y (D (2 ^ k * t₀)) (D (2 ^ k * t₀)) ≤ C * (2 ^ k * t₀ * (δ / 4)) ^ 2 := by
    refine (le_abs_self _).trans (((B y).le_opNorm₂ _ _).trans ?_)
    rw [mul_assoc, ← sq]
    exact mul_le_mul (hCB y hy) (pow_le_pow_left₀ (norm_nonneg _) i2 2) (by positivity) hC0.le
  rw [div_lt_iff₀ hb, div_pow ((2 : ℝ) ^ (2 * μ))] at hk
  replace hk : C * (δ / 4 * t₀) ^ 2 * 4 ^ k < ((2 : ℝ) ^ (2 * μ)) ^ k * b := by
    have h9 := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < 4 ^ k by positivity)
    have h10 : ((2 : ℝ) ^ (2 * μ)) ^ k / 4 ^ k * b * 4 ^ k = ((2 : ℝ) ^ (2 * μ)) ^ k * b := by field_simp
    rwa [h10] at h9
  have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : C * (2 ^ k * t₀ * (δ / 4)) ^ 2 = C * (δ / 4 * t₀) ^ 2 * 4 ^ k := by rw [← h4]; ring
  rw [h5] at h3
  exact absurd (i3.trans h3) (not_le.2 hk)

end SchattenSteepestFlowDeepLinearNetworksEscapes
