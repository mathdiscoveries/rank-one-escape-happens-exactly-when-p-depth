/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Smooth
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SymForm
public import SchattenSteepestFlowDeepLinearNetworksEscapes.RepelForm

/-!
# Starts that stay near a repelling part of the critical set

For `L ≥ 1` and `1 < p < ∞`: if two trapped curves near the critical weights with alignment `c` never differ by
a nonzero multiple of a certain direction, then the starts from which a solution stays near these weights
form a null set. This is the end of the proof of Lemma 5.2 of the written proof, with translates along one
direction in place of a Lipschitz graph.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The critical weights with alignment `c`. -/
def levelSet (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) : Set (Layers h) :=
  {W | W ∈ criticalSet p M ∧ align p M W = c}

theorem isCompact_levelSet (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) :
    IsCompact (levelSet p M c) := by
  have h1 : levelSet p M c = criticalSet p M ∩ {W : Layers h | frob M (net W) = c} := by
    ext W
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (criticalSet_align hL (coe_gt hp) h1).symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (criticalSet_align hL (coe_gt hp) h1).trans h2⟩
  rw [h1]
  exact (isCompact_criticalSet hL (coe_gt hp) M).inter_right (isClosed_eq (continuous_f M) continuous_const)

/-- The starts of the early flow from which some solution, divided by `n + t`, stays within `e` of the critical weights
with alignment `c`. -/
def shadow (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c e : ℝ) (n : ℕ) : Set (Layers h) :=
  {x | ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = x ∧ ∀ t : ℝ, 0 ≤ t → ((n : ℝ) + t)⁻¹ • Y t ∈ Metric.cthickening e (levelSet p M c)}

theorem isClosed_shadow {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c e : ℝ) (n : ℕ) :
    IsClosed (shadow p M c e n) := by
  refine IsSeqClosed.isClosed fun x w hx hw => ?_
  choose Y hY hY0 hYt using hx
  obtain ⟨φ, Z, hφ, hZ, hZ0, hu⟩ := exists_limit_gflow (coe_gt hp) M (c := fun _ => 0) (c₀ := 0) tendsto_const_nhds
    (z := Y) hY (w := w) (by simpa only [hY0] using hw)
  refine ⟨Z, hZ, hZ0, fun t ht => ?_⟩
  have h1 := (hu t).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  exact Metric.isClosed_cthickening.mem_of_tendsto (h1.const_smul _) (Eventually.of_forall fun k => hYt (φ k) t ht)

/-- The assumption is the conclusion of `exists_repelling`. -/
theorem shadow_null (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    (hrep : ∃ e > (0 : ℝ), ∀ y ∈ levelSet p M c, ∃ X : Layers h, X ≠ 0 ∧ ∀ t₀ > (0 : ℝ), ∀ W W' : ℝ → Layers h,
      TrappedFrom (levelSet p M c) (fun W => dirL p M W) e t₀ W → TrappedFrom (levelSet p M c) (fun W => dirL p M W) e t₀ W' →
      ‖t₀⁻¹ • W t₀ - y‖ ≤ 2 * e → ‖t₀⁻¹ • W' t₀ - y‖ ≤ 2 * e → ∀ a : ℝ, W' t₀ - W t₀ = a • X → a = 0) :
    ∃ e > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → volume (shadow (h := h) p M c e n) = 0 := by
  obtain ⟨e₁, he₁, hrep⟩ := hrep
  have hK := isCompact_levelSet (h := h) hL hp M c
  -- the gradients do not vanish near the critical weights
  obtain ⟨e₂, he₂, hG⟩ : ∃ e₂ > (0 : ℝ), ∀ x ∈ Metric.cthickening e₂ (levelSet (h := h) p M c), ∀ l, grad M x l ≠ 0 := by
    have hopen : IsOpen {W : Layers h | ∀ l, grad M W l ≠ 0} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_ne.preimage (continuous_grad_right M l)
    obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hopen fun W hW l => (dirL_critical hp hW.1 l).1
    exact ⟨δ, hδ, fun x hx => h1 hx⟩
  set e := min e₁ e₂ with hedef
  have he : 0 < e := lt_min he₁ he₂
  have hthick : ∀ x : Layers h, x ∈ Metric.cthickening e (levelSet p M c) → ∃ W ∈ levelSet p M c, ‖x - W‖ ≤ e := fun x hx => by
    rw [hK.cthickening_eq_biUnion_closedBall he.le] at hx
    simpa [dist_eq_norm] using hx
  refine ⟨e, he, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have htr : ∀ Y : ℝ → Layers h, GFlow p M 0 Y →
      (∀ t : ℝ, 0 ≤ t → ((n : ℝ) + t)⁻¹ • Y t ∈ Metric.cthickening e (levelSet p M c)) →
      TrappedFrom (levelSet p M c) (fun W => dirL p M W) e₁ n (fun t => Y (t - n)) := fun Y hY hYt => by
    have hGt : ∀ t, 0 ≤ t → ∀ l, grad M (Y t) l ≠ 0 := fun t ht l h0 => by
      have h1 := hG _ (Metric.cthickening_mono (min_le_right _ _) _ (hYt t ht)) l
      rw [grad_smul, h0, smul_zero] at h1
      exact h1 rfl
    refine ⟨?_, fun t ht => ⟨?_, ?_⟩⟩
    · have h1 := (hY.speed (coe_gt hp)).continuousOn (zero_lt_one.trans (coe_gt hp)).ne'
      exact h1.comp (continuous_id.sub continuous_const).continuousOn fun t ht => sub_nonneg.2 ht
    · obtain ⟨W, hW, hd⟩ := hthick _ (hYt (t - n) (sub_nonneg.2 ht))
      rw [add_sub_cancel] at hd
      exact ⟨W, hW, hd.trans (min_le_left _ _)⟩
    · have ht0 : 0 < t := hn0.trans_le ht
      simp only
      rw [dirL_smul hp M (inv_pos.2 ht0)]
      have h1 := hY.hasDerivWithinAt hp hGt (sub_nonneg.2 ht)
      have h2 : HasDerivWithinAt (fun s : ℝ => s - n) 1 (Ici t) t := ((hasDerivAt_id t).sub_const _).hasDerivWithinAt
      have h3 := h1.scomp t h2 (fun s hs => sub_le_sub_right (show t ≤ s from hs) _)
      rwa [one_smul] at h3
  obtain ⟨F, hFK, hFcov⟩ := hK.elim_finite_subcover_image (b := levelSet p M c) (c := fun W => Metric.ball W e)
    (fun W _ => Metric.isOpen_ball) (fun W hW => mem_biUnion hW (Metric.mem_ball_self he))
  have hcov : shadow p M c e n ⊆ ⋃ W ∈ F, shadow p M c e n ∩ {x | ‖(n : ℝ)⁻¹ • x - W‖ ≤ 2 * e} := by
    intro x hx
    obtain ⟨Y, -, hY0, hYt⟩ := id hx
    obtain ⟨W, hW, hd⟩ := hthick _ (hYt 0 le_rfl)
    obtain ⟨W', hW', hd'⟩ := mem_iUnion₂.1 (hFcov.2 hW)
    refine mem_iUnion₂.2 ⟨W', hW', hx, ?_⟩
    rw [add_zero, hY0] at hd
    rw [Metric.mem_ball, dist_eq_norm] at hd'
    calc ‖(n : ℝ)⁻¹ • x - W'‖ = ‖((n : ℝ)⁻¹ • x - W) + (W - W')‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * e := by linarith
  refine measure_mono_null hcov ((measure_biUnion_null_iff hFcov.1.countable).2 fun W hW => ?_)
  obtain ⟨ζ, hζ, hno⟩ := hrep W (hFK hW)
  have hmeas : MeasurableSet (shadow p M c e n ∩ {x : Layers h | ‖(n : ℝ)⁻¹ • x - W‖ ≤ 2 * e}) :=
    ((isClosed_shadow hp M c e n).inter (isClosed_le ((continuous_const_smul _).sub continuous_const).norm
      continuous_const)).measurableSet
  have := haar_layers h
  refine Measure.addHaar_eq_zero_of_disjoint_translates (volume : Measure (Layers h)) (fun k : ℕ => (1 / ((k : ℝ) + 1)) • ζ)
    ?_ ?_ hmeas
  · refine isBounded_iff_forall_norm_le.2 ⟨‖ζ‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    nlinarith [norm_nonneg ζ]
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨_, rfl, x₁, ⟨⟨Y, hY, hY0, hYt⟩, hx₁⟩, h1⟩ ⟨_, rfl, x₂, ⟨⟨Y', hY', hY'0, hY't⟩, hx₂⟩, h2⟩
  simp only at h1 h2
  set a : ℝ := 1 / ((i : ℝ) + 1) - 1 / ((j : ℝ) + 1) with ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply hij
    have h3 : (1 : ℝ) / ((j : ℝ) + 1) = 1 / ((i : ℝ) + 1) := by linarith
    have h4 : (j : ℝ) + 1 = i + 1 := by
      have := congrArg (fun x : ℝ => x⁻¹) h3
      simpa using this
    have h5 : (j : ℝ) = i := by linarith
    exact (Nat.cast_injective h5).symm
  have h3 : x₂ - x₁ = a • ζ := by
    have h4 : (1 / ((i : ℝ) + 1)) • ζ + x₁ = (1 / ((j : ℝ) + 1)) • ζ + x₂ := h1.trans h2.symm
    rw [ha, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm x₂, ← h4]
  have he1 : e ≤ e₁ := min_le_left _ _
  refine ha0 (hno n hn0 _ _ (htr Y hY hYt) (htr Y' hY' hY't) ?_ ?_ a ?_)
  · simp only [sub_self, hY0]; exact (show ‖(n : ℝ)⁻¹ • x₁ - W‖ ≤ 2 * e from hx₁).trans (by linarith)
  · simp only [sub_self, hY'0]; exact (show ‖(n : ℝ)⁻¹ • x₂ - W‖ ≤ 2 * e from hx₂).trans (by linarith)
  · simp only [sub_self, hY0, hY'0]; exact h3

/-- **Almost no start tends to a repelling level**, if the early flow is unique from almost every start. -/
theorem ae_not_level (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    (hnull : ∃ e > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → volume (shadow (h := h) p M c e n) = 0)
    (huniq : ∀ᵐ w : Layers h, ∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w →
      ∀ t, 0 ≤ t → Y t = Y' t) :
    ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      ¬ Approaches (fun t => t⁻¹ • W t) (levelSet p M c) := by
  obtain ⟨e, he, hnull⟩ := hnull
  have h1 : ∀ n : ℕ, ∀ᵐ w : Layers h, 1 ≤ n → ((∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w →
      Y' 0 = w → Y n = Y' n) → ∀ Y : ℝ → Layers h, GFlow p M 0 Y → Y 0 = w → Y n ∉ shadow p M c e n) := fun n => by
    by_cases hn : 1 ≤ n
    · filter_upwards [pullback_null hp M (hnull n hn) n.cast_nonneg] with w hw _ using hw
    · exact Eventually.of_forall fun w h0 => absurd h0 hn
  filter_upwards [ae_all_iff.2 h1, huniq] with w hw1 hw2 W hW hW0 happ
  have h2 := happ (Metric.thickening e (levelSet p M c)) Metric.isOpen_thickening (Metric.self_subset_thickening he _)
  obtain ⟨T', hT'⟩ := eventually_atTop.1 h2
  obtain ⟨n, hn⟩ := exists_nat_ge (max T' 1)
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  refine hw1 n hn1 (fun Y Y' hY hY' hY0 hY'0 => hw2 Y Y' hY hY' hY0 hY'0 n n.cast_nonneg) W hW hW0
    ⟨fun t => W (n + t), hW.shift (coe_gt hp) n.cast_nonneg, by simp only [add_zero], fun t ht => ?_⟩
  exact Metric.thickening_subset_cthickening _ _ (hT' _ (by linarith [le_max_left T' (1 : ℝ)]))

end SchattenSteepestFlowDeepLinearNetworksEscapes
