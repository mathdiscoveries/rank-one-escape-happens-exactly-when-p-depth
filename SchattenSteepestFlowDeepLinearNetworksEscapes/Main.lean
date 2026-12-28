/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.EarlyAE
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Flows
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapVolume
public import SchattenSteepestFlowDeepLinearNetworksEscapes.FullFlow

/-!
# Main theorems

The 11 compared theorems of `Challenge.lean`, proved unconditionally in pure-kernel Lean 4:
`sharp_rank_one_threshold`, `sharp_threshold`, `rank_one_escape`, `rank_one_escape_equal`,
`rank_two_escape`, `rank_one_escape_any_rank`, `small_starts_learn_top`, `loss_derivative`,
`early_flow_is_limit`, `solutions_exist`, and `solutions_not_unique`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

section Helpers
variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Rank-two `RankCond` helper for `rank_one_escape` and `rank_one_escape_equal`. -/
theorem rankCond_two_of_ne_svals (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L)
    {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ)
    {c : ℝ} (hc1 : c ≠ s₁) (hc2 : c ≠ s₂) :
    RankCond (h := h) p M c 2 := by
  have hSVD := compactSVD_pair h12 h2 hU hV hM
  have hkM : svdK M = 2 := by rw [← svdK_eq_rank, hSVD.rank_eq]
  have hs0 : sval M 0 = s₁ := by have := hSVD.sval_eq 0; simpa using this
  have hs1 : sval M 1 = s₂ := by have := hSVD.sval_eq 1; simpa using this
  right
  refine ⟨le_rfl, fun y hy l => ⟨?_, fun W => (svdK_grad_le_svdK M W l).trans hkM.le⟩⟩
  obtain ⟨k, σ, Q, e, hk0, hσ, hsum, rfl, hQ, he⟩ := level_form (by omega) hp hy
  have hc := level_pos (by omega) hp hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hk2 : k = 2 := by
    have hle : k ≤ 2 := by
      have := Fintype.card_le_of_embedding e
      simpa [hkM] using this
    by_contra hne
    have hk1 : k = 1 := by omega
    subst hk1
    rw [Fin.sum_univ_one] at hsum
    have hσ0 : σ 0 = 1 := by
      have h1 : (σ 0 ^ (p : ℝ)) ^ (1 / (p : ℝ)) = 1 ^ (1 / (p : ℝ)) := by rw [hsum]
      rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h1
    have hce := he 0
    rw [hσ0, Real.one_rpow, mul_one] at hce
    have hev : (e 0 : ℕ) = 0 ∨ (e 0 : ℕ) = 1 := by have := (e 0).2; omega
    rcases hev with h0 | h1
    · rw [h0, hs0] at hce; exact hc1 hce.symm
    · rw [h1, hs1] at hce; exact hc2 hce.symm
  subst hk2
  rw [← svdK_eq_rank, grad_diag hL hQ.1 hQ.2.1 hQ.2.2]
  refine rank_dec (hQ.1 _) (hQ.1 _) fun i => ?_
  have h1 : 0 < c * σ i ^ ((p : ℝ) - L) := mul_pos hc (Real.rpow_pos_of_pos (hσ i) _)
  have h2 : 0 < ∏ j ∈ Finset.univ.erase l, σ i := Finset.prod_pos fun _ _ => hσ i
  exact (mul_pos h1 h2).ne'

/-- `topPair U V` has rank at most one. -/
theorem rank_topPair_le_one {m n : ℕ} (U : Matrix (Fin m) (Fin 2) ℝ) (V : Matrix (Fin n) (Fin 2) ℝ) :
    (topPair U V).rank ≤ 1 := by
  have h1 : topPair U V = (Matrix.of fun i (_ : Fin 1) => U i 0) * (Matrix.of fun (_ : Fin 1) j => V j 0) := by
    ext i j; simp [topPair, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [h1]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))

end Helpers

/-! ## The two flows -/

/-- **The pairing in the full flow is the descent rate of the loss.** For all widths, weights and `M`: if layer
`l` moves from `W_l` in the direction `X`, the derivative of `(1/2) ‖M - P(W)‖_F²` is `-⟨G_l, X⟩`, with `G_l` as
in `layerPairing` for `R = M - P(W)`. So the maximisers in `Flow` are the directions of steepest descent. -/
theorem loss_derivative {L : ℕ} {h : Fin (L + 1) → ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    HasDerivAt (fun τ : ℝ => loss M (Function.update W l (W l + τ • X)))
      (-layerPairing (M - net W) W l X) 0 :=
  hasDerivAt_loss M W l X

/-- **The early flow is the limit of the full flow near zero.** Let `L ≥ 2` and `1 < p < ∞`, let `ε_n → 0` with
`ε_n > 0`, and let `W_n` be solutions of the full flow from `ε_n W̄`, for any weights `W̄` and any `M`. A
subsequence of the rescaled curves `x ↦ W_n(ε_n x) / ε_n` converges, uniformly on every interval `[0, T]`, to a
solution of the early flow from `W̄`. -/
theorem early_flow_is_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) (Wbar : Layers h)
    (ε : ℕ → ℝ) (W : ℕ → ℝ → Layers h) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hW : ∀ n, Flow p M (W n) ∧ W n 0 = ε n • Wbar) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ EarlyFlow p M Y ∧ Y 0 = Wbar ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n x => (ε (φ n))⁻¹ • W (φ n) (ε (φ n) * x)) Y atTop
        (Icc 0 T) :=
  rescaled_flow_limit hL M p hp Wbar ε W hε hε0 hW

/-- **Solutions exist.** For `L ≥ 2`, `1 < p < ∞`, all widths and every `M`, the full flow and the early flow
have a solution on `[0, ∞)` from all weights. So the statements about every solution from a start are never
empty. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) (W₀ : Layers h) :
    (∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀) ∧ ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = W₀ :=
  exists_flows hL M p (coe_gt hp) W₀

/-- **Solutions need not be unique.** Let `L ≥ 2`, `1 < p < ∞` and `M ≠ 0`, and let all hidden widths be at least
`2`. From zero weights, which are a start, both flows have the solution that stays at zero, and both have
another one, whose weights are not zero at some time `t ≥ 0`. -/
theorem solutions_not_unique {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) :
    UnitStart p (0 : Layers h) ∧
    (Flow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ W t ≠ 0) ∧
    (EarlyFlow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ W t ≠ 0) := by
  refine ⟨fun l => ?_, ⟨flow_iff_gflow.2 (gflow_zero hL hp M 1), ?_⟩,
    ⟨earlyFlow_iff_gflow.2 (gflow_zero hL hp M 0), ?_⟩⟩
  · change schatten p (0 : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ) ≤ 1
    rw [schatten_zero (zero_lt_one.trans (coe_gt hp)).ne']
    exact zero_le_one
  · obtain ⟨W, hW, hW0, ht⟩ := exists_second_solution hL hw hp hM (Or.inr rfl)
    exact ⟨W, flow_iff_gflow.2 hW, hW0, ht⟩
  · obtain ⟨W, hW, hW0, ht⟩ := exists_second_solution hL hw hp hM (Or.inl rfl)
    exact ⟨W, earlyFlow_iff_gflow.2 hW, hW0, ht⟩

/-! ## The early flow -/

/-- **Theorem 2, rank-two escape.** Let `p > L ≥ 2` with `p < ∞`, let all hidden widths be at least `2`, and let
`M = U diag(s_1, s_2) Vᵀ` with `s_1 ≥ s_2 > 0`, where `U` and `V` have orthonormal columns. The set of starts
with `⟨M, P(W̄)⟩ > s_1` has positive Lebesgue measure. From each of them, along every solution of the early
flow, `P(W(t)) / t ^ L` tends to the matrix `rankTwoLimit` as `t → ∞`. This matrix has rank two. -/
theorem rank_two_escape {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : L < p)
    (s₁ s₂ : ℝ) (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    0 < volume {Wbar : Layers h | UnitStart p Wbar ∧ s₁ < frob M (net Wbar)} ∧
    (∀ Wbar : Layers h, UnitStart p Wbar → s₁ < frob M (net Wbar) →
      ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
        Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (rankTwoLimit L p s₁ s₂ U V))) ∧
    (rankTwoLimit L p s₁ s₂ U V).rank = 2 := by
  have hSVD := compactSVD_pair h12 h2 hU hV hM
  have hw_all := pair_widths hw hU hV
  obtain ⟨O, hOopen, hOne, hOsub⟩ := positive_starts hL hp h12 h2 hSVD hw_all
  refine ⟨?_, fun Wbar hs hf W hW hW0 => ?_, rank_rankTwoLimit L p (h2.trans_le h12) h2 hU hV⟩
  · have := haar_layers h
    exact (hOopen.measure_pos volume hOne).trans_le (measure_mono hOsub)
  · exact rank_two_limit hL hp h12 h2 hSVD (earlyFlow_iff_gflow.1 hW) (by rw [hW0]; exact hs) (by rw [hW0]; exact hf)

/-- **Theorem 4, targets of arbitrary rank.** Let `L ≥ 2`, `1 < p ≤ 2` and `p < L`, let all hidden widths be at
least `2`, and let `M ≠ 0` have the largest singular value `s_1`, of any multiplicity. For almost every start,
along every solution of the early flow, the distance from `P(W(t)) / t ^ L` to the set of the matrices `a bᵀ`
with `|a| = |b| = 1`, `M b = s_1 a` and `Mᵀ a = s_1 b` tends to `0` as `t → ∞`. If `s_1` is simple and `u`, `v`
are unit vectors with `M v = s_1 u`, then `P(W(t)) / t ^ L → u vᵀ`. -/
theorem rank_one_escape_any_rank {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hp2 : p ≤ 2) (hpL : p < L)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      TendsToSet (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) (topSingularProducts M)) ∧
    (sval M 1 < sval M 0 → ∀ (u : Fin (h (Fin.last L)) → ℝ) (v : Fin (h 0) → ℝ),
      u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → M *ᵥ v = sval M 0 • u →
        ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
          Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (Matrix.vecMulVec u v))) := by
  have hL0 : 0 < L := by omega
  have hpLe : p ≤ L := hpL.le
  have happ_top : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Approaches (fun t => t⁻¹ • W t) (levelSet p M (sval M 0)) := by
    have hk_pos : 0 < svdK M := svdK_pos_of_ne hM
    by_cases hk2 : 2 ≤ svdK M
    · have hw_all : ∀ k, 2 ≤ h k := fun k => by
        by_cases h0 : k = 0
        · subst h0; exact hk2.trans (svdK_le M)
        · by_cases hL' : k = Fin.last L
          · subst hL'
            have h1 : svdK M ≤ h (Fin.last L) := by
              rw [← svdK_eq_rank]; exact (Matrix.rank_le_card_height M).trans_eq (Fintype.card_fin _)
            exact hk2.trans h1
          · exact hw k h0 hL'
      have hreg := regular_ae_shallow hL hp hp2 hk2 hw_all
      refine approaches_top hL0 hp hpLe (hreg.mono fun w hw W hW hW0 => (hw.2 W hW hW0).2) fun c hcs _ => ?_
      exact ae_not_level hL0 hp (level_null (r := 2) hL hp hpL hcs (Or.inl hp2)) (hreg.mono fun w hw => hw.1)
    · have hk1 : svdK M = 1 := by omega
      have hw_rk : ∀ k, M.rank ≤ h k := fun k => by
        rw [svdK_eq_rank, hk1]
        by_cases h0 : k = 0
        · subst h0; by_contra hlt; apply hM; ext i j; exact absurd j.2 (by omega)
        · by_cases hL' : k = Fin.last L
          · subst hL'; by_contra hlt; apply hM; ext i j; exact absurd i.2 (by omega)
          · have := hw k h0 hL'; omega
      have hpos : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
          ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < frob M (net (W t)) :=
        (early_alignment_positive hL M hM hw_rk p hp).mono fun w hw W hW hW0 => hw W (earlyFlow_iff_gflow.2 hW) hW0
      refine approaches_top hL0 hp hpLe hpos fun c hcs ⟨y, hy⟩ => ?_
      -- Impossible for `c < sval M 0` when `svdK M = 1`
      exfalso
      obtain ⟨k, σ, Q, e, hk0, hσ, hsum, -, -, he⟩ := level_form hL0 hp hy
      have hk_eq1 : k = 1 := by
        have := Fintype.card_le_of_embedding e
        simp [hk1] at this; omega
      subst hk_eq1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
      rw [Fin.sum_univ_one] at hsum
      have hσ0 : σ 0 = 1 := by
        have h1 : (σ 0 ^ (p : ℝ)) ^ (1 / (p : ℝ)) = 1 ^ (1 / (p : ℝ)) := by rw [hsum]
        rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h1
      have he0 : (e 0 : ℕ) = 0 := by have := (e 0).2; omega
      have hce := he 0
      rw [he0, hσ0, Real.one_rpow, mul_one] at hce
      linarith
  constructor
  · filter_upwards [happ_top] with w hw _ W hW hW0
    simp only [net_scaled]
    exact tendsToSet_of_approaches (hw W (earlyFlow_iff_gflow.1 hW) hW0) fun y hy =>
      level_top_cases hL0 hp hpLe (fun h => absurd h hpL.ne) hy
  · intro hs u v hu hv hMv
    filter_upwards [happ_top] with w hw _ W hW hW0
    simp only [net_scaled]
    exact tendsto_of_approaches (hw W (earlyFlow_iff_gflow.1 hW) hW0) fun y hy =>
      ⟨continuous_net.continuousAt, topProducts_simple hM hs hu hv hMv (level_top_cases hL0 hp hpLe (fun h => absurd h hpL.ne) hy)⟩

/-- **Theorem 1(b), rank-one escape for equal singular values.** Let `L ≥ 2` and `1 < p < L`, let all hidden
widths be at least `2`, and let `M = s U Vᵀ` with `s > 0`, where `U` and `V` have two orthonormal columns. For
almost every start, along every solution of the early flow, the distance from `P(W(t)) / t ^ L` to the set of
the matrices `U x xᵀ Vᵀ` with `|x| = 1` tends to `0` as `t → ∞`. -/
theorem rank_one_escape_equal {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p < L)
    (s : ℝ) (hs : 0 < s)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s, s] * Vᵀ) :
    ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      TendsToSet (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) (rotatedPairs U V) := by
  have hL0 : 0 < L := by omega
  have hSVD := compactSVD_pair le_rfl hs hU hV hM
  have hw_all := pair_widths hw hU hV
  have hs0 : sval M 0 = s := by have := hSVD.sval_eq 0; simpa using this
  have hreg := regular_ae hL hp le_rfl hSVD hw_all
  have happ_top : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Approaches (fun t => t⁻¹ • W t) (levelSet p M (sval M 0)) := by
    refine approaches_top hL0 hp hpL.le (hreg.mono fun w hw W hW hW0 => (hw.2 W hW hW0).2) fun c hcs _ => ?_
    have hne : c ≠ s := by rw [hs0] at hcs; exact hcs.ne
    exact ae_not_level hL0 hp (level_null (r := 2) hL hp hpL hcs
      (rankCond_two_of_ne_svals hL hp hpL le_rfl hs hU hV hM hne hne)) (hreg.mono fun w hw => hw.1)
  filter_upwards [happ_top] with w hw _ W hW hW0
  simp only [net_scaled]
  exact tendsToSet_of_approaches (hw W (earlyFlow_iff_gflow.1 hW) hW0) fun y hy =>
    topProducts_rotated hs hU hV hM hs0 (level_top_cases hL0 hp hpL.le (fun h => absurd h hpL.ne) hy)

/-- **Theorem 1(a), rank-one escape.** Let `L ≥ 2` and `1 < p ≤ L`, let all hidden widths be at least `2`, and
let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns. For almost every
start, every solution of the early flow satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ` as `t → ∞`. -/
theorem rank_one_escape {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p ≤ L)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V)) := by
  have hL0 : 0 < L := by omega
  have hSVD := compactSVD_pair h12.le h2 hU hV hM
  have hw_all := pair_widths hw hU hV
  have hs0 : sval M 0 = s₁ := by have := hSVD.sval_eq 0; simpa using this
  have hs1 : sval M 1 = s₂ := by have := hSVD.sval_eq 1; simpa using this
  have hMne : M ≠ 0 := fun h0 => by rw [h0, sval_zero_matrix] at hs0; linarith
  have hreg := regular_ae hL hp le_rfl hSVD hw_all
  have happ_top : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Approaches (fun t => t⁻¹ • W t) (levelSet p M (sval M 0)) := by
    refine approaches_top hL0 hp hpL (hreg.mono fun w hw W hW hW0 => (hw.2 W hW hW0).2) fun c hcs ⟨y, hy⟩ => ?_
    by_cases hcs2 : c = s₂
    · subst hcs2
      exact second_level_null hL hp hpL h12 h2 hU hV hM hw
    · rcases hpL.lt_or_eq with hpLt | hpEq
      · have hne1 : c ≠ s₁ := by rw [hs0] at hcs; exact hcs.ne
        exact ae_not_level hL0 hp (level_null (r := 2) hL hp hpLt hcs
          (rankCond_two_of_ne_svals hL hp hpLt h12.le h2 hU hV hM hne1 hcs2)) (hreg.mono fun w hw => hw.1)
      · -- For `p = L`, the only possible levels are `s₁` and `s₂`
        exfalso
        obtain ⟨k, σ, Q, e, hk0, hσ, -, -, -, he⟩ := level_form hL0 hp hy
        have hce := he ⟨0, hk0⟩
        rw [show ((p : ℝ) - L) = 0 by rw [hpEq]; simp, Real.rpow_zero, mul_one] at hce
        have hkM : svdK M = 2 := by rw [← svdK_eq_rank, hSVD.rank_eq]
        have hev : (e ⟨0, hk0⟩ : ℕ) = 0 ∨ (e ⟨0, hk0⟩ : ℕ) = 1 := by have := (e ⟨0, hk0⟩).2; omega
        rcases hev with h0 | h1
        · rw [h0, hs0] at hce; rw [hs0] at hcs; linarith
        · rw [h1, hs1] at hce; exact hcs2 hce.symm
  have hu0 : (fun i => U i 0) ⬝ᵥ (fun i => U i 0) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hU 0) 0
  have hv0 : (fun j => V j 0) ⬝ᵥ (fun j => V j 0) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV 0) 0
  have hMv0 : M *ᵥ (fun j => V j 0) = sval M 0 • (fun i => U i 0) := by
    rw [hs0, hM]
    funext i
    have hV10 : (fun j => V j 1) ⬝ᵥ (fun j => V j 0) = 0 := by
      simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV 1) 0
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ x, (U i 0 * s₁ * V x 0 + U i 1 * s₂ * V x 1) * V x 0 =
        U i 0 * s₁ * (∑ x, V x 0 * V x 0) + U i 1 * s₂ * (∑ x, V x 1 * V x 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    have hV00 : ∑ x, V x 0 * V x 0 = 1 := hv0
    have hV10' : ∑ x, V x 1 * V x 0 = 0 := hV10
    rw [hV00, hV10']; ring
  filter_upwards [happ_top] with w hw _ W hW hW0
  simp only [net_scaled]
  exact tendsto_of_approaches (hw W (earlyFlow_iff_gflow.1 hW) hW0) fun y hy =>
    ⟨continuous_net.continuousAt, topProducts_simple hMne (by rw [hs0, hs1]; exact h12) hu0 hv0 hMv0
      (level_top_cases hL0 hp hpL (fun _ => by rw [hs0, hs1]; exact h12) hy)⟩

/-! ## The full flow from small starts -/

/-- **Theorem 3, small starts learn only the top direction.** Let `L ≥ 2` and `1 < p ≤ L`, let all hidden
widths be at least `2`, and let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have
orthonormal columns. For almost every start `W̄` and for solutions of the full flow from `ε W̄`:
1. `‖P(W(t)) - t ^ L u_1 v_1ᵀ‖_F → 0` as `ε → 0`, uniformly for `0 ≤ t ≤ (s_1 - s_2) ^ (1/L)` and over all
   solutions from `ε W̄`;
2. at the time `(s_1 - s_2) ^ (1/L)` the residual `M - P(W)` tends to `s_2 U Vᵀ` as `ε → 0`, uniformly over all
   solutions from `ε W̄`.
The matrix `s_2 U Vᵀ` has exactly two nonzero singular values, both equal to `s_2`. -/
theorem small_starts_learn_top {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p ≤ L)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar →
      ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
        Flow p M W → W 0 = ε • Wbar →
          (∀ t : ℝ, 0 ≤ t → t ≤ (s₁ - s₂) ^ (1 / (L : ℝ)) →
            schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η) ∧
          schatten 2 (M - net (W ((s₁ - s₂) ^ (1 / (L : ℝ)))) - s₂ • (U * Vᵀ)) ≤ η) ∧
    ∀ i : ℕ, sval (s₂ • (U * Vᵀ)) i = if i < 2 then s₂ else 0 := by
  refine ⟨?_, sval_residual_end h2 hU hV⟩
  filter_upwards [rank_one_escape hL hw p hp hpL s₁ s₂ h12 h2 U V hU hV M hM] with Wbar hWbar hunit
  exact small_start_tracks_top hL hp hpL h12 h2 hU hV hM hunit (hWbar hunit)

/-! ## The sharp threshold -/

/-- **Corollary, the sharp threshold.** Let `L ≥ 2` and `1 < p < ∞`, let all hidden widths be at least `2`, and
let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns. The property
"for almost every start, every solution of the early flow satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ`" holds if
and only if `p ≤ L`. -/
theorem sharp_threshold {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V))) ↔ p ≤ L := by
  constructor
  · intro hall
    by_contra hnot
    have hpGt : L < p := not_le.1 hnot
    obtain ⟨hpos, hlim2, hrank2⟩ := rank_two_escape hL hw p hpGt s₁ s₂ h12.le h2 U V hU hV M hM
    -- Pick `Wbar` where both the `a.e.` property and the rank-two escape condition hold
    have hex : ∃ Wbar : Layers h, (UnitStart p Wbar ∧ s₁ < frob M (net Wbar)) ∧
        (UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
          Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V))) := by
      by_contra hnone
      push Not at hnone
      have hsub : {Wbar : Layers h | UnitStart p Wbar ∧ s₁ < frob M (net Wbar)} ⊆
          {Wbar : Layers h | ¬ (UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
            Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V)))} := fun Wbar hW => by
        obtain ⟨hs, W, hWe, hW0, hnt⟩ := hnone Wbar hW
        intro H; exact hnt (H hs W hWe hW0)
      have hnull : volume {Wbar : Layers h | UnitStart p Wbar ∧ s₁ < frob M (net Wbar)} = 0 :=
        measure_mono_null hsub (ae_iff.1 hall)
      rw [hnull] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨Wbar, ⟨hunit, hf⟩, h1⟩ := hex
    obtain ⟨W, hWe, hW0⟩ := (solutions_exist hL M p hp Wbar).2
    have hlim1 := h1 hunit W hWe hW0
    have hlim2' := hlim2 Wbar hunit hf W hWe hW0
    have heq : topPair U V = rankTwoLimit L p s₁ s₂ U V := tendsto_nhds_unique hlim1 hlim2'
    have hle1 := rank_topPair_le_one U V
    rw [heq, hrank2] at hle1
    omega
  · intro hpL
    exact rank_one_escape hL hw p hp hpL s₁ s₂ h12 h2 U V hU hV M hM

/-- **The main statement.** Let `L ≥ 2` and `1 < p < ∞`, let all hidden widths be at least `2`, and let
`M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns.
1. The following holds if and only if `p ≤ L`: for almost every start, every solution of the early flow
   satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ` as `t → ∞`.
2. If `p > L`, there is a nonempty open set of starts from which, along every solution of the early flow,
   `P(W(t)) / t ^ L` tends to the matrix `rankTwoLimit`, which has rank two.
3. If `p ≤ L`, then for almost every start `W̄` the full flow from `ε W̄` satisfies
   `‖P(W(t)) - t ^ L u_1 v_1ᵀ‖_F → 0` as `ε → 0`, uniformly for `0 ≤ t ≤ (s_1 - s_2) ^ (1/L)` and over all
   solutions from `ε W̄`. -/
theorem sharp_rank_one_threshold {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    ((∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
        Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V))) ↔ p ≤ L) ∧
    (L < p → (rankTwoLimit L p s₁ s₂ U V).rank = 2 ∧
      ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧ (∀ Wbar ∈ O, UnitStart p Wbar) ∧
        ∀ Wbar ∈ O, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
          Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (rankTwoLimit L p s₁ s₂ U V))) ∧
    (p ≤ L → ∀ᵐ Wbar : Layers h, UnitStart p Wbar →
      ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
        Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → t ≤ (s₁ - s₂) ^ (1 / (L : ℝ)) →
          schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η) := by
  refine ⟨sharp_threshold hL hw p hp s₁ s₂ h12 h2 U V hU hV M hM, fun hpGt => ?_, fun hpL => ?_⟩
  · have hSVD := compactSVD_pair h12.le h2 hU hV hM
    have hw_all := pair_widths hw hU hV
    obtain ⟨O, hOopen, hOne, hOsub⟩ := positive_starts hL hpGt h12.le h2 hSVD hw_all
    refine ⟨rank_rankTwoLimit L p (h2.trans h12) h2 hU hV, O, hOopen, hOne,
      fun Wbar hW => (hOsub Wbar hW).1, fun Wbar hW W hWe hW0 => ?_⟩
    exact rank_two_limit hL hpGt h12.le h2 hSVD (earlyFlow_iff_gflow.1 hWe)
      (by rw [hW0]; exact (hOsub Wbar hW).1) (by rw [hW0]; exact (hOsub Wbar hW).2)
  · filter_upwards [(small_starts_learn_top hL hw p hp hpL s₁ s₂ h12 h2 U V hU hV M hM).1]
      with Wbar hWbar hunit η hη
    obtain ⟨ε₀, hε₀, h1⟩ := hWbar hunit η hη
    exact ⟨ε₀, hε₀, fun ε hε W hW hW0 => (h1 ε hε W hW hW0).1⟩

end SchattenSteepestFlowDeepLinearNetworksEscapes
