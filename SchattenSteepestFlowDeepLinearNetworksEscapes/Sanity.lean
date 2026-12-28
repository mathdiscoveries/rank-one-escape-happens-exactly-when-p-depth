/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.ScalarExample
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Main

/-!
# Sanity tests

1. For each compared theorem, objects that satisfy its hypotheses.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

The networks have two layers. The target is `diag(2, 1)` or, for equal singular values, `diag(1, 1)`, with all
widths `2`, or the `1 × 1` matrix `1` with all widths `1`; the last one is used wherever a solution of a flow is
needed. The solutions of the scalar network come from `Scalar.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem sharp_rank_one_threshold_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p)
      (s₁ s₂ : ℝ) (_ : s₂ < s₁) (_ : 0 < s₂)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3, by norm_num, 2, 1, one_lt_two, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem sharp_threshold_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p)
      (s₁ s₂ : ℝ) (_ : s₂ < s₁) (_ : 0 < s₂)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3, by norm_num, 2, 1, one_lt_two, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem rank_one_escape_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (_ : p ≤ L)
      (s₁ s₂ : ℝ) (_ : s₂ < s₁) (_ : 0 < s₂)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 2, one_lt_two, by norm_num, 2, 1, one_lt_two, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem rank_one_escape_equal_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (_ : p < L)
      (s : ℝ) (_ : 0 < s)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s, s] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3 / 2, by rw [← NNReal.coe_lt_coe]; norm_num, by rw [← NNReal.coe_lt_coe]; norm_num, 1, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem rank_two_escape_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : L < p)
      (s₁ s₂ : ℝ) (_ : s₂ ≤ s₁) (_ : 0 < s₂)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3, by norm_num, 2, 1, one_le_two, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem rank_one_escape_any_rank_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (_ : p ≤ 2) (_ : p < L) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0), True :=
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3 / 2, by rw [← NNReal.coe_lt_coe]; norm_num,
    by rw [← NNReal.coe_le_coe]; norm_num, by rw [← NNReal.coe_lt_coe]; norm_num, diagTarget,
    diagTarget_ne_zero, trivial⟩

theorem small_starts_learn_top_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (_ : p ≤ L)
      (s₁ s₂ : ℝ) (_ : s₂ < s₁) (_ : 0 < s₂)
      (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ) (_ : Uᵀ * U = 1)
      (_ : Vᵀ * V = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ), True := 
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 2, one_lt_two, by norm_num, 2, 1, one_lt_two, one_pos,
    1, 1, by simp, by simp, _, rfl, trivial⟩

theorem loss_derivative_nonvacuous :
    ∃ (L : ℕ) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (_ : Layers h)
      (l : Fin L) (_ : Fin (h l.succ) → Fin (h l.castSucc) → ℝ), True :=
  ⟨2, twos, diagTarget, 0, 0, 0, trivial⟩

theorem early_flow_is_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0) (_ : 1 < p) (Wbar : Layers h) (ε : ℕ → ℝ) (W : ℕ → ℝ → Layers h)
      (_ : ∀ n, 0 < ε n) (_ : Tendsto ε atTop (𝓝 0)) (_ : ∀ n, Flow p M (W n) ∧ W n 0 = ε n • Wbar),
      True := by
  have h0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  refine ⟨2, le_rfl, ones, unitTarget, 4, by norm_num, pair 1 1, fun n => 1 / ((n : ℝ) + 1),
    fun n t => pair (min (1 / ((n : ℝ) + 1) + t) 1) (min (1 / ((n : ℝ) + 1) + t) 1), h0,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ⟨flow_pair (by simp) (h0 n).le, ?_⟩, trivial⟩
  rw [smul_pair, mul_one]
  dsimp only
  rw [add_zero, min_eq_left (h1 n)]

theorem solutions_exist_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0) (_ : 1 < p) (_ : Layers h), True :=
  ⟨2, le_rfl, twos, diagTarget, 3, by norm_num, 0, trivial⟩

theorem solutions_not_unique_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (_ : M ≠ 0), True :=
  ⟨2, le_rfl, twos, fun _ _ _ => le_rfl, 3, by norm_num, diagTarget, diagTarget_ne_zero, trivial⟩

/-! ## Matrices -/

theorem frob_holds : frob !![1, 2; 3, 4] !![1, 0; 0, 1] = 5 := by
  rw [frob_eq_sum]
  simp [Fin.sum_univ_two]
  norm_num

theorem frob_fails : frob !![1, 2; 3, 4] !![1, 0; 0, 1] ≠ 10 := by
  rw [frob_holds]
  norm_num

theorem sval_holds : sval !![-3] 0 = 3 := by
  rw [sval_one]
  simp

theorem sval_fails : sval !![-3] 0 ≠ -3 := by
  rw [sval_holds]
  norm_num

theorem schatten_two_holds : schatten 2 !![3, 4] = 5 := by
  rw [schatten_two, frob_eq_sum, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

theorem schatten_top_holds : schatten ∞ !![-3] = 3 := by
  rw [schatten_one ENNReal.top_ne_zero]
  simp

theorem schatten_fails : schatten 2 !![3, 4] ≠ 7 := by
  rw [schatten_two_holds]
  norm_num

/-! ## Networks and the two flows -/

theorem layers_holds : Subsingleton (Layers (L := 2) fun _ => 0) :=
  ⟨fun _ _ => funext fun _ => funext fun i => Fin.elim0 i⟩

theorem layers_fails : ¬ Subsingleton (Layers ones) := fun H => by
  have := H.elim (pair 0 0) (pair 1 1)
  rw [pair_inj] at this
  exact zero_ne_one this.1

theorem net_holds : net (pair 2 3) = (6 : ℝ) • unitTarget := by
  rw [net_pair]
  norm_num

theorem net_fails : net (pair 2 3) ≠ (5 : ℝ) • unitTarget := fun H => by
  have := congrFun (congrFun H 0) 0
  rw [net_apply, Matrix.smul_apply, unitTarget_apply, pair_zero, pair_one] at this
  norm_num at this

theorem loss_holds : loss unitTarget (pair 1 3) = 2 := by
  rw [loss_ones, pair_zero, pair_one]
  norm_num

theorem loss_fails : loss unitTarget (pair 1 3) ≠ 0 := by
  rw [loss_holds]
  norm_num

theorem layerPairing_holds : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) = 15 := by
  rw [layerPairing_zero, pair_one]
  norm_num

theorem layerPairing_fails : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) ≠ 10 := by
  rw [layerPairing_holds]
  norm_num

theorem isSteepest_holds : IsSteepest 4 unitTarget (pair 1 1) 0 (pair 1 1 0) := by
  rw [← one_smul ℝ unitTarget, scalar_isSteepest_iff (by norm_num)]
  exact ⟨by simp [pair_zero], fun y hy => steepest_one zero_le_one zero_le_one y hy⟩

theorem isSteepest_fails : ¬ IsSteepest 4 unitTarget (pair 1 1) 0 (pair 0 0 0) := fun H => by
  rw [← one_smul ℝ unitTarget, scalar_isSteepest_iff (by norm_num)] at H
  have := steepest_eq_one one_pos one_pos H.1 H.2
  rw [pair_zero] at this
  exact zero_ne_one this

theorem isPath_holds : IsPath (fun t => pair (1 + t) (2 + t)) :=
  (earlyFlow_pair (p := 4) (by norm_num) one_pos two_pos).1

theorem isPath_fails : ¬ IsPath (fun t => pair (if t ≤ 1 then 0 else 1) 0) := fun H => by
  have hc := (H.entry 0 0 0).continuousOn le_rfl (zero_le_two (α := ℝ))
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_two (α := ℝ)) hc
    (show (1 / 2 : ℝ) ∈ Icc _ _ by simp only [pair_zero]; norm_num)
  simp only [pair_zero] at ht
  split_ifs at ht <;> norm_num at ht

theorem velocity_holds : velocity (fun t => pair (3 * t) 0) 0 = pair 3 0 := by
  rw [velocity_pair (fun t => 3 * t) (fun _ => 0), pair_inj]
  constructor
  · simp
  · simp

theorem velocity_fails : velocity (fun t => pair (3 * t) 0) 0 ≠ pair 0 0 := by
  rw [velocity_holds, Ne, pair_inj]
  norm_num

theorem flow_holds : Flow 4 unitTarget (fun t => pair (min (1 / 2 + t) 1) (min (1 / 2 + t) 1)) :=
  flow_pair (by norm_num) (by norm_num)

theorem flow_fails : ¬ Flow 4 unitTarget (fun _ => pair (1 / 2) (1 / 2)) := fun H => by
  have := flow_product (by norm_num) H (by norm_num) (by norm_num) rfl zero_le_one
  rw [pair_zero, pair_one] at this
  norm_num at this

theorem earlyFlow_holds : EarlyFlow 4 unitTarget (fun t => pair (1 + t) (2 + t)) :=
  earlyFlow_pair (by norm_num) one_pos two_pos

theorem earlyFlow_fails : ¬ EarlyFlow 4 unitTarget (fun _ => pair 1 1) := fun H => by
  have := earlyFlow_unique (by norm_num) H one_pos one_pos rfl zero_le_one
  rw [pair_inj] at this
  norm_num at this

theorem unitStart_holds : UnitStart 4 (pair 1 (-1)) := fun l => by
  rw [schatten_layer (by norm_num)]
  fin_cases l <;> simp [pair]

theorem unitStart_fails : ¬ UnitStart 4 (pair 2 0) := fun H => by
  have := H 0
  rw [schatten_layer (by norm_num), pair_zero] at this
  norm_num at this

/-! ## Limits of the product -/

theorem topPair_holds : topPair (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
    !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [topPair, Matrix.vecMulVec_apply]

theorem topPair_fails : topPair (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 :=
  fun H => by
    have := congrFun (congrFun H 1) 1
    rw [topPair_holds] at this
    simp at this

theorem rankTwoLimit_holds : rankTwoLimit 2 4 4 3 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![4 / 5, 3 / 5] := by
  have e1 : (4 : ℝ) / (4 - ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  have e2 : ((2 : ℕ) : ℝ) / (4 - ((2 : ℕ) : ℝ)) = 1 := by norm_num
  have e3 : ((4 : ℝ) ^ 2 + 3 ^ 2) ^ (-(((2 : ℕ) : ℝ) / 4)) = 1 / 5 := by
    rw [show ((4 : ℝ) ^ 2 + 3 ^ 2) = 5 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * -(((2 : ℕ) : ℝ) / 4) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [rankTwoLimit, e1, e2, Real.rpow_natCast, Real.rpow_natCast, e3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem rankTwoLimit_fails : rankTwoLimit 2 4 4 3 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ topPair 1 1 := fun H => by
  have := congrFun (congrFun H 1) 1
  rw [rankTwoLimit_holds, topPair_holds] at this
  simp at this

theorem rotatedPairs_holds : !![9 / 25, 12 / 25; 12 / 25, 16 / 25] ∈
    rotatedPairs (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨![3 / 5, 4 / 5], ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem rotatedPairs_fails : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
    rotatedPairs (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨x, -, hx⟩
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hx
  have h0 : 1 = x 0 * x 0 := by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hx 0) 0
  have h1 : 1 = x 1 * x 1 := by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hx 1) 1
  have h2 : 0 = x 0 * x 1 := by
    have := congrFun (congrFun hx 0) 1
    rwa [Matrix.one_apply_ne (by decide), Matrix.vecMulVec_apply] at this
  have h3 : (x 0 * x 1) * (x 0 * x 1) = 1 := by
    rw [show (x 0 * x 1) * (x 0 * x 1) = (x 0 * x 0) * (x 1 * x 1) by ring, ← h0, ← h1, one_mul]
  rw [← h2, zero_mul] at h3
  exact zero_ne_one h3

theorem topSingularProducts_holds : !![1] ∈ topSingularProducts !![(3 : ℝ)] := by
  have e : sval !![(3 : ℝ)] 0 = 3 := by rw [sval_one]; simp
  refine ⟨fun _ => 1, fun _ => 1, by simp [dotProduct], by simp [dotProduct], ?_, ?_, ?_⟩
  · rw [e]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · rw [e]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.vecMulVec_apply]

theorem topSingularProducts_fails : ¬ !![2] ∈ topSingularProducts !![(3 : ℝ)] := by
  rintro ⟨a, b, ha, hb, -, -, H⟩
  have h1 : a 0 * a 0 = 1 := by simpa [dotProduct] using ha
  have h2 : b 0 * b 0 = 1 := by simpa [dotProduct] using hb
  have h3 : 2 = a 0 * b 0 := by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun H 0) 0
  have h4 : (a 0 * b 0) * (a 0 * b 0) = 1 := by
    rw [show (a 0 * b 0) * (a 0 * b 0) = (a 0 * a 0) * (b 0 * b 0) by ring, h1, h2, one_mul]
  rw [← h3] at h4
  norm_num at h4

theorem tendsToSet_holds : TendsToSet (fun t : ℝ => t⁻¹ • !![(1 : ℝ)]) {!![(0 : ℝ)]} := by
  intro η hη
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop η⁻¹] with t ht hη'
  refine ⟨_, rfl, ?_⟩
  rw [schatten_one two_ne_zero]
  have : (t⁻¹ • !![(1 : ℝ)] - !![(0 : ℝ)]) 0 0 = t⁻¹ := by simp
  rw [this, abs_of_pos (inv_pos.2 ht)]
  exact inv_lt_of_inv_lt₀ hη hη'

theorem tendsToSet_fails : ¬ TendsToSet (fun _ : ℝ => !![(1 : ℝ)]) {!![(0 : ℝ)]} := fun H => by
  obtain ⟨t, B, hB, hlt⟩ := (H 1 one_pos).exists
  rw [Set.mem_singleton_iff.1 hB, schatten_one two_ne_zero] at hlt
  norm_num at hlt

end Sanity

end SchattenSteepestFlowDeepLinearNetworksEscapes
