/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Escape
public import SchattenSteepestFlowDeepLinearNetworksEscapes.LevelRepel

/-!
# From critical levels to the limit of the product

For `L ≥ 1` and `1 < p ≤ L` only finitely many alignments occur among the critical weights. Assume eventual
positive pairing along every early flow from almost every start, and that for each critical level below the
largest singular value of `M` the starts whose rescaled early flow `W(t) / t` approaches that level form a null
set; then `W(t) / t` approaches the top level from almost every start. For `p < L`, or for `p = L` with a
simple top singular value, `P(W(t)) / t ^ L` then approaches `topSingularProducts M`. This is the common frame
of Section 6 and Section 8 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The finiteness of the set of levels, from the proof of Theorem 4. -/
theorem levels_finite (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    {c : ℝ | (levelSet p M c).Nonempty}.Finite := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  refine ((Set.finite_range fun q : (k : Fin (svdK M + 1)) × (Fin k ↪ Fin (svdK M)) =>
    (∑ i, sval M (q.2 i) ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p)).union
    (Set.finite_range fun i : Fin (svdK M) => sval M i)).subset ?_
  rintro c ⟨y, hy⟩
  obtain ⟨k, σ, Q, e, hk, hσ, hs, rfl, hQ, he⟩ := level_form hL hp hy
  have hc := level_pos hL hp hy
  rcases hpL.lt_or_eq with h1 | h1
  · left
    have h2 : ((p : ℝ) - L) ≠ 0 := (sub_neg.2 (by exact_mod_cast h1)).ne
    have hke : k ≤ svdK M := by simpa using Fintype.card_le_of_embedding e
    refine ⟨⟨⟨k, by omega⟩, e⟩, ?_⟩
    simp only
    have h3 : ∀ i, sval M (e i) ^ ((p : ℝ) / (p - L)) = c ^ ((p : ℝ) / (p - L)) * σ i ^ (p : ℝ) := fun i => by
      rw [he i, Real.mul_rpow hc.le (Real.rpow_pos_of_pos (hσ i) _).le, ← Real.rpow_mul (hσ i).le, mul_div_cancel₀ _ h2]
    simp only [h3]
    rw [← Finset.mul_sum, hs, mul_one, ← Real.rpow_mul hc.le, div_mul_div_cancel₀ h2, div_self hp0.ne', Real.rpow_one]
  · right
    refine ⟨e ⟨0, hk⟩, ?_⟩
    simp only
    rw [he, show ((p : ℝ) - L) = 0 by rw [h1]; simp, Real.rpow_zero, mul_one]

/-- The end of the proofs of Theorems 1 and 4: the limit set, once the levels below the top are excluded. -/
theorem approaches_top (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hpos : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < frob M (net (W t)))
    (hnot : ∀ c < sval M 0, (levelSet (h := h) p M c).Nonempty → ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      ¬ Approaches (fun t => t⁻¹ • W t) (levelSet p M c)) :
    ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w → Approaches (fun t => t⁻¹ • W t) (levelSet p M (sval M 0)) := by
  have hfin := levels_finite (h := h) hL hp hpL M
  have h1 : ∀ᵐ w : Layers h, ∀ c ∈ {c : ℝ | (levelSet (h := h) p M c).Nonempty}, c < sval M 0 → ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      ¬ Approaches (fun t => t⁻¹ • W t) (levelSet p M c) := by
    rw [ae_ball_iff hfin.countable]
    intro c hc
    by_cases h2 : c < sval M 0
    · filter_upwards [hnot c h2 hc] with w hw _ using hw
    · exact Eventually.of_forall fun w h3 => absurd h3 h2
  filter_upwards [hpos, h1] with w hw1 hw2 W hW hW0
  obtain ⟨T, hT, hf⟩ := hw1 W hW hW0
  obtain ⟨j, hj, -⟩ := hW.exists_align_limit hL (coe_gt hp) hT (hf T le_rfl)
  obtain ⟨φ, y, -, hy, hyj, -⟩ := hW.direction_limit hL (coe_gt hp) hT (hf T le_rfl) hj (τ := fun n : ℕ => (n : ℝ))
    tendsto_natCast_atTop_atTop
  have h3 : Approaches (fun t => t⁻¹ • W t) (levelSet p M j) := hW.approaches hL (coe_gt hp) hT (hf T le_rfl) hj
  have h4 : j ≤ sval M 0 := by
    have := align_le_jmax hL hp M y
    rwa [hyj, jmax, ite_eq_right (not_lt.2 hpL)] at this
  have h5 : sval M 0 ≤ j := not_lt.1 fun h5 => hw2 j ⟨y, hy, hyj⟩ h5 W hW hW0 h3
  rwa [le_antisymm h4 h5] at h3

theorem level_top_cases (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hsimple : p = L → sval M 1 < sval M 0) {y : Layers h} (hy : y ∈ levelSet p M (sval M 0)) : net y ∈ topSingularProducts M := by
  obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := level_cases hL hp hy (fun _ => le_rfl) (fun h => ⟨rfl, hsimple h⟩) hpL
  exact ⟨a, b, ha, hb, h1, h2, h3⟩

theorem vec_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem orth_mul_dec {m n k : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin m) (Fin k) ℝ} {s : Fin k → ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    (hA : Aᵀ * A = 1) (hM : M = A * Matrix.diagonal s * Bᵀ) : Aᵀ * M = Matrix.diagonal s * Bᵀ := by
  rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul]

/-- If the largest singular value is simple, it has only one top pair up to a common sign. -/
theorem top_pair_unique {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) (hs : sval M 1 < sval M 0) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (hb : b ⬝ᵥ b = 1) (h1 : M *ᵥ b = sval M 0 • a) (h2 : Mᵀ *ᵥ a = sval M 0 • b) :
    Matrix.vecMulVec a b = Matrix.vecMulVec (fun i => svdU M i ⟨0, svdK_pos_of_ne hM⟩) (fun i => svdV M i ⟨0, svdK_pos_of_ne hM⟩) := by
  set i₀ : Fin (svdK M) := ⟨0, svdK_pos_of_ne hM⟩
  have hs0 : 0 < sval M 0 := svdK_pos M i₀.2
  have hMe : M = svdU M * Matrix.diagonal (fun i : Fin (svdK M) => sval M i) * (svdV M)ᵀ := (svd_eq M).symm
  have hMt : Mᵀ = svdV M * Matrix.diagonal (fun i : Fin (svdK M) => sval M i) * (svdU M)ᵀ := by
    conv_lhs => rw [hMe]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  set x := (svdV M)ᵀ *ᵥ b with hx
  set y := (svdU M)ᵀ *ᵥ a with hy
  have e1 : ∀ i : Fin (svdK M), sval M i * x i = sval M 0 * y i := fun i => by
    have := congrFun (congrArg (fun z => (svdU M)ᵀ *ᵥ z) h1) i
    rw [Matrix.mulVec_mulVec, orth_mul_dec (svdU_orth M) hMe, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_smul] at this
    exact this
  have e2 : ∀ i : Fin (svdK M), sval M i * y i = sval M 0 * x i := fun i => by
    have := congrFun (congrArg (fun z => (svdV M)ᵀ *ᵥ z) h2) i
    rw [Matrix.mulVec_mulVec, orth_mul_dec (svdV_orth M) hMt, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_smul] at this
    exact this
  have hx0 : ∀ i, i ≠ i₀ → x i = 0 := fun i hi => by
    have h3 : sval M i < sval M 0 := (sval_antitone M (show 1 ≤ (i : ℕ) by
      by_contra h4; exact hi (Fin.ext (by simp only [i₀]; omega)))).trans_lt hs
    have h4 : (sval M 0 ^ 2 - sval M i ^ 2) * x i = 0 := by linear_combination (-sval M i) * e1 i - sval M 0 * e2 i
    rcases mul_eq_zero.1 h4 with h5 | h5
    · nlinarith [svdK_pos M i.2]
    · exact h5
  have hb1 : b = svdV M *ᵥ x := by
    have h5 : sval M 0 • b = sval M 0 • (svdV M *ᵥ x) := by
      rw [← h2, hMt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy, ← Matrix.mulVec_smul]
      congr 1
      funext i
      rw [Matrix.mulVec_diagonal, e2 i]; rfl
    exact smul_right_injective _ hs0.ne' h5
  have hb2 : ∀ i, b i = x i₀ * svdV M i i₀ := fun i => by
    conv_lhs => rw [hb1]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀ (fun j _ hj => by rw [hx0 j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), mul_comm]
  have ha2 : ∀ i, a i = x i₀ * svdU M i i₀ := fun i => by
    have h5 : sval M 0 * a i = sval M 0 * (x i₀ * svdU M i i₀) := by
      have h6 := congrFun h1 i
      rw [Pi.smul_apply, smul_eq_mul] at h6
      have h7 : M *ᵥ b = svdU M *ᵥ fun i : Fin (svdK M) => sval M i * x i := by
        conv_lhs => rw [hMe]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hx]
        congr 1
        funext i; rw [Matrix.mulVec_diagonal]
      rw [← h6, h7, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀ (fun j _ hj => by rw [hx0 j hj, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [i₀]; ring
    exact mul_left_cancel₀ hs0.ne' h5
  have hx1 : x i₀ * x i₀ = 1 := by
    have h5 : (svdV M *ᵥ x) ⬝ᵥ (svdV M *ᵥ x) = x ⬝ᵥ x := by
      rw [vec_col, Matrix.mulVec_mulVec, svdV_orth, Matrix.one_mulVec]
    rw [← hb1, hb, dotProduct, Finset.sum_eq_single i₀ (fun j _ hj => by rw [hx0 j hj, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h5
    exact h5.symm
  ext i j
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, ha2, hb2]
  linear_combination svdU M i i₀ * svdV M j i₀ * hx1

theorem transpose_pair {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (h1 : M *ᵥ v = sval M 0 • u) : Mᵀ *ᵥ u = sval M 0 • v := by
  set s := sval M 0
  have h2 : (Mᵀ *ᵥ u) ⬝ᵥ v = s := by
    rw [vec_col, Matrix.transpose_transpose, h1, dotProduct_smul, hu, smul_eq_mul, mul_one]
  have h3 : (Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ u) ≤ s ^ 2 := by
    have h4 := sq_norm_mulVec_le Mᵀ u
    have h5 : ∑ b, u b ^ 2 = 1 := by rw [← hu]; exact Finset.sum_congr rfl fun i _ => sq _
    have h6 : ∑ a, (Mᵀ *ᵥ u) a ^ 2 = (Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ u) := Finset.sum_congr rfl fun i _ => sq _
    rw [h5, h6, mul_one] at h4
    exact h4.trans (pow_le_pow_left₀ (sval_nonneg _ _) (sval_transpose_zero_le M) 2)
  have h4 : (Mᵀ *ᵥ u - s • v) ⬝ᵥ (Mᵀ *ᵥ u - s • v) ≤ 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hv, h2,
      dotProduct_comm v, h2]
    simp only [smul_eq_mul]
    nlinarith
  have h5 : ∀ i, (Mᵀ *ᵥ u - s • v) i = 0 := by
    have h6 : ∑ i, (Mᵀ *ᵥ u - s • v) i * (Mᵀ *ᵥ u - s • v) i = 0 :=
      le_antisymm h4 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    intro i
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h6 i (Finset.mem_univ i))
  funext i
  have := h5 i
  rw [Pi.sub_apply] at this
  linarith

/-- With a simple largest singular value, all products of top singular pairs agree. -/
theorem topProducts_simple {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) (hs : sval M 1 < sval M 0) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (h1 : M *ᵥ v = sval M 0 • u) {B : Matrix (Fin m) (Fin n) ℝ} (hB : B ∈ topSingularProducts M) :
    B = Matrix.vecMulVec u v := by
  obtain ⟨a, b, -, hb, h3, h4, rfl⟩ := hB
  rw [top_pair_unique hM hs hb h3 h4, top_pair_unique hM hs hv h1 (transpose_pair hu hv h1)]

/-- For this equal-value target, every top singular product belongs to `rotatedPairs U V`. -/
theorem topProducts_rotated {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {s : ℝ} (hs : 0 < s) {U : Matrix (Fin m) (Fin 2) ℝ} {V : Matrix (Fin n) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hM : M = U * Matrix.diagonal ![s, s] * Vᵀ) (hs0 : sval M 0 = s) {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B ∈ topSingularProducts M) : B ∈ rotatedPairs U V := by
  obtain ⟨a, b, ha, hb, h1, h2, rfl⟩ := hB
  rw [hs0] at h1 h2
  have hd : Matrix.diagonal (![s, s] : Fin 2 → ℝ) = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hM
  have e1 : a = U *ᵥ (Vᵀ *ᵥ b) := by
    have : s • a = s • (U *ᵥ (Vᵀ *ᵥ b)) := by rw [← h1, hM, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    exact smul_right_injective _ hs.ne' this
  have e2 : b = V *ᵥ (Uᵀ *ᵥ a) := by
    have : s • b = s • (V *ᵥ (Uᵀ *ᵥ a)) := by
      rw [← h2, hM, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    exact smul_right_injective _ hs.ne' this
  set x := Vᵀ *ᵥ b with hx
  have e3 : Uᵀ *ᵥ a = x := by rw [e1, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [e3] at e2
  refine ⟨x, ?_, ?_⟩
  · have h5 : a ⬝ᵥ a = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := congrArg₂ (· ⬝ᵥ ·) e1 e1
    rw [vec_col, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, ha] at h5
    exact h5.symm
  · have h5 : Matrix.vecMulVec a b = Matrix.vecMulVec (U *ᵥ x) (V *ᵥ x) := congrArg₂ Matrix.vecMulVec e1 e2
    rw [h5, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

end SchattenSteepestFlowDeepLinearNetworksEscapes
