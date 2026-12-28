/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.AlignMax
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SpeedLimit

/-!
# The two flows: the loss, and starts with more than one solution

The derivative of the loss in the direction of one layer, and solutions of both flows starting from zero
weights: for `L ≥ 2` and finite `p > 1`, both flows admit the constant zero solution; when additionally
`M ≠ 0` and all hidden widths are at least `2`, we also construct a solution leaving zero along a top
singular pair of `M`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The loss is half a squared Frobenius norm, so along one layer it is a quadratic polynomial. -/
theorem hasDerivAt_loss (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    HasDerivAt (fun τ : ℝ => loss M (Function.update W l (W l + τ • X))) (-layerPairing (M - net W) W l X) 0 := by
  set N := net (Function.update W l X) with hN
  have h1 : ∀ τ : ℝ, M - net (Function.update W l (W l + τ • X)) = (M - net W) - τ • N := by
    intro τ
    have h2 : net W = suf W l.succ * Matrix.of (W l) * pre W l.castSucc := by
      have := net_update W l (W l)
      rwa [Function.update_eq_self] at this
    have h3 : Matrix.of (W l + τ • X) = Matrix.of (W l) + τ • Matrix.of X := rfl
    rw [net_update, h3, Matrix.mul_add, Matrix.add_mul, ← h2, Matrix.mul_smul, Matrix.smul_mul, ← net_update, ← hN]
    abel
  have h4 : ∀ τ : ℝ, loss M (Function.update W l (W l + τ • X)) =
      (frob (M - net W) (M - net W) - 2 * τ * frob (M - net W) N + τ ^ 2 * frob N N) / 2 := by
    intro τ
    rw [loss, h1, ← frob_self_eq_sq, frob_sub_self, frob_smul_left, frob_smul_right, frob_smul_right]
    ring
  have h5 : HasDerivAt (fun τ : ℝ => (frob (M - net W) (M - net W) - 2 * τ * frob (M - net W) N + τ ^ 2 * frob N N) / 2)
      (-layerPairing (M - net W) W l X) 0 := by
    have a1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (frob (M - net W) N)
    have a2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (frob N N)
    have a3 := ((a1.const_sub (frob (M - net W) (M - net W))).add a2).div_const 2
    refine a3.congr_deriv ?_
    simp only [layerPairing, id_eq, ← hN]
    norm_num
    ring
  exact h5.congr_of_eventuallyEq (Eventually.of_forall h4)

theorem grad_zero (hL : 2 ≤ L) (Q : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) : grad Q (0 : Layers h) l = 0 := by
  have h1 := grad_smul Q 0 (0 : Layers h) l
  rwa [smul_zero, zero_pow (by omega), zero_smul] at h1

theorem steepest_of_grad_zero {p : ℝ≥0} (hp : 1 < p) {N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h} {l : Fin L}
    (h0 : grad N W l = 0) : IsSteepest p N W l 0 := by
  refine (isSteepest_iff_dnorm (coe_gt hp) N W l 0).2 ⟨?_, ?_⟩
  · have : schatten p (0 : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ) = 0 := schatten_zero (zero_lt_one.trans (coe_gt hp)).ne'
    exact this.le.trans zero_le_one
  · rw [h0, dnorm_zero (coe_gt hp), frob_zero_left]

theorem velocity_const (W₀ : Layers h) (t : ℝ) : velocity (fun _ => W₀) t = 0 := by
  funext l i j; exact deriv_const _ _

/-- The solution that stays at zero. -/
theorem gflow_zero (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) :
    GFlow p M c fun _ => (0 : Layers h) := by
  refine ⟨isPath_of_lipschitz (K := 0) (LipschitzWith.const _), Eventually.of_forall fun t l => ?_⟩
  rw [velocity_const]
  exact steepest_of_grad_zero hp (grad_zero hL _ l)

/-- The solution that grows along one singular pair, up to the time at which the residual loses this pair. -/
theorem gflow_grow (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s c : ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin 1) ℝ} (hQ : IsSingularFrame M (fun _ => s) Q) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hflip : LipschitzWith 1 f)
    (hf : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), (HasDerivAt f 1 t ∧ 0 < f t ∧ 0 < s - c * f t ^ L) ∨ (HasDerivAt f 0 t ∧ s - c * f t ^ L = 0)) :
    GFlow p M c (fun t => diagLayers Q fun _ _ => f t) ∧ diagLayers Q (fun _ _ => f 0) = 0 := by
  have hL0 : 0 < L := by omega
  have hent : ∀ t l i j, diagLayers Q (fun _ _ => f t) l i j = f t * (Q l.succ i 0 * Q l.castSucc j 0) := by
    intro t l i j
    simp only [diagLayers, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Fin.isValue, Matrix.diagonal_apply_eq]
    ring
  have hz : diagLayers Q (fun _ _ => f 0) = 0 := by
    funext l i j; rw [hent, hf0, zero_mul]; rfl
  have hent' : ∀ t, diagLayers Q (fun _ _ => f t) = f t • diagLayers Q fun _ _ => (1 : ℝ) := by
    intro t; funext l i j
    have h1 : (diagLayers Q fun _ _ => (1 : ℝ)) l i j = Q l.succ i 0 * Q l.castSucc j 0 := by
      simp only [diagLayers, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Fin.isValue, Matrix.diagonal_apply_eq]
      ring
    rw [hent, ← h1]; rfl
  refine ⟨⟨?_, ?_⟩, hz⟩
  · refine isPath_of_lipschitz (K := 1 * ‖diagLayers Q fun _ _ => (1 : ℝ)‖₊) ?_
    simp only [hent']
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have := hflip.dist_le_mul x y
    rw [Real.dist_eq] at this
    simp only [NNReal.coe_one, one_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] at this ⊢
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · filter_upwards [hf] with t ht l
    have hvel : ∀ d, HasDerivAt f d t → velocity (fun t => diagLayers Q fun _ _ => f t) t l = fun i j => d * (Q l.succ i 0 * Q l.castSucc j 0) := by
      intro d hd; funext i j
      simp only [velocity, hent]
      exact (hd.mul_const _).deriv
    have hres : res M c (diagLayers Q fun _ _ => f t) = M - c • dec (Q (Fin.last L)) (fun _ => f t ^ L) (Q 0) := by
      rw [res, net_diag hL0 hQ.1]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨h1, h2⟩ := frame_sub hQ.1 hQ.2.1 hQ.2.2 c fun _ => f t ^ L
    have hg := grad_diag hL hQ.1 h1 h2 (fun _ _ => f t) l
    rw [← hres] at hg
    rcases ht with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · rw [hvel 1 h3]
      set x : ℝ := (s - c * f t ^ L) * ∏ j ∈ Finset.univ.erase l, f t
      have hx : 0 < x := mul_pos h5 (Finset.prod_pos fun _ _ => h4)
      have hX : (Matrix.of fun i j => 1 * (Q l.succ i 0 * Q l.castSucc j 0) : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ) =
          dec (Q l.succ) (fun _ => 1) (Q l.castSucc) := by
        ext i j
        simp only [dec, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Fin.isValue, Matrix.of_apply, Matrix.diagonal_apply_eq]
        ring
      refine (isSteepest_iff_dnorm (coe_gt hp) _ _ l _).2 ?_
      rw [hX, hg]
      have hp' : (1 : ℝ) < p := by exact_mod_cast hp
      constructor
      · rw [schatten_dec (zero_lt_one.trans (coe_gt hp)).ne' ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _) fun _ => zero_le_one]
        simp
      · rw [dnorm_dec (coe_gt hp) ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _) (fun _ => hx.le), frob_dec_same (hQ.1 _) (hQ.1 _)]
        simp only [toReal_nn, Fin.sum_univ_one, mul_one]
        rw [← Real.rpow_mul hx.le, div_mul_div_cancel₀ (by linarith), div_self (by linarith), Real.rpow_one]
    · have h6 : velocity (fun t => diagLayers Q fun _ _ => f t) t l = 0 := by
        rw [hvel 0 h3]; funext i j; exact zero_mul _
      rw [h6]
      refine steepest_of_grad_zero hp ?_
      rw [hg]
      simp only [h4, zero_mul]
      rw [dec, show (Matrix.diagonal fun _ : Fin 1 => (0 : ℝ)) = 0 from Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem exists_pair_frame (hL : 0 < L) (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) : ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin 1) ℝ, IsSingularFrame M (fun _ => sval M 0) Q := by
  have hk := svdK_pos_of_ne hM
  have hj : ∀ j, 1 ≤ h j := by
    intro j
    by_contra hj
    have hj0 : h j = 0 := by omega
    apply hM
    by_cases h1 : j = 0
    · subst h1; ext a b; exact absurd b.2 (by omega)
    · by_cases h2 : j = Fin.last L
      · subst h2; ext a b; exact absurd a.2 (by omega)
      · have := hw j h1 h2; omega
  obtain ⟨Q, hQ, -⟩ := exists_singular_frame (h := h) hL (isCompactSVD_svd M) (Fin.castLEEmb (show 1 ≤ svdK M from hk)) hj
  refine ⟨Q, ?_⟩
  have h1 : (fun i : Fin 1 => sval M ((Fin.castLEEmb (show 1 ≤ svdK M from hk) i : Fin (svdK M)) : ℕ)) = fun _ => sval M 0 := by
    funext i; fin_cases i; rfl
  rwa [h1] at hQ

/-- A second solution from zero, of either flow. -/
theorem exists_second_solution (hL : 2 ≤ L) (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) {p : ℝ≥0} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    ∃ W : ℝ → Layers h, GFlow p M c W ∧ W 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ W t ≠ 0 := by
  have hL0 : 0 < L := by omega
  obtain ⟨Q, hQ⟩ := exists_pair_frame hL0 hw hM
  have hs : 0 < sval M 0 := (isCompactSVD_svd M).2.2.2.1 ⟨0, svdK_pos_of_ne hM⟩
  set s := sval M 0
  have hne : ∀ x : ℝ, x ≠ 0 → diagLayers Q (fun _ _ => x) ≠ 0 := by
    intro x hx h0
    have h1 := net_diag hL0 hQ.1 fun _ _ => x
    have h2 := frob_net_diag hL0 hQ.1 hQ.2.2 fun _ _ => x
    have h3 : net (diagLayers Q fun _ _ => x) = 0 := by
      have := net_smul 0 (0 : Layers h)
      rw [smul_zero, zero_pow hL0.ne', zero_smul] at this
      rw [h0]; exact this
    rw [h3, frob_zero_right] at h2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one] at h2
    exact mul_ne_zero hs.ne' (pow_ne_zero _ hx) h2.symm
  rcases hc with rfl | rfl
  · obtain ⟨h1, h2⟩ := gflow_grow hL hp (c := 0) hQ (f := fun t => t) rfl LipschitzWith.id (by
      filter_upwards [ae_pos] with t ht
      exact Or.inl ⟨hasDerivAt_id t, ht, by simpa using hs⟩)
    exact ⟨_, h1, h2, 1, zero_le_one, hne 1 one_ne_zero⟩
  · set T : ℝ := s ^ (1 / (L : ℝ)) with hT
    have hT0 : 0 < T := Real.rpow_pos_of_pos hs _
    have hTL : T ^ L = s := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
    obtain ⟨h1, h2⟩ := gflow_grow hL hp (c := 1) hQ (f := fun t => min t T) (min_eq_left hT0.le) (LipschitzWith.id.min_const T) (by
      have h3 : ∀ᵐ t : ℝ ∂(volume.restrict (Ici (0 : ℝ))), t ≠ T := ae_restrict_of_ae (Measure.ae_ne volume T)
      filter_upwards [ae_pos, h3] with t ht htT
      rcases lt_or_gt_of_ne htT with h4 | h4
      · left
        refine ⟨(hasDerivAt_id t).congr_of_eventuallyEq ?_, lt_min ht hT0, ?_⟩
        · filter_upwards [Iio_mem_nhds h4] with u hu using min_eq_left hu.le
        · rw [min_eq_left h4.le, one_mul, sub_pos, ← hTL]
          exact pow_lt_pow_left₀ h4 ht.le hL0.ne'
      · right
        refine ⟨(hasDerivAt_const t T).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [Ioi_mem_nhds h4] with u hu using min_eq_right hu.le
        · rw [min_eq_right h4.le, one_mul, hTL, sub_self])
    refine ⟨_, h1, h2, T, hT0.le, hne _ ?_⟩
    rw [min_self]; exact hT0.ne'

end SchattenSteepestFlowDeepLinearNetworksEscapes
