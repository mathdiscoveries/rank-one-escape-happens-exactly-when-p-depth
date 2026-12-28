/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapOde
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Minor

/-!
# The size of the remaining parts of the layers

For `L ≥ 2`, `1 < p < L`, and a `PairTarget` with `s₁ > s₂ > 0`, consider an early-flow solution with
nonvanishing gradients on `[0, ∞)` and `scaled W` trapped at the second level `s₂`. `dev l` is the layer `W_l`
without its propagated rank-one leading term `t b uᵀ`, and `dsize` is `(1 + ∑_l |dev l|²)^(1/2)`. An analogue
of (7.5) bounds the ratio of the two singular values of each gradient by a constant times `(dsize / t) ^ (L - 1)`.
For `p < L` this gives `dsize = O(t ^ η)` for every `η > 0`; it takes the place of the bound of Proposition 7.5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

/-- The product of the two largest singular values. -/
def top2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := sval A 0 * sval A 1

theorem top2_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ top2 A := mul_nonneg (sval_nonneg _ _) (sval_nonneg _ _)

theorem top2_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) : top2 (A * B) ≤ top2 A * top2 B := by
  have h1 := horn A B 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h1
  rw [top2, top2, top2]; linarith

theorem sval_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : sval Aᵀ i = sval A i := by
  conv_lhs => rw [← svd_eq A]
  conv_rhs => rw [← svd_eq A]
  have h1 : Antitone fun i : Fin (svdK A) => sval A i := fun i j hij => sval_antitone A hij
  rw [dec_transpose, sval_dec (svdV_orth A) (svdU_orth A) (fun i => sval_nonneg A i) h1, sval_dec (svdU_orth A) (svdV_orth A) (fun i => sval_nonneg A i) h1]

theorem top2_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : top2 Aᵀ = top2 A := by rw [top2, sval_transpose_eq, sval_transpose_eq, top2]

theorem sval_one_matrix_le (n i : ℕ) : sval (1 : Matrix (Fin n) (Fin n) ℝ) i ≤ 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1 := by simp
  exact (sval_orth_le h1 i).1

theorem top2_one_le (n : ℕ) : top2 (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  (mul_le_mul (sval_one_matrix_le n 0) (sval_one_matrix_le n 1) (sval_nonneg _ _) zero_le_one).trans_eq (one_mul 1)

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ} {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)}
  {p : ℝ≥0} {W : ℝ → Layers h}

/-- If `x ≥ 0` bounds `top2` of every layer, then `x ^ j` bounds `top2` of the prefix of length `j`. -/
theorem top2_pre_le {Z : Layers h} {x : ℝ} (hx : 0 ≤ x) (hZ : ∀ l, top2 (lay Z l) ≤ x) (j : Fin (L + 1)) : top2 (pre Z j) ≤ x ^ (j : ℕ) := by
  induction j using Fin.induction with
  | zero => rw [pre_zero, Fin.val_zero, pow_zero]; exact top2_one_le _
  | succ l ih =>
    rw [pre_succ, Fin.val_succ, pow_succ']
    exact (top2_mul _ _).trans (mul_le_mul (hZ l) ih (top2_nonneg _) hx)

theorem top2_suf_le {Z : Layers h} {x : ℝ} (hx : 0 ≤ x) (hZ : ∀ l, top2 (lay Z l) ≤ x) (j : Fin (L + 1)) : top2 (suf Z j) ≤ x ^ (L - (j : ℕ)) := by
  induction j using Fin.reverseInduction with
  | last => rw [suf_last, Fin.val_last, Nat.sub_self, pow_zero]; exact top2_one_le _
  | cast l ih =>
    have h1 : L - (l.castSucc : ℕ) = (L - (l.succ : ℕ)) + 1 := by have := l.2; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [suf_castSucc, h1, pow_succ]
    exact (top2_mul _ _).trans (mul_le_mul ih (hZ l) (top2_nonneg _) (by positivity))

theorem top2_grad_le (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {Z : Layers h} {x : ℝ} (hx : 0 ≤ x) (hZ : ∀ l, top2 (lay Z l) ≤ x) (l : Fin L) :
    top2 (grad M Z l) ≤ top2 M * x ^ (L - 1) := by
  have h2 : (L - (l.succ : ℕ)) + (l.castSucc : ℕ) = L - 1 := by have := l.2; simp only [Fin.val_castSucc, Fin.val_succ]; omega
  rw [grad, ← h2, pow_add]
  have h3 := top2_mul ((suf Z l.succ)ᵀ * M) (pre Z l.castSucc)ᵀ
  have h4 := top2_mul (suf Z l.succ)ᵀ M
  rw [top2_transpose] at h3 h4
  have h5 := mul_le_mul_of_nonneg_right (top2_suf_le hx hZ l.succ) (top2_nonneg M)
  calc _ ≤ _ := h3
    _ ≤ (x ^ (L - (l.succ : ℕ)) * top2 M) * x ^ (l.castSucc : ℕ) := mul_le_mul (h4.trans h5) (top2_pre_le hx hZ _) (top2_nonneg _) (mul_nonneg (by positivity) (top2_nonneg _))
    _ = _ := by ring

/-- One plus the sum of the squares of the remaining parts, under a root. -/
def dsize (u₂ : Col (h (Fin.last L))) (v₂ : Col (h 0)) (W : ℝ → Layers h) (t : ℝ) : ℝ := √(1 + ∑ l, frob (dev u₂ v₂ W l t) (dev u₂ v₂ W l t))

theorem dsize_sq (t : ℝ) : dsize u₂ v₂ W t ^ 2 = 1 + ∑ l, frob (dev u₂ v₂ W l t) (dev u₂ v₂ W l t) :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => frob_self_nonneg _))

theorem one_le_dsize (t : ℝ) : 1 ≤ dsize u₂ v₂ W t := by
  rw [dsize]; refine Real.one_le_sqrt.2 ?_
  have := Finset.sum_nonneg fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => frob_self_nonneg (dev u₂ v₂ W l t)
  linarith

theorem dev_le_dsize (l : Fin L) (t : ℝ) : nF (dev u₂ v₂ W l t) ≤ dsize u₂ v₂ W t := by
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (fun l _ => frob_self_nonneg (dev u₂ v₂ W l t)) (Finset.mem_univ l)
  linarith

section Bounds
variable (hL : 2 ≤ L) (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0)
  (hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ (scaled W))

theorem dev_scaled {t : ℝ} (ht : 0 < t) (l : Fin L) :
    lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ = t⁻¹ • dev u₂ v₂ W l t := by
  rw [dev, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; rfl

include hZ

theorem top2_lay : ∀ᶠ t in atTop, ∀ l, top2 (lay (scaled W t) l) ≤ 2 * (dsize u₂ v₂ W t / t) := by
  filter_upwards [eventually_gt_atTop 0, hZ 1 one_pos, eventually_all.2 fun l => uh_unit hZ (Fin.castSucc l), eventually_all.2 fun l => bh_unit hZ (Fin.succ l)]
    with t h0 h1 h2 h3 l
  have e0 := dev_scaled (u₂ := u₂) (v₂ := v₂) (W := W) h0 l
  have e1 : nF (lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ) ≤ dsize u₂ v₂ W t / t := by
    rw [e0, nF_smul, abs_of_pos (inv_pos.2 h0), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (dev_le_dsize l t) (le_of_lt h0)
  have e2 := weyl (lay (scaled W t) l) (bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ) 1
  have e3 := weyl (lay (scaled W t) l) (bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ) 0
  have e4 := sval_outer (h3 l) (h2 l) (zero_le_one (α := ℝ))
  simp only [one_smul] at e4
  rw [e4, ite_eq_right one_ne_zero, sub_zero, abs_of_nonneg (sval_nonneg _ _)] at e2
  rw [e4, ite_eq_left rfl] at e3
  have e5 : √(frob (lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ)
      (lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ)) ≤ 1 := h1.lay l
  have e6 : sval (lay (scaled W t) l) 0 ≤ 2 := by have := (abs_le.1 (e3.trans e5)).2; linarith
  exact mul_le_mul e6 (e2.trans e1) (sval_nonneg _ _) (by norm_num)

include hT

/-- Analogue of the first bound of (7.5) with `dsize / t` as the error scale. -/
theorem ratio_le_size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ l, ratio (grad M (scaled W t) l) ≤ C * (dsize u₂ v₂ W t / t) ^ (L - 1) := by
  have hs := hT.pos
  refine ⟨(top2 M + 1) * 2 ^ (L - 1) * (4 / s₂ ^ 2), by have := top2_nonneg M; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hZ (s₂ / 2) (by positivity), top2_lay hZ] with t h0 h1 h2 l
  have hx : 0 ≤ 2 * (dsize u₂ v₂ W t / t) := by
    have := one_le_dsize (u₂ := u₂) (v₂ := v₂) (W := W) t
    have : (0 : ℝ) < t := h0
    positivity
  have h3 := top2_grad_le M hx h2 l
  have h4 : s₂ / 2 ≤ sval (grad M (scaled W t) l) 0 := by have := (abs_le.1 (h1.top l)).1; linarith
  have h5 := sval_zero_pos (h1.ne l)
  have h6 : ratio (grad M (scaled W t) l) = top2 (grad M (scaled W t) l) * (1 / sval (grad M (scaled W t) l) 0 ^ 2) := by
    rw [ratio, top2]; field_simp
  have h7 : 1 / sval (grad M (scaled W t) l) 0 ^ 2 ≤ 4 / s₂ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [h6]
  calc _ ≤ (top2 M * (2 * (dsize u₂ v₂ W t / t)) ^ (L - 1)) * (4 / s₂ ^ 2) := mul_le_mul h3 h7 (by positivity) (mul_nonneg (top2_nonneg _) (by positivity))
    _ ≤ ((top2 M + 1) * (2 * (dsize u₂ v₂ W t / t)) ^ (L - 1)) * (4 / s₂ ^ 2) := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

theorem size_lo : (fun t => dsize u₂ v₂ W t / t) =o[atTop] One := by
  have h1 : ∀ l, Lo One fun t => t⁻¹ • dev u₂ v₂ W l t := fun l => (trap_lay hZ l).congr ((eventually_gt_atTop 0).mono fun t ht => dev_scaled ht l)
  have h2 : Tendsto (fun t : ℝ => (t⁻¹) ^ 2 + ∑ l, nF (t⁻¹ • dev u₂ v₂ W l t) ^ 2) atTop (𝓝 (0 ^ 2 + ∑ l : Fin L, 0 ^ 2)) :=
    (tendsto_inv_atTop_zero.pow 2).add (tendsto_finsetSum _ fun l _ => ((isLittleO_one_iff ℝ).1 (h1 l)).pow 2)
  rw [isLittleO_one_iff]
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, Real.sqrt_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have h4 : (t⁻¹) ^ 2 + ∑ l, nF (t⁻¹ • dev u₂ v₂ W l t) ^ 2 = (dsize u₂ v₂ W t / t) ^ 2 := by
    rw [div_pow, dsize_sq, add_div, Finset.sum_div]
    congr 1
    · rw [inv_pow, one_div]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [nF_smul, mul_pow, sq_abs, nF_sq, inv_pow]; ring
  simp only [Function.comp]
  rw [h4, Real.sqrt_sq (div_nonneg (zero_le_one.trans (one_le_dsize t)) ht'.le)]

include hL hp hW hG

/-- The derivative of the size. -/
theorem dsize_deriv : ∃ (d : ℝ → ℝ) (C : ℝ), 0 < C ∧ ∀ᶠ t in atTop, HasDerivAt (dsize u₂ v₂ W) (d t) t ∧
    d t ≤ C * (∑ l, ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) + ang u₁ u₂ v₁ v₂ (scaled W) t) := by
  choose D' h1 h2 using dev_deriv hL hp hT hW hG hZ
  choose C hC hb using fun l => (h2 l).exists_pos
  have hCs : 0 ≤ ∑ l, C l := Finset.sum_nonneg fun l _ => (hC l).le
  refine ⟨fun t => (∑ l, 2 * frob (dev u₂ v₂ W l t) (D' l t)) / (2 * dsize u₂ v₂ W t), (∑ l, C l) * (1 + L) + 1, by positivity, ?_⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 fun l => (hb l).bound] with t h3 h4
  have hs1 := one_le_dsize (u₂ := u₂) (v₂ := v₂) (W := W) t
  have h5 : 1 + ∑ l, frob (dev u₂ v₂ W l t) (dev u₂ v₂ W l t) ≠ 0 := by rw [← dsize_sq]; positivity
  constructor
  · have h6 := ((HasDerivAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => (h3 l).frob (h3 l)).const_add 1).sqrt h5
    refine h6.congr_deriv ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [frob_comm (D' l t)]; ring
  · rw [div_le_iff₀ (by positivity)]
    set a := ang u₁ u₂ v₁ v₂ (scaled W) t with ha
    have ha0 : 0 ≤ a := ang_nonneg t
    have hr0 : ∀ l, 0 ≤ ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) := fun l => Real.rpow_nonneg (ratio_nonneg _) _
    set S := ∑ l, ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) + a with hS
    have hsum0 : 0 ≤ ∑ l, ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) := Finset.sum_nonneg fun l _ => hr0 l
    have h7 : ∀ l, 2 * frob (dev u₂ v₂ W l t) (D' l t) ≤ C l * (2 * dsize u₂ v₂ W t * S) := fun l => by
      have e1 := frob_le_nF (dev u₂ v₂ W l t) (D' l t)
      have e2 := h4 l
      rw [abs_nF, Real.norm_of_nonneg (add_nonneg (hr0 l) ha0)] at e2
      have e3 : ratio (grad M (scaled W t) l) ^ (1 / ((p : ℝ) - 1)) + a ≤ S :=
        add_le_add (Finset.single_le_sum (fun l _ => hr0 l) (Finset.mem_univ l)) le_rfl
      have e4 := e2.trans (mul_le_mul_of_nonneg_left e3 (hC l).le)
      have e5 := mul_le_mul (dev_le_dsize (u₂ := u₂) (v₂ := v₂) (W := W) l t) e4 (nF_nonneg _) (by linarith)
      linarith
    calc _ ≤ ∑ l, C l * (2 * dsize u₂ v₂ W t * S) := Finset.sum_le_sum fun l _ => h7 l
      _ = (∑ l, C l) * S * (2 * dsize u₂ v₂ W t) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have hSp : 0 ≤ S := add_nonneg hsum0 ha0
        refine mul_le_mul_of_nonneg_right ?_ hSp
        have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
        nlinarith [mul_nonneg hCs hL0]

theorem ang_t_lo : (fun t => t * ang u₁ u₂ v₁ v₂ (scaled W) t) =o[atTop] One := by
  have h1 := ((isBigO_refl (fun t : ℝ => t) atTop).mul (ang_decay hL hp hT hW hG hZ (η := 1 / 2) (by norm_num)))
  refine h1.trans_isLittleO ((isLittleO_one_iff ℝ).2 ?_)
  refine (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  conv_rhs => rw [← Real.rpow_one t, ← Real.rpow_mul (le_of_lt ht), ← Real.rpow_add ht]
  norm_num

/-- The size of the remaining parts for `p < L`. -/
theorem dsize_shallow (hpL : (p : ℝ) < L) {η : ℝ} (hη : 0 < η) : dsize u₂ v₂ W =O[atTop] fun t => t ^ η := by
  obtain ⟨d, C, hC, hd⟩ := dsize_deriv hL hp hT hW hG hZ
  obtain ⟨K, hK, hr⟩ := ratio_le_size hT hZ
  have hp' : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  set α := 1 / ((p : ℝ) - 1) with hα
  have hα0 : 0 < α := by positivity
  set Λ := ((L - 1 : ℕ) : ℝ) * α with hΛ
  have hΛ1 : 1 < Λ := by
    rw [hΛ, hα, mul_one_div, one_lt_div hp', Nat.cast_sub (by omega)]; push_cast; linarith
  set x := fun t => dsize u₂ v₂ W t / t with hx
  have hx0 : Tendsto x atTop (𝓝 0) := (isLittleO_one_iff ℝ).1 (size_lo hT hZ)
  have hx1 : Tendsto (fun t => x t ^ (Λ - 1)) atTop (𝓝 0) := by
    have := hx0.rpow_const (Or.inr (show 0 ≤ Λ - 1 by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  have ha := (isLittleO_one_iff ℝ).1 (ang_t_lo hL hp hT hW hG hZ)
  have hlim : Tendsto (fun t => C * (L * K ^ α * x t ^ (Λ - 1) + t * ang u₁ u₂ v₁ v₂ (scaled W) t)) atTop (𝓝 0) := by
    simpa using ((hx1.const_mul (L * K ^ α)).add ha).const_mul C
  have hev : ∀ᶠ t in atTop, 0 < t ∧ HasDerivAt (dsize u₂ v₂ W) (d t) t ∧ d t ≤ η * (dsize u₂ v₂ W t / t) := by
    filter_upwards [hd, hr, eventually_gt_atTop 0, (tendsto_order.1 hlim).2 η hη] with t ⟨h1, h2⟩ h3 h4 h5
    have h4' : (0 : ℝ) < t := h4
    have hs1 := one_le_dsize (u₂ := u₂) (v₂ := v₂) (W := W) t
    have hx2 : 0 < x t := div_pos (by linarith) h4'
    have hang := ang_nonneg (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (Z := scaled W) t
    refine ⟨h4, h1, h2.trans ?_⟩
    have h6 : ∑ l, ratio (grad M (scaled W t) l) ^ α ≤ L * K ^ α * x t ^ (Λ - 1) * x t := by
      have h7 : ∀ l ∈ (Finset.univ : Finset (Fin L)), ratio (grad M (scaled W t) l) ^ α ≤ K ^ α * x t ^ (Λ - 1) * x t := fun l _ => by
        refine (Real.rpow_le_rpow (ratio_nonneg _) (h3 l) hα0.le).trans (le_of_eq ?_)
        rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx2.le, mul_assoc]
        congr 1
        rw [← Real.rpow_add_one hx2.ne']; congr 1; ring
      refine (Finset.sum_le_sum h7).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h8 : ang u₁ u₂ v₁ v₂ (scaled W) t ≤ (t * ang u₁ u₂ v₁ v₂ (scaled W) t) * x t := by
      have : (t * ang u₁ u₂ v₁ v₂ (scaled W) t) * x t = ang u₁ u₂ v₁ v₂ (scaled W) t * dsize u₂ v₂ W t := by
        simp only [hx]; field_simp
      rw [this]; exact le_mul_of_one_le_right hang hs1
    calc _ ≤ C * (L * K ^ α * x t ^ (Λ - 1) * x t + (t * ang u₁ u₂ v₁ v₂ (scaled W) t) * x t) := mul_le_mul_of_nonneg_left (add_le_add h6 h8) hC.le
      _ = C * (L * K ^ α * x t ^ (Λ - 1) + t * ang u₁ u₂ v₁ v₂ (scaled W) t) * x t := by ring
      _ ≤ η * x t := mul_le_mul_of_nonneg_right h5.le hx2.le
  obtain ⟨T, hT'⟩ := eventually_atTop.1 hev
  have hanti : AntitoneOn (fun t => t ^ (-η) * dsize u₂ v₂ W t) (Ici T) := by
    have hd' : ∀ t, T ≤ t → HasDerivAt (fun t => t ^ (-η) * dsize u₂ v₂ W t) (-η * t ^ (-η - 1) * dsize u₂ v₂ W t + t ^ (-η) * d t) t := fun t ht =>
      (Real.hasDerivAt_rpow_const (Or.inl (hT' t ht).1.ne')).mul (hT' t ht).2.1
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) (fun t ht => (hd' t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht; exact (hd' t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      obtain ⟨h0, -, h3⟩ := hT' t (le_of_lt ht)
      rw [(hd' t (le_of_lt ht)).deriv, Real.rpow_sub_one h0.ne']
      have h5 : -η * (t ^ (-η) / t) * dsize u₂ v₂ W t + t ^ (-η) * d t = t ^ (-η) * (d t - η * (dsize u₂ v₂ W t / t)) := by field_simp; ring
      rw [h5]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine IsBigO.of_bound (T ^ (-η) * dsize u₂ v₂ W T) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have h0 := (hT' t ht).1
  have h1 := hanti self_mem_Ici ht ht
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_dsize t)), Real.norm_of_nonneg (by positivity)]
  calc dsize u₂ v₂ W t = (t ^ (-η) * dsize u₂ v₂ W t) * t ^ η := by
        rw [mul_right_comm, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

end Bounds

end SchattenSteepestFlowDeepLinearNetworksEscapes
