/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SdirLocal
public import SchattenSteepestFlowDeepLinearNetworksEscapes.CriticalSet

/-!
# Strong form of Hölder's inequality near an extremal pair

For finite `p > 1`, nonzero `G`, `G'`, and `X = sdir p G'`, a lower bound for `‖G‖_q - ⟨G, X⟩` by
`‖G‖_q * cYoung p κ` times the squared Frobenius distance of `X` from `sdir p G`, when the positive singular
values of both steepest directions are bounded below by `m₀ > 0` and `0 < κ ≤ (p - 1) t ^ (p - 2)` on
`[m₀, 1]`. It gives the lower bound for the quadratic form of Section 5 on the image of the linearisation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

theorem tangent_le {g g' : ℝ → ℝ} {m M : ℝ} (hg : ∀ t ∈ Icc m M, HasDerivAt g (g' t) t)
    (hmono : MonotoneOn g' (Icc m M)) {x b : ℝ} (hx : x ∈ Icc m M) (hb : b ∈ Icc m M) :
    g x + g' x * (b - x) ≤ g b := by
  rcases lt_trichotomy x b with h | h | h
  · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun t ht => (hg t ⟨hx.1.trans ht.1, ht.2.trans hb.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hg t ⟨hx.1.trans ht.1.le, ht.2.le.trans hb.2⟩)
    have h2 := hmono hx ⟨hx.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hc.1.le
    rw [h1, le_div_iff₀ (sub_pos.2 h)] at h2
    linarith
  · subst h; simp
  · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun t ht => (hg t ⟨hb.1.trans ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hg t ⟨hb.1.trans ht.1.le, ht.2.le.trans hx.2⟩)
    have h2 := hmono ⟨hb.1.trans hc.1.le, hc.2.le.trans hx.2⟩ hx hc.2.le
    rw [h1, div_le_iff₀ (sub_pos.2 h)] at h2
    linarith

theorem bregman {p κ m : ℝ} (hp : 1 < p) (hm : 0 < m) (hκ : ∀ t ∈ Icc m 1, κ ≤ (p - 1) * t ^ (p - 2)) {x b : ℝ}
    (hx : x ∈ Icc m 1) (hb : b ∈ Icc m 1) :
    κ / 2 * (x - b) ^ 2 ≤ x ^ p / (p / (p - 1)) + b ^ p / p - x ^ (p - 1) * b := by
  have hp0 : 0 < p := by linarith
  have h1 : MonotoneOn (fun t : ℝ => t ^ (p - 1) - κ * t) (Icc m 1) := by
    intro s hs t ht hst
    have h2 := monotoneOn_of_deriv_nonneg (convex_Icc m 1) (f := fun t : ℝ => t ^ (p - 1) - κ * t)
      (fun t ht => ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hm.trans_le ht.1).ne')).sub
        ((hasDerivAt_id t).const_mul κ)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hm.trans ht.1).ne')).sub
          ((hasDerivAt_id t).const_mul κ)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have h3 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hm.trans ht.1).ne')).sub
          ((hasDerivAt_id t).const_mul κ)).deriv
        have h4 := hκ t ⟨ht.1.le, ht.2.le⟩
        have h5 : p - 1 - 1 = p - 2 := by ring
        rw [h5] at h3
        change 0 ≤ deriv ((fun x : ℝ => x ^ (p - 1)) - fun y => κ * id y) t
        rw [h3]; linarith)
    exact h2 hs ht hst
  have h6 := tangent_le (g := fun t : ℝ => t ^ p / p - κ / 2 * t ^ 2) (g' := fun t => t ^ (p - 1) - κ * t) (fun t ht => by
    have h7 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (hm.trans_le ht.1).ne')).div_const p).sub
      ((hasDerivAt_pow 2 t).const_mul (κ / 2))
    convert h7 using 1
    field_simp; norm_num; ring) h1 hx hb
  have h8 : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one (hm.trans_le hx.1).ne']; congr 1; ring
  have h9 : x ^ p / (p / (p - 1)) = x ^ p - x ^ p / p := by field_simp
  rw [h9]
  nlinarith

/-- The constant in the strong form of Hölder's inequality. -/
def cYoung (p κ : ℝ) : ℝ := min (κ / 2) (min (κ / (2 * p)) (κ / (2 * p * (p - 1))))

theorem cYoung_pos {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) : 0 < cYoung p κ := by
  have : 0 < p - 1 := by linarith
  unfold cYoung; positivity

theorem young_terms {p κ m : ℝ} (hp : 1 < p) (hκ0 : 0 < κ) (hm : 0 < m) (hκ : ∀ t ∈ Icc m 1, κ ≤ (p - 1) * t ^ (p - 2)) :
    (∀ x ∈ Icc m 1, ∀ b ∈ Icc m 1, cYoung p κ * ((x - b) * (x - b)) ≤ x ^ p / (p / (p - 1)) + b ^ p / p - x ^ (p - 1) * b) ∧
    (∀ x ∈ Icc m 1, ∀ b ∈ Icc m 1, cYoung p κ * ((x + b) * (x + b)) ≤ x ^ p / (p / (p - 1)) + b ^ p / p + x ^ (p - 1) * b) ∧
    (∀ x ∈ Icc m 1, cYoung p κ * (x * x) ≤ x ^ p / (p / (p - 1))) ∧ ∀ b ∈ Icc m 1, cYoung p κ * (b * b) ≤ b ^ p / p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hc := cYoung_pos hp hκ0
  have c1 : cYoung p κ ≤ κ / 2 := min_le_left _ _
  have c2 : cYoung p κ ≤ κ / (2 * p) := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : cYoung p κ ≤ κ / (2 * p * (p - 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : ∀ x ∈ Icc m 1, κ / (p - 1) * (x * x) ≤ x ^ p := fun x hx => by
    have hx0 : 0 < x := hm.trans_le hx.1
    have h2 : x ^ p = x ^ (p - 2) * (x * x) := by
      rw [← sq, ← Real.rpow_natCast x 2, ← Real.rpow_add hx0]; congr 1; push_cast; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hp1, mul_comm]
    exact hκ x hx
  have h3 : ∀ x ∈ Icc m 1, 2 * cYoung p κ * (x * x) ≤ x ^ p / (p / (p - 1)) := fun x hx => by
    calc 2 * cYoung p κ * (x * x) ≤ 2 * (κ / (2 * p)) * (x * x) := by gcongr; exact mul_self_nonneg x
      _ = κ / (p - 1) * (x * x) / (p / (p - 1)) := by field_simp
      _ ≤ _ := by gcongr; exact h1 x hx
  have h4 : ∀ x ∈ Icc m 1, 2 * cYoung p κ * (x * x) ≤ x ^ p / p := fun x hx => by
    calc 2 * cYoung p κ * (x * x) ≤ 2 * (κ / (2 * p * (p - 1))) * (x * x) := by gcongr; exact mul_self_nonneg x
      _ = κ / (p - 1) * (x * x) / p := by field_simp
      _ ≤ _ := by gcongr; exact h1 x hx
  refine ⟨fun x hx b hb => ?_, fun x hx b hb => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ (bregman hp hm hκ hx hb)
    rw [← sq]
    exact mul_le_mul_of_nonneg_right c1 (sq_nonneg _)
  · have h5 : 0 ≤ x ^ (p - 1) * b := mul_nonneg (Real.rpow_nonneg (hm.le.trans hx.1) _) (hm.le.trans hb.1)
    nlinarith [h3 x hx, h4 b hb, mul_nonneg hc.le (sq_nonneg (x - b))]
  · nlinarith [h3 x hx, mul_nonneg hc.le (mul_self_nonneg x)]
  · nlinarith [h4 x hx, mul_nonneg hc.le (mul_self_nonneg x)]

variable {m n : ℕ}

/-- The smallest positive singular value of the steepest direction of a matrix with `r` positive singular
values. -/
def lowS (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : ℝ :=
  (dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * sval G (r - 1) ^ (1 / ((p : ℝ) - 1))

/-- The singular values of the steepest direction. -/
def dirS (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin (svdK G)) : ℝ :=
  (dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * sval G i ^ (1 / ((p : ℝ) - 1))

theorem sdir_eq_dec {p : ℝ≥0} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) :
    sdir p G = dec (svdU G) (dirS p G) (svdV G) := by
  rw [sdir_eq hp]
  exact (dec_smul _ _ _ _).symm

theorem dirS_pos {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) (i : Fin (svdK G)) : 0 < dirS p G i :=
  mul_pos (inv_pos.2 (Real.rpow_pos_of_pos (dnorm_pos (coe_gt hp) hG) _)) (Real.rpow_pos_of_pos (svdK_pos G i.2) _)

theorem sum_dirS {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) : ∑ i, dirS p G i ^ (p : ℝ) = 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by have : (1 : ℝ) < p := by exact_mod_cast hp
                                         linarith
  have h0 := dnorm_pos (coe_gt hp) hG
  have h1 : dnorm p G ^ ((p : ℝ) / (p - 1)) = ∑ i : Fin (svdK G), sval G i ^ ((p : ℝ) / (p - 1)) := by
    rw [dnorm, ite_eq_right ENNReal.coe_ne_top, toReal_nn, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) _)]
    have : ((p : ℝ) - 1) / p * (p / (p - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
    exact sum_sval_svd G (f := fun x => x ^ ((p : ℝ) / (p - 1))) (Real.zero_rpow (by positivity))
  have h2 : ∀ i, dirS p G i ^ (p : ℝ) = (dnorm p G ^ ((p : ℝ) / (p - 1)))⁻¹ * sval G i ^ ((p : ℝ) / (p - 1)) := fun i => by
    have e : 1 / ((p : ℝ) - 1) * p = p / (p - 1) := by field_simp
    rw [dirS, Real.mul_rpow (by positivity) (Real.rpow_nonneg (sval_nonneg _ _) _), Real.inv_rpow (by positivity),
      ← Real.rpow_mul h0.le, ← Real.rpow_mul (sval_nonneg _ _), e]
  simp only [h2]
  rw [← Finset.mul_sum, ← h1]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos h0 _).ne'

theorem dirS_le_one {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) (i : Fin (svdK G)) : dirS p G i ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  by_contra h
  push Not at h
  have h1 : 1 < dirS p G i ^ (p : ℝ) := Real.one_lt_rpow h hp0
  have h2 := Finset.single_le_sum (f := fun i => dirS p G i ^ (p : ℝ)) (fun i _ => Real.rpow_nonneg (dirS_pos hp hG i).le _)
    (Finset.mem_univ i)
  rw [sum_dirS hp hG] at h2
  linarith

/-- **Strong Hölder inequality.** -/
theorem holder_strong {p : ℝ≥0} (hp : 1 < p) {G G' : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) (hG' : G' ≠ 0) {κ m₀ : ℝ}
    (hκ0 : 0 < κ) (hm : 0 < m₀) (hκ : ∀ t ∈ Icc m₀ 1, κ ≤ ((p : ℝ) - 1) * t ^ ((p : ℝ) - 2)) (h1 : ∀ i, m₀ ≤ dirS p G i)
    (h2 : ∀ i, m₀ ≤ dirS p G' i) :
    dnorm p G * (cYoung p κ * nF (sdir p G - sdir p G') ^ 2) ≤ dnorm p G - frob G (sdir p G') := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hC : Coupled (svdU G) (svdV G) (svdU G') (svdV G') := ⟨svdU_orth G, svdV_orth G, svdU_orth G', svdV_orth G'⟩
  set x := dirS p G with hx
  set b := dirS p G' with hb
  have hxI : ∀ i, x i ∈ Icc m₀ 1 := fun i => ⟨h1 i, dirS_le_one hp hG i⟩
  have hbI : ∀ i, b i ∈ Icc m₀ 1 := fun i => ⟨h2 i, dirS_le_one hp hG' i⟩
  have hGe : G = dnorm p G • dec (svdU G) (fun i => x i ^ ((p : ℝ) - 1)) (svdV G) := by
    conv_lhs => rw [eq_smul_sfun_sdir hp hG, sdir_eq_dec hp, sfun_dec (f := fun x => x ^ ((p : ℝ) - 1)) (svdU_orth G) (svdV_orth G)
      (fun i => (dirS_pos hp hG i).le) (Real.zero_rpow hp2.ne')]
  have h3 := holder_identity (U := svdU G) (V := svdV G) (U' := svdU G') (V' := svdV G') (fun i => x i ^ ((p : ℝ) - 1)) b p
  have h4 : ∀ i, (x i ^ ((p : ℝ) - 1)) ^ ((p : ℝ) / (p - 1)) = x i ^ (p : ℝ) := fun i => by
    rw [← Real.rpow_mul (dirS_pos hp hG i).le]; congr 1; field_simp
  simp only [h4] at h3
  rw [← Finset.sum_div, ← Finset.sum_div, sum_dirS hp hG, sum_dirS hp hG'] at h3
  have h5 : (1 : ℝ) / (p / (p - 1)) + 1 / p = 1 := by field_simp; ring
  rw [h5] at h3
  have h6 := hC.frob_sub x x b b
  rw [← nF_sq, ← sdir_eq_dec hp, ← sdir_eq_dec hp] at h6
  obtain ⟨t1, t2, t3, t4⟩ := young_terms hp1 hκ0 hm hκ
  have h7 : cYoung p κ * nF (sdir p G - sdir p G') ^ 2 ≤
      1 - frob (dec (svdU G) (fun i => x i ^ ((p : ℝ) - 1)) (svdV G)) (dec (svdU G') b (svdV G')) := by
    rw [h3, h6, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_))
      (Finset.sum_le_sum fun j _ => ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have u1 := mul_le_mul_of_nonneg_right (t1 _ (hxI i) _ (hbI j)) (wpos_nonneg (U := svdU G) (V := svdV G)
        (U' := svdU G') (V' := svdV G') i j)
      have u2 := mul_le_mul_of_nonneg_right (t2 _ (hxI i) _ (hbI j)) (wneg_nonneg (U := svdU G) (V := svdV G)
        (U' := svdU G') (V' := svdV G') i j)
      linarith
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (t3 _ (hxI i)) (hC.rowDefect_nonneg i)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (t4 _ (hbI j)) (hC.colDefect_nonneg j)
  have h8 : frob G (sdir p G') = dnorm p G * frob (dec (svdU G) (fun i => x i ^ ((p : ℝ) - 1)) (svdV G)) (dec (svdU G') b (svdV G')) := by
    rw [← sdir_eq_dec hp, ← frob_smul_left, ← hGe]
  rw [h8]
  calc _ ≤ dnorm p G * (1 - frob (dec (svdU G) (fun i => x i ^ ((p : ℝ) - 1)) (svdV G)) (dec (svdU G') b (svdV G'))) :=
        mul_le_mul_of_nonneg_left h7 (dnorm_nonneg _ _)
    _ = _ := by ring

end SchattenSteepestFlowDeepLinearNetworksEscapes
