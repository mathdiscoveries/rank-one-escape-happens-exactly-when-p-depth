/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.UniqueAE
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Young
public import SchattenSteepestFlowDeepLinearNetworksEscapes.LevelRepel

/-!
# Regular starts

For `L ≥ 2`, from almost every start of the early flow the solution is unique on `[0, ∞)`, no gradient
vanishes at any nonnegative time, and `⟨M, P⟩` is positive from some time on. This is proved for `1 < p < ∞`
if all widths are at least `rank M ≥ 2`, and for `1 < p ≤ 2` if `M` has at least two nonzero singular values
and all widths are at least two. For targets of rank at least two these results supply, by another
argument, the almost-everywhere properties needed from Proposition 4.2 and Lemma 4.3 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- A function of the weights that is affine in every entry and at most quadratic in the gradient of one layer
detects the zeros of this gradient along a good solution. -/
theorem good_nonvanishing {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {F : Fin L → Layers h → ℝ}
    (hF : ∀ l, Continuous (F l)) (hA : ∀ l, IsEntryAffine (F l)) (hne : ∀ l, ∃ W, F l W ≠ 0)
    (hq : ∀ R > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ (W : Layers h) (l : Fin L), nF (grad M W l) ≤ R → |F l W| ≤ C * nF (grad M W l) ^ 2)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ w : Layers h, ∀ N : ℕ, ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ (∀ t ∈ Icc (0 : ℝ) N, ∀ l, grad M (Y t) l ≠ 0) ∧
      ∀ l, ∫⁻ t in Icc (0 : ℝ) N, npow β (F l (Y t)) ≠ ∞ := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hgood := exists_good_family hp M (ι := Fin L ⊕ Fin L) (F := fun o W => F (o.elim id id) W)
    (β := Sum.elim (fun _ => β) fun _ => 1 / 2)
    (by rintro (l | l); exacts [⟨hβ, hβ1⟩, ⟨by norm_num, by norm_num⟩])
    (fun o => hF _) (fun o => hA _) (fun o => hne _)
  filter_upwards [hgood, ae_all_iff.2 fun l => ae_ne_zero (hF l) (hA l) (hne l)] with w hw1 hw2 N
  obtain ⟨Y, hY, hY0, hYi⟩ := hw1 N
  refine ⟨Y, hY, hY0, fun t₀ ht₀ l h0 => ?_, fun l => hYi (Sum.inl l)⟩
  have hS := hY.speed hp1
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn ((hS.continuousOn hp0).mono
    (show Icc 0 (N : ℝ) ⊆ Ici 0 from fun t ht => ht.1))).isBounded.exists_norm_le
  have hYR : ∀ t ∈ Icc (0 : ℝ) N, ‖Y t‖ ≤ R := fun t ht => hR _ (mem_image_of_mem _ ht)
  obtain ⟨K, hK, hlip⟩ := early_grad_lipschitz M R
  have hc0 := layBound_nonneg h
  have hgr : ∀ t ∈ Icc 0 t₀, nF (grad M (Y t) l) ≤ K * layBound h * (t₀ - t) := fun t ht => by
    have h1 := hlip (Y t) (Y t₀) (hYR t ⟨ht.1, ht.2.trans ht₀.2⟩) (hYR t₀ ht₀) l
    rw [h0, sub_zero, norm_sub_rev] at h1
    calc _ ≤ _ := h1
      _ ≤ K * (layBound h * (t₀ - t)) := mul_le_mul_of_nonneg_left (hS.norm_sub_le hp0 ht.1 ht.2) hK
      _ = _ := by ring
  obtain ⟨C, hC, hmin⟩ := hq (K * layBound h * N + 1) (by positivity)
  have hz : ∀ t ∈ Icc 0 t₀, |F l (Y t)| ≤ C * (K * layBound h + 1) ^ 2 * (t₀ - t) ^ 2 := fun t ht => by
    have h1 := hgr t ht
    have h3 : 0 ≤ t₀ - t := sub_nonneg.2 ht.2
    have h2 := hmin (Y t) l (h1.trans (by
      have := mul_le_mul_of_nonneg_left (show t₀ - t ≤ N by linarith [ht.1, ht₀.2]) (mul_nonneg hK hc0)
      linarith))
    refine h2.trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nF_nonneg _) (h1.trans ?_) 2) hC.le
    exact mul_le_mul_of_nonneg_right (by linarith) h3
  rcases ht₀.1.eq_or_lt with h2 | h2
  · have h3 := hz 0 ⟨le_rfl, ht₀.1⟩
    rw [← h2, sub_zero, hY0] at h3
    exact hw2 l (abs_nonpos_iff.1 (h3.trans (by norm_num)))
  · exact ne_top_of_le_ne_top (hYi (Sum.inr l)) (lintegral_mono_set (Icc_subset_Icc_right ht₀.2))
      (lintegral_half_top h2 (by positivity) hz)

/-- What the main argument needs to know about a start `w`. -/
def Regular (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (w : Layers h) : Prop :=
  (∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → ∀ t, 0 ≤ t → Y t = Y' t) ∧
  ∀ Y : ℝ → Layers h, GFlow p M 0 Y → Y 0 = w → (∀ t, 0 ≤ t → ∀ l, grad M (Y t) l ≠ 0) ∧ ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < frob M (net (Y t))

/-- Almost-everywhere uniqueness, nonvanishing gradients and eventual positivity for `L ≥ 2`, finite `p > 1` and all
widths at least `rank M ≥ 2`, as needed from Proposition 4.2 and Lemma 4.3. -/
theorem regular_ae (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 2 ≤ r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) : ∀ᵐ w : Layers h, Regular p M w := by
  have hL0 : 0 < L := by omega
  have hM0 : M ≠ 0 := by
    intro h0
    have h1 := hM.sval_eq 0
    rw [h0, sval_zero_matrix, dite_eq_left (show 0 < r by omega)] at h1
    exact (hM.2.2.2.1 _).ne h1
  obtain ⟨Q, hQ, -⟩ := exists_aligned_frame (h := h) hL0 hM hw
  have hgood := good_nonvanishing hp (M := M) (F := fun l W => minor Q W l) (fun l => continuous_minor Q l) (fun l => minor_entryAffine Q l)
    (fun l => ⟨diagLayers Q fun _ _ => 1, by rw [minor_frame hQ.1]; exact one_ne_zero⟩) (fun R hR => minor_le_sq hr hM hQ hR)
    (β := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hgood, early_unique_ae hL0 hp hr hM hw, early_alignment_positive hL M hM0 (fun k => hM.rank_eq.le.trans (hw k)) p hp]
    with w h1 h2 h3
  refine ⟨h2, fun Y hY hY0 => ⟨fun t ht l => ?_, h3 Y (earlyFlow_iff_gflow.2 hY) hY0⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨Z, hZ, hZ0, hZn, -⟩ := h1 N
  rw [h2 Y Z hY hZ hY0 hZ0 t ht]
  exact hZn t ⟨ht, hN⟩ l

/-- For `p ≤ 2` the steepest direction is Lipschitz, with a constant that depends only on the size of the
gradient. -/
theorem sdir_shallow {p : ℝ≥0} (hp : 1 < p) (hp2 : p ≤ 2) (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G G' X' : Matrix (Fin m) (Fin n) ℝ), G ≠ 0 →
    schatten p X' ≤ 1 → (G' ≠ 0 → X' = sdir p G') → dnorm p G * nF (sdir p G - X') ≤ C * nF (G - G') := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp2' : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
  have hp1 := coe_gt hp
  have hκ : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set cY := cYoung (p : ℝ) ((p : ℝ) - 1)
  have hcY : 0 < cY := cYoung_pos hp' hκ
  set b : ℝ := √((m : ℝ) * n * n) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  refine ⟨cY⁻¹ + b * (2 * b), by positivity, fun G G' X' hG hX' hXG => ?_⟩
  have hN := dnorm_pos hp1 hG
  by_cases hG' : G' = 0
  · subst hG'
    have h1 : nF (sdir p G - X') ≤ 2 * b := by
      have h2 := nF_le_schatten (zero_lt_one.trans hp1).ne' (sdir p G)
      have h3 := nF_le_schatten (zero_lt_one.trans hp1).ne' X'
      have h4 := mul_le_mul_of_nonneg_left (sdir_spec hp1 G).1 hb0
      have h5 := mul_le_mul_of_nonneg_left hX' hb0
      linarith [nF_sub (sdir p G) X']
    rw [sub_zero]
    calc _ ≤ (b * nF G) * (2 * b) := mul_le_mul (dnorm_le_nF hp1 G) h1 (nF_nonneg _) (mul_nonneg hb0 (nF_nonneg _))
      _ = b * (2 * b) * nF G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [inv_pos.2 hcY]) (nF_nonneg _)
  · rw [hXG hG']
    obtain ⟨m₁, hm₁, b1⟩ := exists_lower fun i => dirS_pos hp hG i
    obtain ⟨m₂, hm₂, b2⟩ := exists_lower fun i => dirS_pos hp hG' i
    have h1 := pair_lower hp hG hG' hκ (lt_min hm₁ hm₂) (fun t ht => le_mul_of_one_le_right hκ.le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ((lt_min hm₁ hm₂).trans_le ht.1) ht.2 (by linarith)))
      (fun i => (min_le_left _ _).trans (b1 i)) fun i => (min_le_right _ _).trans (b2 i)
    have h2 := h1.trans (frob_le_nF _ _)
    rw [nF_sub_comm G' G, nF_sub_comm (sdir p G') (sdir p G)] at h2
    set x := nF (sdir p G - sdir p G') with hx
    have hx0 : 0 ≤ x := nF_nonneg _
    have hy0 : 0 ≤ nF (G - G') := nF_nonneg _
    have h3 : dnorm p G * cY * x ≤ nF (G - G') := by
      rcases hx0.eq_or_lt with h4 | h4
      · rw [← h4, mul_zero]; exact hy0
      · refine le_of_mul_le_mul_right ?_ h4
        calc _ = dnorm p G * (cY * x ^ 2) := by ring
          _ ≤ _ := h2
    have h5 : dnorm p G * x ≤ cY⁻¹ * nF (G - G') := by
      rw [inv_mul_eq_div, le_div_iff₀ hcY]; linarith
    exact h5.trans (mul_le_mul_of_nonneg_right (by nlinarith) hy0)

/-- The determinant of a gradient, compressed to two frames. -/
def cminor (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (l : Fin L)
    (W : Layers h) : ℝ := ((Q l.succ)ᵀ * grad M W l * Q l.castSucc).det

theorem continuous_cminor (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (l : Fin L) :
    Continuous (cminor M Q l) :=
  ((continuous_const.matrix_mul (continuous_grad_right M l)).matrix_mul continuous_const).matrix_det

theorem cminor_entryAffine (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (l : Fin L) :
    IsEntryAffine (cminor M Q l) := by
  intro k i j W
  change ∃ a b : ℝ, ∀ t : ℝ, cminor M Q l (setEntry W k i j t) = a + t * b
  have ex : ∀ {m n : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
      (x : Fin n → ℝ) (y : Fin m → ℝ), ∃ a b : ℝ, ∀ t : ℝ, (A * (S + t • Matrix.vecMulVec x y)ᵀ * B).det = a + t * b := by
    intro m n A B S x y
    obtain ⟨a, b, h1⟩ := det_rank_one_affine (A * Sᵀ * B) (A *ᵥ y) (x ᵥ* B)
    refine ⟨a, b, fun t => ?_⟩
    rw [← h1, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_vecMulVec, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  rcases le_or_gt k l with hkl | hkl
  · have h1 : ∀ t, suf (setEntry W k i j t) l.succ = suf W l.succ := fun t =>
      suf_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by
        rintro rfl
        have := Fin.le_def.1 hm
        have := Fin.le_def.1 hkl
        simp at *; omega)
    obtain ⟨S, x, y, h2⟩ := pre_setEntry W k i j l.castSucc
    obtain ⟨a, b, h3⟩ := ex ((Q l.succ)ᵀ * (suf W l.succ)ᵀ * M) (Q l.castSucc) S x y
    refine ⟨a, b, fun t => ?_⟩
    rw [← h3, cminor, grad, h1, h2]
    simp only [Matrix.mul_assoc]
  · have h1 : ∀ t, pre (setEntry W k i j t) l.castSucc = pre W l.castSucc := fun t =>
      pre_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by
        rintro rfl
        exact absurd (Fin.castSucc_lt_castSucc_iff.1 hm) (not_lt.2 hkl.le))
    obtain ⟨S, x, y, h2⟩ := suf_setEntry W k i j l.succ
    obtain ⟨a, b, h3⟩ := ex (Q l.succ)ᵀ (M * (pre W l.castSucc)ᵀ * Q l.castSucc) S x y
    refine ⟨a, b, fun t => ?_⟩
    rw [← h3, cminor, grad, h1, h2]
    simp only [Matrix.mul_assoc]

/-- **Uniqueness for `p ≤ 2`**, along a solution on which the reciprocal norms of the gradients are integrable. -/
theorem unique_shallow {p : ℝ≥0} (hp : 1 < p) (hp2 : p ≤ 2) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {F : Fin L → Layers h → ℝ}
    (hF : ∀ l, Continuous (F l))
    (hq : ∀ R > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ (W : Layers h) (l : Fin L), nF (grad M W l) ≤ R → |F l W| ≤ C * nF (grad M W l) ^ 2)
    {Y W : ℝ → Layers h} (hY : GFlow p M 0 Y) (hW : GFlow p M 0 W) {b : ℝ} (hb : 0 ≤ b) (h0 : W 0 = Y 0)
    (hne : ∀ t ∈ Icc 0 b, ∀ l, grad M (Y t) l ≠ 0) (hint : ∀ l, ∫⁻ t in Icc 0 b, npow (1 / 2) (F l (Y t)) ≠ ∞) :
    ∀ t ∈ Icc 0 b, W t = Y t := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hsub : Icc 0 b ⊆ Ici 0 := fun t ht => ht.1
  have hYc : ContinuousOn Y (Icc 0 b) := ((hY.speed hp1).continuousOn hp0).mono hsub
  have hWc : ContinuousOn W (Icc 0 b) := ((hW.speed hp1).continuousOn hp0).mono hsub
  obtain ⟨R1, hR1⟩ := (isCompact_Icc.image_of_continuousOn hYc).isBounded.exists_norm_le
  obtain ⟨R2, hR2⟩ := (isCompact_Icc.image_of_continuousOn hWc).isBounded.exists_norm_le
  set R := max R1 R2 with hR
  have hYR : ∀ t ∈ Icc 0 b, ‖Y t‖ ≤ R := fun t ht => (hR1 _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hWR : ∀ t ∈ Icc 0 b, ‖W t‖ ≤ R := fun t ht => (hR2 _ (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  obtain ⟨K1, hK1, hlip⟩ := early_grad_lipschitz M R
  obtain ⟨R', hR', hGR⟩ : ∃ R' > (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ l, nF (grad M (Y t) l) ≤ R' := by
    refine ⟨K1 * (R + R) + ∑ l, nF (grad M (Y 0) l) + 1, ?_, fun t ht l => ?_⟩
    · have : 0 ≤ R := (norm_nonneg _).trans (hYR 0 ⟨le_rfl, hb⟩)
      have := Finset.sum_nonneg fun (l : Fin L) (_ : l ∈ Finset.univ) => nF_nonneg (grad M (Y 0) l)
      positivity
    · have h1 := hlip (Y t) (Y 0) (hYR t ht) (hYR 0 ⟨le_rfl, hb⟩) l
      have h2 : ‖Y t - Y 0‖ ≤ R + R := (norm_sub_le _ _).trans (add_le_add (hYR t ht) (hYR 0 ⟨le_rfl, hb⟩))
      have h3 := nF_add (grad M (Y t) l - grad M (Y 0) l) (grad M (Y 0) l)
      rw [sub_add_cancel] at h3
      have h4 := Finset.single_le_sum (f := fun l => nF (grad M (Y 0) l)) (fun l _ => nF_nonneg _) (Finset.mem_univ l)
      have h5 := mul_le_mul_of_nonneg_left h2 hK1
      linarith
  obtain ⟨C, hC, hmin⟩ := hq R' hR'
  choose K2 hK2 hsens using fun l : Fin L => sdir_shallow hp hp2 (h l.succ) (h l.castSucc)
  set A : Fin L → ℝ := fun l => K2 l * K1 * (((h l.castSucc : ℝ) + 1) * √C) with hAdef
  have hA0 : ∀ l, 0 ≤ A l := fun l => by have := hK2 l; positivity
  set k : ℝ → ℝ := fun t => ∑ l, A l * |F l (Y t)| ^ (-(1 / 2 : ℝ)) with hk
  have hk1 : ∀ t l, 0 ≤ A l * |F l (Y t)| ^ (-(1 / 2 : ℝ)) := fun t l => mul_nonneg (hA0 l) (Real.rpow_nonneg (abs_nonneg _) _)
  have hI := fun l => intervalIntegrable_of_npow (show (0 : ℝ) < 1 / 2 by norm_num) hb ((hF l).comp_continuousOn hYc) (hint l)
  have hkI : IntervalIntegrable k volume 0 b := by
    have h1 := IntervalIntegrable.sum (μ := volume) (a := 0) (b := b) Finset.univ
      (f := fun l t => A l * |F l (Y t)| ^ (-(1 / 2 : ℝ))) fun l _ => (hI l).1.const_mul _
    have h2 : k = ∑ l, fun t => A l * |F l (Y t)| ^ (-(1 / 2 : ℝ)) := by
      funext t; rw [Finset.sum_apply]
    rw [h2]; exact h1
  have hzero := curve_zero_of_integrable (X := fun t => Y t - W t) (a := 0) (b := b) (k := k)
    (fun l i j => by
      have := (hY.1.entry l i j).add (hW.1.entry l i j).neg
      simpa only [Pi.sub_apply, sub_eq_add_neg] using this) le_rfl hb
    hkI (fun t => Finset.sum_nonneg fun l _ => hk1 t l)
    (by simp only [h0]; exact sub_self _) (by
      filter_upwards [ae_Ioo_of_ae hY.1.ae_hasDerivAt le_rfl (b := b), ae_Ioo_of_ae hY.2 le_rfl (b := b),
        ae_Ioo_of_ae hW.1.ae_hasDerivAt le_rfl (b := b), ae_Ioo_of_ae hW.2 le_rfl (b := b), ae_all_iff.2 fun l => (hI l).2]
        with t d1 d2 d3 d4 d5 ht
      have htI := Ioo_subset_Icc_self ht
      refine ⟨velocity Y t - velocity W t, fun l i j => (d1 ht l i j).sub (d3 ht l i j), fun l => ?_⟩
      have hG := hne t htI l
      have hm := hmin (Y t) l (hGR t htI l)
      have hm0 : 0 < |F l (Y t)| := abs_pos.2 (d5 l ht)
      have e1 : lay (velocity Y t) l = sdir p (grad M (Y t) l) := early_velocity hp (d2 ht l) hG
      have h1 := hsens l (grad M (Y t) l) (grad M (W t) l) (lay (velocity W t) l) hG (d4 ht l).1
        fun hG => early_velocity hp (d4 ht l) hG
      have h2 := hlip (Y t) (W t) (hYR t htI) (hWR t htI) l
      have hN := dnorm_pos hp1 hG
      have h3 : (dnorm p (grad M (Y t) l))⁻¹ ≤ ((h l.castSucc : ℝ) + 1) * √C * |F l (Y t)| ^ (-(1 / 2 : ℝ)) := by
        have q1 : √|F l (Y t)| ≤ √C * nF (grad M (Y t) l) := by
          refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (nF_nonneg _), ?_⟩
          rw [mul_pow, Real.sq_sqrt hC.le]; exact hm
        have q2 := nF_le_dnorm hp1 (grad M (Y t) l)
        have q3 : 0 < √|F l (Y t)| := Real.sqrt_pos.2 hm0
        rw [Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hN q3, one_mul]
        calc _ ≤ √C * nF (grad M (Y t) l) := q1
          _ ≤ √C * (((h l.castSucc : ℝ) + 1) * dnorm p (grad M (Y t) l)) := mul_le_mul_of_nonneg_left q2 (Real.sqrt_nonneg _)
          _ = _ := by ring
      change nF (lay (velocity Y t) l - lay (velocity W t) l) ≤ k t * ‖Y t - W t‖
      rw [e1]
      calc _ ≤ (dnorm p (grad M (Y t) l))⁻¹ * (K2 l * nF (grad M (Y t) l - grad M (W t) l)) := by
            rw [inv_mul_eq_div, le_div_iff₀ hN, mul_comm]; exact h1
        _ ≤ (((h l.castSucc : ℝ) + 1) * √C * |F l (Y t)| ^ (-(1 / 2 : ℝ))) * (K2 l * (K1 * ‖Y t - W t‖)) :=
            mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (hK2 l)) (mul_nonneg (hK2 l) (nF_nonneg _)) (by positivity)
        _ = A l * |F l (Y t)| ^ (-(1 / 2 : ℝ)) * ‖Y t - W t‖ := by rw [hAdef]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l => A l * |F l (Y t)| ^ (-(1 / 2 : ℝ)))
            (fun l _ => hk1 t l) (Finset.mem_univ l)) (norm_nonneg _))
  intro t ht
  exact (sub_eq_zero.1 (hzero t ht)).symm

/-- Almost-everywhere uniqueness, nonvanishing gradients and eventual positivity for `L ≥ 2`, `1 < p ≤ 2`,
`rank M ≥ 2` and all widths at least two. -/
theorem regular_ae_shallow (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hp2 : p ≤ 2) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : 2 ≤ svdK M) (hw : ∀ k, 2 ≤ h k) : ∀ᵐ w : Layers h, Regular p M w := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hSVD := isCompactSVD_svd M
  obtain ⟨Q, hQ, -, -⟩ := exists_singular_frame (h := h) hL0 hSVD (Fin.castLEEmb hM) hw
  have hd : ∀ i : Fin 2, 0 < sval M (Fin.castLEEmb hM i) := fun i => hSVD.2.2.2.1 _
  have hne : ∀ l, ∃ W : Layers h, cminor M Q l W ≠ 0 := fun l => by
    refine ⟨diagLayers Q fun _ _ => 1, ?_⟩
    rw [cminor, grad_diag hL hQ.1 hQ.2.1 hQ.2.2, frame_conj_dec (hQ.1 _) (hQ.1 _), Matrix.det_diagonal]
    simp only [Finset.prod_const_one, mul_one]
    exact (Finset.prod_pos fun i _ => hd i).ne'
  have hq : ∀ R > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ (W : Layers h) (l : Fin L), nF (grad M W l) ≤ R →
      |cminor M Q l W| ≤ C * nF (grad M W l) ^ 2 := fun R _ => by
    refine ⟨1, one_pos, fun W l _ => (det_compress_le (hQ.1 _) (hQ.1 _) _).trans ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_one, one_mul, sq]
    exact mul_le_mul (sval_le_nF _ _) (sval_le_nF _ _) (sval_nonneg _ _) (nF_nonneg _)
  have hgood := good_nonvanishing hp (M := M) (F := cminor M Q) (continuous_cminor M Q) (cminor_entryAffine M Q) hne hq
    (β := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hneg⟩ := early_negative_alignment_ends hL (show 0 < svdK M by omega) p hp
  filter_upwards [hgood, ae_ne_zero (continuous_f M) (frob_entryAffine M) ⟨_, (frob_frame_pos hL0 two_pos hd hQ).ne'⟩] with w h1 h2
  have huniq : ∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → ∀ t, 0 ≤ t → Y t = Y' t := by
    intro Y Y' hY hY' hY0 hY'0 t ht
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨Z, hZ, hZ0, hZn, hZi⟩ := h1 N
    rw [unique_shallow hp hp2 (continuous_cminor M Q) hq hZ hY N.cast_nonneg (by rw [hY0, hZ0]) hZn hZi t ⟨ht, hN⟩,
      unique_shallow hp hp2 (continuous_cminor M Q) hq hZ hY' N.cast_nonneg (by rw [hY'0, hZ0]) hZn hZi t ⟨ht, hN⟩]
  refine ⟨huniq, fun Y hY hY0 => ?_⟩
  have hGn : ∀ t, 0 ≤ t → ∀ l, grad M (Y t) l ≠ 0 := fun t ht l => by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨Z, hZ, hZ0, hZn, -⟩ := h1 N
    rw [huniq Y Z hY hZ hY0 hZ0 t ht]
    exact hZn t ⟨ht, hN⟩ l
  refine ⟨hGn, ?_⟩
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  swap
  · exact ⟨0, le_rfl, fun t ht => hY.frob_pos hp1 le_rfl ht (by rw [hY0]; exact hgt)⟩
  obtain ⟨t', ht'0, -, ht'2⟩ := hneg h M _ _ _ hSVD Y (earlyFlow_iff_gflow.2 hY) (by rw [hY0]; exact hlt)
  refine ⟨t' + 1, by linarith, fun t ht => ?_⟩
  have h3 := hY.pot_sub hp1 ht'0 (show t' ≤ t by linarith)
  simp only [pot_zero, ht'2, sub_zero] at h3
  rw [← h3]
  have hrc : ContinuousOn (fun s => rate p M 0 (Y s)) (Icc t' t) := ((hY.speed hp1).continuousOn_rate hp1 M 0).mono fun s hs => ht'0.trans hs.1
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hrc.intervalIntegrable_of_Icc (by linarith)) (fun s hs => ?_) (by linarith)
  rw [rate_zero]
  exact Finset.sum_pos (fun l _ => dnorm_pos hp1 (hGn s (ht'0.trans hs.1.le) l)) ⟨⟨0, hL0⟩, Finset.mem_univ _⟩

end SchattenSteepestFlowDeepLinearNetworksEscapes
