/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Regular

/-!
# The steepest direction near a matrix with a dominant singular value

Let `1 < p < ∞`, `G : Matrix (Fin m) (Fin n) ℝ` be nonzero, `σ > 0`, `sval G 1 ≤ σ / 2`, and let `a`, `b` be
columns of lengths `m` and `n`. The errors in approximating `sdir p G * b` and `(sdir p G)ᵀ * a` by `gain p G`
times `G * b` and `Gᵀ * a` are bounded by `2 * n ^ 3 * (defect p G * resid G a b σ)`. When `a` and `b` are unit
columns, `nF (sdir p G - a * bᵀ)` is bounded by `20 * (n + 1) ^ 7 * (ratio G ^ (1 / (p - 1)) + resid G a b σ)`.
These estimates take the place of Lemma 7.2 and of the first half of Lemma 7.3 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {m n k : ℕ}

theorem nF_le_sum (z : Matrix (Fin m) (Fin n) ℝ) : nF z ≤ ∑ i, ∑ j, |z i j| := by
  have h1 : 0 ≤ ∑ i, ∑ j, |z i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨h1, ?_⟩
  rw [frob_eq_sum, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← abs_mul_abs_self]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (Finset.single_le_sum (f := fun j => |z i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |z i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))

theorem nF_orth_le {A : Matrix (Fin m) (Fin k) ℝ} (hA : Aᵀ * A = 1) : nF A ≤ k := by
  rw [nF_orth hA]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- The coordinates of an approximate singular pair in the singular vectors, with the residuals. -/
theorem pair_coordinates {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (s : Fin k → ℝ)
    (a : Matrix (Fin m) (Fin 1) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ) (σ : ℝ) (i : Fin k) :
    |s i * (Bᵀ * b) i 0 - σ * (Aᵀ * a) i 0| ≤ k * nF (dec A s B * b - σ • a) ∧
      |s i * (Aᵀ * a) i 0 - σ * (Bᵀ * b) i 0| ≤ k * nF ((dec A s B)ᵀ * a - σ • b) := by
  set r₁ := dec A s B * b - σ • a with hr1
  set r₂ := (dec A s B)ᵀ * a - σ • b with hr2
  have e1 : s i * (Bᵀ * b) i 0 - σ * (Aᵀ * a) i 0 = (Aᵀ * r₁) i 0 := by
    have : Aᵀ * r₁ = Matrix.diagonal s * (Bᵀ * b) - σ • (Aᵀ * a) := by
      rw [hr1, Matrix.mul_sub, Matrix.mul_smul, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul, Matrix.mul_assoc]
    rw [this, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  have e2 : s i * (Aᵀ * a) i 0 - σ * (Bᵀ * b) i 0 = (Bᵀ * r₂) i 0 := by
    have : Bᵀ * r₂ = Matrix.diagonal s * (Aᵀ * a) - σ • (Bᵀ * b) := by
      rw [hr2, Matrix.mul_sub, Matrix.mul_smul, dec_transpose, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [this, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  have b1 : |(Aᵀ * r₁) i 0| ≤ k * nF r₁ := (abs_entry_le_nF _ _ _).trans ((nF_mul _ _).trans
    (mul_le_mul_of_nonneg_right (by rw [nF_transpose]; exact nF_orth_le hA) (nF_nonneg _)))
  have b2 : |(Bᵀ * r₂) i 0| ≤ k * nF r₂ := (abs_entry_le_nF _ _ _).trans ((nF_mul _ _).trans
    (mul_le_mul_of_nonneg_right (by rw [nF_transpose]; exact nF_orth_le hB) (nF_nonneg _)))
  rw [e1, e2]; exact ⟨b1, b2⟩

/-- The small singular vectors are almost orthogonal to an approximate top pair. -/
theorem small_coordinates {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) {s : Fin k → ℝ}
    (hs : ∀ i, 0 ≤ s i) {a : Matrix (Fin m) (Fin 1) ℝ} {b : Matrix (Fin n) (Fin 1) ℝ} {σ : ℝ} (hσ : 0 < σ) {i : Fin k} (hi : s i ≤ σ / 2) :
    |(Aᵀ * a) i 0| ≤ 2 * k * ((nF (dec A s B * b - σ • a) + nF ((dec A s B)ᵀ * a - σ • b)) / σ) ∧
      |(Bᵀ * b) i 0| ≤ 2 * k * ((nF (dec A s B * b - σ • a) + nF ((dec A s B)ᵀ * a - σ • b)) / σ) := by
  obtain ⟨b1, b2⟩ := pair_coordinates hA hB s a b σ i
  set r₁ := dec A s B * b - σ • a with hr1
  set r₂ := (dec A s B)ᵀ * a - σ • b with hr2
  set y := (Aᵀ * a) i 0
  set x := (Bᵀ * b) i 0
  have c1 : σ * |y| ≤ s i * |x| + k * nF r₁ := by
    have : σ * y = s i * x - (s i * x - σ * y) := by ring
    calc σ * |y| = |σ * y| := by rw [abs_mul, abs_of_pos hσ]
      _ ≤ |s i * x| + |s i * x - σ * y| := by rw [this]; exact (abs_sub _ _).trans_eq (by rw [← this])
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (hs i)]; linarith
  have c2 : σ * |x| ≤ s i * |y| + k * nF r₂ := by
    have : σ * x = s i * y - (s i * y - σ * x) := by ring
    calc σ * |x| = |σ * x| := by rw [abs_mul, abs_of_pos hσ]
      _ ≤ |s i * y| + |s i * y - σ * x| := by rw [this]; exact (abs_sub _ _).trans_eq (by rw [← this])
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (hs i)]; linarith
  have c3 : (|x| + |y|) * σ ≤ 2 * k * (nF r₁ + nF r₂) := by nlinarith [abs_nonneg x, abs_nonneg y]
  have c4 : |x| + |y| ≤ 2 * k * ((nF r₁ + nF r₂) / σ) := by
    rw [← mul_div_assoc, le_div_iff₀ hσ]; exact c3
  exact ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg y]⟩

/-- A matrix that is small on the top singular pair is small on an approximate top pair. -/
theorem dec_mul_small {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    {d : Fin k → ℝ} {ω ξ : ℝ} (hω : 0 ≤ ω) (hξ : 0 ≤ ξ) {b : Matrix (Fin n) (Fin 1) ℝ} (hd : ∀ i, d i = 0 ∨ |d i| ≤ ω ∧ |(Bᵀ * b) i 0| ≤ ξ) :
    nF (dec A d B * b) ≤ k * (k * (ω * ξ)) := by
  have h1 : dec A d B * b = A * (Matrix.diagonal d * (Bᵀ * b)) := by rw [dec, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1]
  have h2 : nF (Matrix.diagonal d * (Bᵀ * b)) ≤ k * (ω * ξ) := by
    refine (nF_le_sum _).trans ?_
    have : ∀ i : Fin k, ∑ j : Fin 1, |(Matrix.diagonal d * (Bᵀ * b)) i j| ≤ ω * ξ := fun i => by
      rw [Fin.sum_univ_one, Matrix.diagonal_mul, abs_mul]
      rcases hd i with h3 | ⟨h3, h4⟩
      · rw [h3, abs_zero, zero_mul]; exact mul_nonneg hω hξ
      · exact mul_le_mul h3 h4 (abs_nonneg _) hω
    calc _ ≤ ∑ _i : Fin k, ω * ξ := Finset.sum_le_sum fun i _ => this i
      _ = _ := by simp
  exact (nF_mul _ _).trans (mul_le_mul (nF_orth_le hA) h2 (nF_nonneg _) k.cast_nonneg)

/-- The ratio of the two largest singular values. -/
def ratio (G : Matrix (Fin m) (Fin n) ℝ) : ℝ := sval G 1 / sval G 0

theorem sval_zero_pos {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) : 0 < sval G 0 := svdK_pos G (svdK_pos_of_ne hG)

theorem ratio_nonneg (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ ratio G := div_nonneg (sval_nonneg _ _) (sval_nonneg _ _)

theorem ratio_le_one (G : Matrix (Fin m) (Fin n) ℝ) : ratio G ≤ 1 := div_le_one_of_le₀ (sval_antitone G (Nat.zero_le 1)) (sval_nonneg _ _)

/-- The factor by which the steepest direction acts on the top singular pair of `G`. -/
def gain (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ := (dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * sval G 0 ^ (1 / ((p : ℝ) - 1)) / sval G 0

theorem gain_top {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) :
    0 < gain p G * sval G 0 ∧ gain p G * sval G 0 ≤ 1 ∧ 1 - n * ratio G ^ (1 / ((p : ℝ) - 1)) ≤ gain p G * sval G 0 := by
  have hp' : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  have hp0 : (0 : ℝ) < p := by linarith
  set α := 1 / ((p : ℝ) - 1) with hα
  have hα0 : 0 < α := by positivity
  have hs := sval_zero_pos hG
  have hN := dnorm_pos (coe_gt hp) hG
  have hsN := sval_le_dnorm (coe_gt hp) G 0
  have h1 : gain p G * sval G 0 = (sval G 0 / dnorm p G) ^ α := by
    rw [gain, div_mul_cancel₀ _ hs.ne', Real.div_rpow hs.le hN.le, ← hα]; exact (div_eq_inv_mul _ _).symm
  rw [h1]
  refine ⟨Real.rpow_pos_of_pos (div_pos hs hN) _, Real.rpow_le_one (div_pos hs hN).le ((div_le_one hN).2 hsN) hα0.le, ?_⟩
  set z := (dnorm p G / sval G 0) ^ α with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow ((one_le_div hs).2 hsN) hα0.le
  have hz2 : z ^ (p : ℝ) ≤ 1 + n * ratio G ^ α := by
    have e1 : z ^ (p : ℝ) = (dnorm p G) ^ ((p : ℝ) / (p - 1)) / sval G 0 ^ ((p : ℝ) / (p - 1)) := by
      rw [hz, ← Real.rpow_mul (div_pos hN hs).le, hα, one_div_mul_eq_div, Real.div_rpow hN.le hs.le]
    have e2 : (dnorm p G) ^ ((p : ℝ) / (p - 1)) = ∑ i : Fin n, sval G i ^ ((p : ℝ) / (p - 1)) := by
      have h3 : dnorm p G = (∑ i : Fin n, sval G i ^ ((p : ℝ) / (p - 1))) ^ (((p : ℝ) - 1) / p) := by
        rw [dnorm, ite_eq_right ENNReal.coe_ne_top]; simp only [toReal_nn]
      rw [h3, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) _), div_mul_div_cancel₀ hp0.ne', div_self hp'.ne', Real.rpow_one]
    have hq : 0 < (p : ℝ) / (p - 1) := div_pos hp0 hp'
    rw [e1, e2, div_le_iff₀ (Real.rpow_pos_of_pos hs _)]
    have hn : 0 < n := by
      by_contra h0
      have h0 : n = 0 := by omega
      subst h0; exact hG (Matrix.ext fun i j => j.elim0)
    have e3 : ∀ i : Fin n, sval G i ^ ((p : ℝ) / (p - 1)) ≤ (if (i : ℕ) = 0 then 1 else 0) * sval G 0 ^ ((p : ℝ) / (p - 1)) +
        ratio G ^ α * sval G 0 ^ ((p : ℝ) / (p - 1)) := by
      intro i
      have h4 := Real.rpow_nonneg (ratio_nonneg G) α
      have h5 := Real.rpow_pos_of_pos hs ((p : ℝ) / (p - 1))
      by_cases hi : (i : ℕ) = 0
      · rw [ite_eq_left hi, hi, one_mul]; nlinarith
      · rw [ite_eq_right hi, zero_mul, zero_add]
        have h6 : sval G i ≤ ratio G * sval G 0 := by
          rw [ratio, div_mul_cancel₀ _ hs.ne']; exact sval_antitone G (by omega)
        calc _ ≤ (ratio G * sval G 0) ^ ((p : ℝ) / (p - 1)) := Real.rpow_le_rpow (sval_nonneg _ _) h6 hq.le
          _ = ratio G ^ ((p : ℝ) / (p - 1)) * sval G 0 ^ ((p : ℝ) / (p - 1)) := Real.mul_rpow (ratio_nonneg G) hs.le
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ h5.le
            rcases (ratio_nonneg G).eq_or_lt with h7 | h7
            · rw [← h7, Real.zero_rpow hq.ne', Real.zero_rpow hα0.ne']
            · refine Real.rpow_le_rpow_of_exponent_ge h7 (ratio_le_one G) ?_
              rw [hα]; exact div_le_div_of_nonneg_right (by linarith) hp'.le
    refine (Finset.sum_le_sum fun i _ => e3 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : ∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun j _ hj => ite_eq_right (fun h => hj (Fin.ext h))) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [h8]
    exact le_of_eq (by ring)
  have hz3 : z ≤ z ^ (p : ℝ) := by
    conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  have hz4 : (sval G 0 / dnorm p G) ^ α = z⁻¹ := by rw [hz, ← Real.inv_rpow (div_pos hN hs).le, inv_div]
  rw [hz4]
  have hz0 : 0 < z := by linarith
  have h9 : 1 - z⁻¹ ≤ z - 1 := by
    have : 0 ≤ (z - 1) ^ 2 / z := by positivity
    have h10 : (z - 1) ^ 2 / z = (z - 1) - (1 - z⁻¹) := by field_simp
    linarith
  linarith

/-- The size of the part of `J(G)` outside the top singular pair, relative to the linear map `gain * G`. -/
def defect (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ := max (ratio G ^ (1 / ((p : ℝ) - 1))) (ratio G)

theorem defect_nonneg (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ defect p G := (ratio_nonneg G).trans (le_max_right _ _)

/-- The singular values of `J(G)`. -/
def dval (p : ℝ≥0) (G : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ := (dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * sval G i ^ (1 / ((p : ℝ) - 1))

theorem sdir_dval {p : ℝ≥0} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) : sdir p G = dec (svdU G) (fun i => dval p G i) (svdV G) := by
  rw [sdir_eq hp, sfun, ← dec_smul]; rfl

theorem dval_zero {p : ℝ≥0} {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) : dval p G 0 = gain p G * sval G 0 := by
  rw [gain, div_mul_cancel₀ _ (sval_zero_pos hG).ne']; rfl

theorem dval_nonneg {p : ℝ≥0} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : 0 ≤ dval p G i :=
  mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg (dnorm_nonneg _ _) _)) (Real.rpow_nonneg (sval_nonneg _ _) _)

theorem dval_eq {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) (i : ℕ) :
    dval p G i = (gain p G * sval G 0) * (sval G i / sval G 0) ^ (1 / ((p : ℝ) - 1)) := by
  have hs := sval_zero_pos hG
  rw [gain, div_mul_cancel₀ _ hs.ne', Real.div_rpow (sval_nonneg _ _) hs.le, mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne', dval]

theorem dval_small {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) {i : ℕ} (hi : i ≠ 0) :
    dval p G i ≤ ratio G ^ (1 / ((p : ℝ) - 1)) := by
  have hs := sval_zero_pos hG
  have hp' : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  rw [dval_eq hp hG]
  have h1 : (sval G i / sval G 0) ^ (1 / ((p : ℝ) - 1)) ≤ ratio G ^ (1 / ((p : ℝ) - 1)) :=
    Real.rpow_le_rpow (div_nonneg (sval_nonneg _ _) hs.le) (div_le_div_of_nonneg_right (sval_antitone G (by omega)) hs.le) (by positivity)
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (div_nonneg (sval_nonneg _ _) hs.le) _) (gain_top hp hG).2.1).trans h1

theorem dval_defect {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) {i : ℕ} (hi : i ≠ 0) :
    |dval p G i - gain p G * sval G i| ≤ defect p G := by
  have hs := sval_zero_pos hG
  have h1 : gain p G * sval G i = (gain p G * sval G 0) * (sval G i / sval G 0) := by field_simp
  have h2 : gain p G * sval G i ≤ ratio G := by
    rw [h1]
    exact (mul_le_of_le_one_left (div_nonneg (sval_nonneg _ _) hs.le) (gain_top hp hG).2.1).trans
      (div_le_div_of_nonneg_right (sval_antitone G (by omega)) hs.le)
  have h3 : 0 ≤ gain p G * sval G i := by rw [h1]; exact mul_nonneg (gain_top hp hG).1.le (div_nonneg (sval_nonneg _ _) hs.le)
  have h4 := dval_small hp hG hi
  have h5 := dval_nonneg hp G i
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (by linarith) (h4.trans (le_max_left _ _))
  · exact le_trans (by linarith) (h2.trans (le_max_right _ _))

variable {G : Matrix (Fin m) (Fin n) ℝ} {a : Matrix (Fin m) (Fin 1) ℝ} {b : Matrix (Fin n) (Fin 1) ℝ} {σ : ℝ}

/-- The two residuals of an approximate singular pair, relative to its value. -/
def resid (G : Matrix (Fin m) (Fin n) ℝ) (a : Matrix (Fin m) (Fin 1) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ) (σ : ℝ) : ℝ :=
  (nF (G * b - σ • a) + nF (Gᵀ * a - σ • b)) / σ

theorem resid_nonneg (hσ : 0 < σ) : 0 ≤ resid G a b σ := div_nonneg (add_nonneg (nF_nonneg _) (nF_nonneg _)) hσ.le

theorem small_coordinates' (hσ : 0 < σ) (h1 : sval G 1 ≤ σ / 2) (i : Fin (svdK G)) (hi : (i : ℕ) ≠ 0) :
    |((svdU G)ᵀ * a) i 0| ≤ 2 * n * resid G a b σ ∧ |((svdV G)ᵀ * b) i 0| ≤ 2 * n * resid G a b σ := by
  have h2 := small_coordinates (svdU_orth G) (svdV_orth G) (s := fun i : Fin (svdK G) => sval G i) (fun i => sval_nonneg _ _) (a := a) (b := b) hσ
    (i := i) ((sval_antitone G (show 1 ≤ (i : ℕ) by omega)).trans h1)
  rw [svd_eq] at h2
  have h3 : (svdK G : ℝ) ≤ n := by exact_mod_cast svdK_le G
  have h4 : 2 * (svdK G : ℝ) * resid G a b σ ≤ 2 * n * resid G a b σ := mul_le_mul_of_nonneg_right (by linarith) (resid_nonneg hσ)
  exact ⟨h2.1.trans h4, h2.2.trans h4⟩

/-- On an approximate top singular pair the steepest direction acts almost like a multiple of `G`. -/
theorem sdir_apply {p : ℝ≥0} (hp : 1 < p) (hG : G ≠ 0) (hσ : 0 < σ) (h1 : sval G 1 ≤ σ / 2) :
    nF (sdir p G * b - gain p G • (G * b)) ≤ 2 * n ^ 3 * (defect p G * resid G a b σ) ∧
    nF ((sdir p G)ᵀ * a - gain p G • (Gᵀ * a)) ≤ 2 * n ^ 3 * (defect p G * resid G a b σ) := by
  have h3 : (svdK G : ℝ) ≤ n := by exact_mod_cast svdK_le G
  have hω := defect_nonneg p G
  have hR := resid_nonneg (G := G) (a := a) (b := b) hσ
  have hξ : 0 ≤ 2 * n * resid G a b σ := by positivity
  set d : Fin (svdK G) → ℝ := fun i => dval p G i - gain p G * sval G i with hd
  have h4 : sdir p G - gain p G • G = dec (svdU G) d (svdV G) := by
    have h5 : gain p G • G = dec (svdU G) (fun i => gain p G * sval G i) (svdV G) := by rw [dec_smul, svd_eq]
    rw [sdir_dval hp, h5, sub_eq_iff_eq_add, ← dec_add]
    congr 1; funext i; simp only [hd]; ring
  have h5 : ∀ i : Fin (svdK G), d i = 0 ∨ |d i| ≤ defect p G ∧ (i : ℕ) ≠ 0 := fun i => by
    by_cases hi : (i : ℕ) = 0
    · left; simp only [hd, hi, dval_zero hG, sub_self]
    · exact Or.inr ⟨dval_defect hp hG hi, hi⟩
  have h6 : (svdK G : ℝ) * (svdK G * (defect p G * (2 * n * resid G a b σ))) ≤ 2 * n ^ 3 * (defect p G * resid G a b σ) := by
    calc _ ≤ (n : ℝ) * (n * (defect p G * (2 * n * resid G a b σ))) := by gcongr
      _ = _ := by ring
  constructor
  · rw [← Matrix.smul_mul, ← Matrix.sub_mul, h4]
    refine (dec_mul_small (svdU_orth G) hω hξ fun i => ?_).trans h6
    exact (h5 i).imp_right fun h7 => ⟨h7.1, (small_coordinates' hσ h1 i h7.2).2⟩
  · rw [← Matrix.smul_mul, ← Matrix.sub_mul, ← Matrix.transpose_smul, ← Matrix.transpose_sub, h4, dec_transpose]
    refine (dec_mul_small (svdV_orth G) hω hξ fun i => ?_).trans h6
    exact (h5 i).imp_right fun h7 => ⟨h7.1, (small_coordinates' hσ h1 i h7.2).1⟩

theorem perp_bound {A : Matrix (Fin m) (Fin k) ℝ} (hA : Aᵀ * A = 1) {a r : Matrix (Fin m) (Fin 1) ℝ} (hσ : 0 < σ)
    (h : A * (Aᵀ * (σ • a + r)) = σ • a + r) : nF (a - A * (Aᵀ * a)) ≤ (1 + k ^ 2) * (nF r / σ) := by
  have h1 : σ • (a - A * (Aᵀ * a)) = A * (Aᵀ * r) - r := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul] at h
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, ← h]; abel
  have h2 : nF (σ • (a - A * (Aᵀ * a))) ≤ (1 + k ^ 2) * nF r := by
    rw [h1]
    refine (nF_sub _ _).trans ?_
    have h3 := nF_orth_le hA
    have h4 : nF (A * (Aᵀ * r)) ≤ k * (k * nF r) := (nF_mul _ _).trans (mul_le_mul h3 ((nF_mul _ _).trans
      (mul_le_mul_of_nonneg_right (by rw [nF_transpose]; exact h3) (nF_nonneg _))) (nF_nonneg _) k.cast_nonneg)
    nlinarith
  rw [nF_smul, abs_of_pos hσ] at h2
  rw [← mul_div_assoc, le_div_iff₀ hσ]; linarith

theorem frob_perp {A : Matrix (Fin m) (Fin k) ℝ} (hA : Aᵀ * A = 1) (a : Matrix (Fin m) (Fin 1) ℝ) :
    nF (a - A * (Aᵀ * a)) ^ 2 = frob a a - frob (Aᵀ * a) (Aᵀ * a) := by
  have h1 : frob a (A * (Aᵀ * a)) = frob (Aᵀ * a) (Aᵀ * a) := frob_mul_left _ _ _
  have h2 : frob (A * (Aᵀ * a)) (A * (Aᵀ * a)) = frob (Aᵀ * a) (Aᵀ * a) := by
    rw [frob_mul_left, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  rw [nF_sq, frob_sub_self, h1, h2]; ring

theorem frob_col (x : Matrix (Fin m) (Fin 1) ℝ) : frob x x = ∑ i, x i 0 ^ 2 := by
  rw [frob_eq_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_one, sq]

theorem proj_dec {A : Matrix (Fin m) (Fin k) ℝ} (hA : Aᵀ * A = 1) (s : Fin k → ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    A * (Aᵀ * dec A s B) = dec A s B := by
  rw [dec, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, Matrix.mul_assoc]

theorem outer_split {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (j : Fin k → ℝ) (a : Matrix (Fin m) (Fin 1) ℝ)
    (b : Matrix (Fin n) (Fin 1) ℝ) (y x : Matrix (Fin k) (Fin 1) ℝ) :
    dec A j B - a * bᵀ = A * (Matrix.diagonal j - y * xᵀ) * Bᵀ - ((a - A * y) * bᵀ + A * y * (b - B * x)ᵀ) := by
  rw [dec, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- A unit vector whose other coordinates are small has a top coordinate close to `±1`. -/
theorem top_coordinate {z : Matrix (Fin k) (Fin 1) ℝ} {e N R : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hk : (k : ℝ) ≤ N) (i₀ : Fin k) (he : 0 ≤ e)
    (h2 : e ^ 2 = 1 - ∑ i, z i 0 ^ 2) (h3 : e ≤ (1 + N ^ 2) * R) (h4 : ∀ i, |z i 0| ≤ N) (h5 : ∀ i, i ≠ i₀ → |z i 0| ≤ 2 * N * R) :
    0 ≤ 1 - z i₀ 0 ^ 2 ∧ 1 - z i₀ 0 ^ 2 ≤ (2 * N ^ 3 + N ^ 2 + 1) * R := by
  have h6 : z i₀ 0 ^ 2 + ∑ i ∈ Finset.univ.erase i₀, z i 0 ^ 2 = ∑ i, z i 0 ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun i => z i 0 ^ 2) (Finset.mem_univ i₀)
  have h7 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, z i 0 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h8 : ∑ i ∈ Finset.univ.erase i₀, z i 0 ^ 2 ≤ 2 * N ^ 3 * R := by
    calc _ ≤ ∑ i ∈ Finset.univ.erase i₀, N * (2 * N * R) := Finset.sum_le_sum fun i hi => by
          rw [← sq_abs, sq]; exact mul_le_mul (h4 i) (h5 i (Finset.ne_of_mem_erase hi)) (abs_nonneg _) hN
      _ = ((Finset.univ.erase i₀).card : ℝ) * (N * (2 * N * R)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (N * (2 * N * R)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans ?_ hk
        exact_mod_cast (Finset.card_erase_le).trans_eq (by simp)
      _ = _ := by ring
  have h9 : e ≤ 1 := by
    have h10 := Finset.sum_nonneg fun (i : Fin k) (_ : i ∈ Finset.univ) => sq_nonneg (z i 0)
    nlinarith
  have h10 : e ^ 2 ≤ (1 + N ^ 2) * R := by nlinarith
  constructor
  · nlinarith [sq_nonneg e]
  · nlinarith

theorem top_product {x y N R : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hx : |x| ≤ N) (hy : |y| ≤ N) (hxy : |x - y| ≤ N * R)
    (hx0 : 0 ≤ 1 - x ^ 2) (hx1 : 1 - x ^ 2 ≤ (2 * N ^ 3 + N ^ 2 + 1) * R) (hy0 : 0 ≤ 1 - y ^ 2)
    (hy1 : 1 - y ^ 2 ≤ (2 * N ^ 3 + N ^ 2 + 1) * R) : |1 - y * x| ≤ (2 * N ^ 3 + 2 * N ^ 2 + 1) * R := by
  have c1 : 1 - y * x = ((x - y) ^ 2 + (1 - x ^ 2) + (1 - y ^ 2)) / 2 := by ring
  have c2 : (x - y) ^ 2 ≤ 2 * N * (N * R) := by
    rw [← sq_abs, sq]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hxy (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by rw [c1]; positivity), c1]
  nlinarith

theorem core_entry {d : Fin k → ℝ} {y x : Matrix (Fin k) (Fin 1) ℝ} {N R τ : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (i₀ : Fin k)
    (h1 : |1 - y i₀ 0 * x i₀ 0| ≤ (2 * N ^ 3 + 2 * N ^ 2 + 1) * R) (hd0 : |1 - d i₀| ≤ N * τ) (hd : ∀ i, i ≠ i₀ → |d i| ≤ τ)
    (hy : ∀ i, |y i 0| ≤ N) (hx : ∀ i, |x i 0| ≤ N) (hy' : ∀ i, i ≠ i₀ → |y i 0| ≤ 2 * N * R) (hx' : ∀ i, i ≠ i₀ → |x i 0| ≤ 2 * N * R) (i j : Fin k) :
    |(Matrix.diagonal d - y * xᵀ) i j| ≤ (N + 1) * τ + (2 * N ^ 3 + 2 * N ^ 2 + 1) * R := by
  have e1 : (Matrix.diagonal d - y * xᵀ) i j = Matrix.diagonal d i j - y i 0 * x j 0 := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  rw [e1]
  by_cases hij : i = i₀ ∧ j = i₀
  · rw [hij.1, hij.2, Matrix.diagonal_apply_eq]
    have e3 : d i₀ - y i₀ 0 * x i₀ 0 = -(1 - d i₀) + (1 - y i₀ 0 * x i₀ 0) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_neg]; linarith
  · have e4 : |y i 0 * x j 0| ≤ 2 * N ^ 2 * R := by
      rw [abs_mul]
      by_cases hi : i = i₀
      · calc _ ≤ N * (2 * N * R) := mul_le_mul (hy i) (hx' j fun h => hij ⟨hi, h⟩) (abs_nonneg _) hN
          _ = _ := by ring
      · calc _ ≤ (2 * N * R) * N := mul_le_mul (hy' i hi) (hx j) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    have e5 : |Matrix.diagonal d i j| ≤ τ := by
      by_cases h2 : i = j
      · subst h2
        rw [Matrix.diagonal_apply_eq]; exact hd i fun h => hij ⟨h, h⟩
      · rw [Matrix.diagonal_apply_ne _ h2, abs_zero]; exact hτ
    refine (abs_sub _ _).trans ((add_le_add e5 e4).trans ?_)
    nlinarith [mul_nonneg hN hτ, mul_nonneg (pow_nonneg hN 3) hR]

theorem near_final {N τ R : ℝ} (hn : 0 ≤ N) (hτ : 0 ≤ τ) (hR : 0 ≤ R) :
    N * (N * (N * ((N + 1) * τ + (2 * N ^ 3 + 2 * N ^ 2 + 1) * R))) * N + ((1 + N ^ 2) * R + N * N * ((1 + N ^ 2) * R)) ≤
      20 * (N + 1) ^ 7 * (τ + R) := by
  have hN1 : 1 ≤ N + 1 := by linarith
  have hpow : ∀ i ≤ 7, N ^ i ≤ (N + 1) ^ 7 := fun i hi => (pow_le_pow_left₀ hn (by linarith) i).trans (pow_le_pow_right₀ hN1 hi)
  have hc1 : N * (N * (N * ((N + 1) * τ + (2 * N ^ 3 + 2 * N ^ 2 + 1) * R))) * N + ((1 + N ^ 2) * R + N * N * ((1 + N ^ 2) * R)) =
      (N ^ 5 + N ^ 4) * τ + (2 * N ^ 7 + 2 * N ^ 6 + N ^ 4 + 1 + N ^ 2 + N ^ 2 + N ^ 4) * R := by ring
  have q := hpow 0 (by norm_num)
  rw [pow_zero] at q
  rw [hc1, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hτ) (mul_le_mul_of_nonneg_right ?_ hR)
  · linarith [hpow 5 (by norm_num), hpow 4 (by norm_num)]
  · linarith [hpow 7 le_rfl, hpow 6 (by norm_num), hpow 4 (by norm_num), hpow 2 (by norm_num)]

/-- The norm bound behind `sdir_near`, for a general pair of orthonormal frames. -/
theorem outer_near {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hk : k ≤ n)
    {a : Matrix (Fin m) (Fin 1) ℝ} {b : Matrix (Fin n) (Fin 1) ℝ} (ha : nF a = 1) (hb : nF b = 1) {d : Fin k → ℝ} {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 ≤ τ)
    (i₀ : Fin k) (ha1 : nF (a - A * (Aᵀ * a)) ≤ (1 + n ^ 2) * R) (hb1 : nF (b - B * (Bᵀ * b)) ≤ (1 + n ^ 2) * R)
    (hd0 : |1 - d i₀| ≤ n * τ) (hd : ∀ i, i ≠ i₀ → |d i| ≤ τ) (hxy : |(Bᵀ * b) i₀ 0 - (Aᵀ * a) i₀ 0| ≤ n * R)
    (hy' : ∀ i, i ≠ i₀ → |(Aᵀ * a) i 0| ≤ 2 * n * R) (hx' : ∀ i, i ≠ i₀ → |(Bᵀ * b) i 0| ≤ 2 * n * R) :
    nF (dec A d B - a * bᵀ) ≤ 20 * (n + 1) ^ 7 * (τ + R) := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hAn : nF A ≤ n := (nF_orth_le hA).trans hk'
  have hBn : nF B ≤ n := (nF_orth_le hB).trans hk'
  have hyn : nF (Aᵀ * a) ≤ n := (nF_mul _ _).trans (by rw [nF_transpose, ha, mul_one]; exact hAn)
  have hxn : nF (Bᵀ * b) ≤ n := (nF_mul _ _).trans (by rw [nF_transpose, hb, mul_one]; exact hBn)
  have hfa : nF (a - A * (Aᵀ * a)) ^ 2 = 1 - ∑ i, (Aᵀ * a) i 0 ^ 2 := by rw [frob_perp hA a, ← nF_sq, ha, frob_col, one_pow]
  have hfb : nF (b - B * (Bᵀ * b)) ^ 2 = 1 - ∑ i, (Bᵀ * b) i 0 ^ 2 := by rw [frob_perp hB b, ← nF_sq, hb, frob_col, one_pow]
  have hyi : ∀ i, |(Aᵀ * a) i 0| ≤ n := fun i => (abs_entry_le_nF _ _ _).trans hyn
  have hxi : ∀ i, |(Bᵀ * b) i 0| ≤ n := fun i => (abs_entry_le_nF _ _ _).trans hxn
  obtain ⟨hy0, hy1⟩ := top_coordinate hn0 hR hk' i₀ (nF_nonneg _) hfa ha1 hyi hy'
  obtain ⟨hx0, hx1⟩ := top_coordinate hn0 hR hk' i₀ (nF_nonneg _) hfb hb1 hxi hx'
  have hD := core_entry hn0 hR hτ i₀ (top_product hn0 hR (hxi i₀) (hyi i₀) hxy hx0 hx1 hy0 hy1) hd0 hd hyi hxi hy' hx'
  set E := ((n : ℝ) + 1) * τ + (2 * n ^ 3 + 2 * n ^ 2 + 1) * R with hE
  have hE0 : 0 ≤ E := by positivity
  have hD' : nF (Matrix.diagonal d - (Aᵀ * a) * (Bᵀ * b)ᵀ) ≤ n * (n * E) := by
    refine (nF_le_sum _).trans ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hD i j).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul hk' (mul_le_mul_of_nonneg_right hk' hE0) (by positivity) hn0
  rw [outer_split d a b (Aᵀ * a) (Bᵀ * b)]
  have t1 : nF (A * (Matrix.diagonal d - (Aᵀ * a) * (Bᵀ * b)ᵀ) * Bᵀ) ≤ n * (n * (n * E)) * n :=
    (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul hAn hD' (nF_nonneg _) hn0)) (by rw [nF_transpose]; exact hBn) (nF_nonneg _) (by positivity))
  have t2 : nF ((a - A * (Aᵀ * a)) * bᵀ) ≤ (1 + n ^ 2) * R := (nF_mul _ _).trans (by rw [nF_transpose, hb, mul_one]; exact ha1)
  have t3 : nF (A * (Aᵀ * a) * (b - B * (Bᵀ * b))ᵀ) ≤ n * n * ((1 + n ^ 2) * R) := (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans
    (mul_le_mul hAn hyn (nF_nonneg _) hn0)) (by rw [nF_transpose]; exact hb1) (nF_nonneg _) (by positivity))
  exact (nF_sub _ _).trans ((add_le_add t1 ((nF_add _ _).trans (add_le_add t2 t3))).trans (near_final hn0 hτ hR))

/-- The coordinates of an approximate top pair along the top singular pair almost agree. -/
theorem top_close {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hk : k ≤ n) {s : Fin k → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hσ : 0 < σ) (i : Fin k) : |(Bᵀ * b) i 0 - (Aᵀ * a) i 0| ≤ n * resid (dec A s B) a b σ := by
  obtain ⟨c1, c2⟩ := pair_coordinates hA hB s a b σ i
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  set x := (Bᵀ * b) i 0
  set y := (Aᵀ * a) i 0
  have c3 : |(s i + σ) * (x - y)| ≤ n * (nF (dec A s B * b - σ • a) + nF ((dec A s B)ᵀ * a - σ • b)) := by
    have : (s i + σ) * (x - y) = (s i * x - σ * y) - (s i * y - σ * x) := by ring
    rw [this]
    refine (abs_sub _ _).trans ((add_le_add c1 c2).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right hk' (add_nonneg (nF_nonneg _) (nF_nonneg _))
  rw [abs_mul, abs_of_pos (by linarith [hs i])] at c3
  have c4 : σ * |x - y| ≤ n * (nF (dec A s B * b - σ • a) + nF ((dec A s B)ᵀ * a - σ • b)) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hs i]) (abs_nonneg _)) c3
  rw [resid, ← mul_div_assoc, le_div_iff₀ hσ, mul_comm]; exact c4

theorem perp_resid {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hk : k ≤ n) {s : Fin k → ℝ}
    (hσ : 0 < σ) : nF (a - A * (Aᵀ * a)) ≤ (1 + n ^ 2) * resid (dec A s B) a b σ ∧ nF (b - B * (Bᵀ * b)) ≤ (1 + n ^ 2) * resid (dec A s B) a b σ := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hr1 : nF (dec A s B * b - σ • a) / σ ≤ resid (dec A s B) a b σ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (nF_nonneg _)) hσ.le
  have hr2 : nF ((dec A s B)ᵀ * a - σ • b) / σ ≤ resid (dec A s B) a b σ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (nF_nonneg _)) hσ.le
  constructor
  · refine (perp_bound hA hσ (a := a) (r := dec A s B * b - σ • a) ?_).trans ?_
    · rw [add_sub_cancel, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc, proj_dec hA]
    · exact mul_le_mul (by gcongr) hr1 (div_nonneg (nF_nonneg _) hσ.le) (by positivity)
  · refine (perp_bound hB hσ (a := b) (r := (dec A s B)ᵀ * a - σ • b) ?_).trans ?_
    · rw [add_sub_cancel, dec_transpose, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc, proj_dec hB]
    · exact mul_le_mul (by gcongr) hr2 (div_nonneg (nF_nonneg _) hσ.le) (by positivity)

/-- The steepest direction is close to the product of an approximate top singular pair. -/
theorem sdir_near {p : ℝ≥0} (hp : 1 < p) (hG : G ≠ 0) (hσ : 0 < σ) (h1 : sval G 1 ≤ σ / 2) (ha : nF a = 1) (hb : nF b = 1) :
    nF (sdir p G - a * bᵀ) ≤ 20 * (n + 1) ^ 7 * (ratio G ^ (1 / ((p : ℝ) - 1)) + resid G a b σ) := by
  obtain ⟨-, hg1, hg2⟩ := gain_top hp hG
  have hsm := fun i hi => small_coordinates' (a := a) (b := b) hσ h1 i hi
  have hpr := perp_resid (a := a) (b := b) (svdU_orth G) (svdV_orth G) (svdK_le G) (s := fun i : Fin (svdK G) => sval G i) hσ
  have htc := top_close (a := a) (b := b) (svdU_orth G) (svdV_orth G) (svdK_le G) (s := fun i : Fin (svdK G) => sval G i) (fun i => sval_nonneg _ _) hσ
    ⟨0, svdK_pos_of_ne hG⟩
  rw [svd_eq] at hpr htc
  have hne : ∀ i : Fin (svdK G), i ≠ ⟨0, svdK_pos_of_ne hG⟩ → (i : ℕ) ≠ 0 := fun i hi h0 => hi (Fin.ext h0)
  rw [sdir_dval hp]
  refine outer_near (svdU_orth G) (svdV_orth G) (svdK_le G) ha hb (resid_nonneg hσ) (Real.rpow_nonneg (ratio_nonneg G) _) ⟨0, svdK_pos_of_ne hG⟩
    hpr.1 hpr.2 ?_ (fun i hi => ?_) htc (fun i hi => (hsm i (hne i hi)).1) fun i hi => (hsm i (hne i hi)).2
  · simp only [dval_zero hG]
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (dval_nonneg hp G _)]; exact dval_small hp hG (hne i hi)

end SchattenSteepestFlowDeepLinearNetworksEscapes
