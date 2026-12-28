/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapSize
public import SchattenSteepestFlowDeepLinearNetworksEscapes.GradientIneq
public import SchattenSteepestFlowDeepLinearNetworksEscapes.EarlyNegative

/-!
# The second symmetric function of `Mᵀ P`

For matrices `R` and `P` of the same size `e2 R P` is the second elementary symmetric function of the eigenvalues
of `Rᵀ P`. For a target `M` of rank two and the product `P` of the layers it is `s₁ s₂ det P` in the coordinates of
the written proof, the number `S` of the proof of Proposition 7.5. It has the same value for the gradient and the
weights of every layer; its derivative is a sum over the layers. For `L ≥ 1`, `s₁ s₂ |e2 M P| ^ (L - 1)` is at most
the product over the layers of the two largest singular values of each gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-- The second elementary symmetric function of the eigenvalues of `Rᵀ P`. -/
def e2 {m n : ℕ} (R P : Matrix (Fin m) (Fin n) ℝ) : ℝ := (frob R P ^ 2 - frob (R * Pᵀ * R) P) / 2

/-- The derivative of `e2 R` at `P` in the direction `J`. -/
def e2T {m n : ℕ} (R P J : Matrix (Fin m) (Fin n) ℝ) : ℝ := frob R P * frob R J - frob (R * Pᵀ * R) J

section Two
variable {m n k : ℕ}

theorem e2_smul (c : ℝ) (R P : Matrix (Fin m) (Fin n) ℝ) : e2 R (c • P) = c ^ 2 * e2 R P := by
  rw [e2, e2, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, frob_smul_left, frob_smul_right, frob_smul_right]; ring

theorem e2T_smul (c d : ℝ) (R P J : Matrix (Fin m) (Fin n) ℝ) : e2T (c • R) (d • P) J = c ^ 2 * d * e2T R P J := by
  simp only [e2T, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, frob_smul_left, frob_smul_right]; ring

theorem frob_dec_left (A : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) (B : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    frob (dec A s B) P = ∑ i, s i * (Aᵀ * P * B) i i := by
  have h1 : frob (dec A s B) P = (Matrix.diagonal s * (Aᵀ * P * B)).trace := by
    rw [frob, dec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.diagonal_mul]

theorem frob_dec_quad (A : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) (B : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    frob (dec A s B * Pᵀ * dec A s B) P = ∑ i, s i * ∑ j, (Aᵀ * P * B) j i * (s j * (Aᵀ * P * B) i j) := by
  have h1 : dec A s B * Pᵀ * dec A s B = dec A s ((dec A s B)ᵀ * (P * B)) := by
    simp only [dec, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.diagonal_transpose]
  rw [h1, frob_dec_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Aᵀ * P * ((dec A s B)ᵀ * (P * B)) = (Aᵀ * P * B) * (Matrix.diagonal s * (Aᵀ * P * B)) := by
    simp only [dec, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.diagonal_transpose]
  rw [h2, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.diagonal_mul]; ring

theorem e2_dec (A : Matrix (Fin m) (Fin 2) ℝ) (s : Fin 2 → ℝ) (B : Matrix (Fin n) (Fin 2) ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    e2 (dec A s B) P = s 0 * s 1 * (Aᵀ * P * B).det := by
  rw [e2, frob_dec_left, frob_dec_quad, Matrix.det_fin_two]
  simp only [Fin.sum_univ_two]
  ring

theorem e2_dec_one (A : Matrix (Fin m) (Fin 1) ℝ) (s : Fin 1 → ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    e2 (dec A s B) P = 0 := by
  rw [e2, frob_dec_left, frob_dec_quad]
  simp only [Fin.sum_univ_one]
  ring

theorem dec_quad_apply {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (s j : Fin k → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) : frob (dec A s B * Pᵀ * dec A s B) (dec A j B) = ∑ i, j i * (s i ^ 2 * (Aᵀ * P * B) i i) := by
  rw [frob_comm, frob_dec_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Aᵀ * (dec A s B * Pᵀ * dec A s B) * B = Matrix.diagonal s * (Aᵀ * P * B)ᵀ * Matrix.diagonal s := by
    calc _ = (Aᵀ * A) * Matrix.diagonal s * Bᵀ * Pᵀ * A * Matrix.diagonal s * (Bᵀ * B) := by simp only [dec, Matrix.mul_assoc]
      _ = _ := by rw [hA, hB, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]; ring

theorem e2T_dec {A : Matrix (Fin m) (Fin 2) ℝ} {B : Matrix (Fin n) (Fin 2) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (s j : Fin 2 → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) : e2T (dec A s B) P (dec A j B) = s 0 * s 1 * ((Aᵀ * P * B) 0 0 * j 1 + (Aᵀ * P * B) 1 1 * j 0) := by
  rw [e2T, frob_dec_left, frob_dec_same hA hB, dec_quad_apply hA hB]
  simp only [Fin.sum_univ_two]
  ring

theorem e2T_dec_one {A : Matrix (Fin m) (Fin 1) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (s j : Fin 1 → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) : e2T (dec A s B) P (dec A j B) = 0 := by
  rw [e2T, frob_dec_left, frob_dec_same hA hB, dec_quad_apply hA hB]
  simp only [Fin.sum_univ_one]
  ring

/-- The formula for the contribution of one layer, in the singular vectors of its gradient, for a gradient of rank
one or two. -/
theorem layer_formula (hk0 : 0 < k) (hk : k ≤ 2) {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    {s d : ℕ → ℝ} (hs : k ≤ 1 → s 1 = 0) (P : Matrix (Fin m) (Fin n) ℝ) {N β₀ : ℝ} (hN : nF (Aᵀ * P * B) ≤ N) (hN0 : 0 ≤ N) (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ i j : Fin k, (i : ℕ) = 0 → (j : ℕ) = 1 → |(Aᵀ * P * B) i j| ≤ β₀ ∨ |(Aᵀ * P * B) j i| ≤ β₀) :
    ∃ a w β : ℝ, frob (dec A (fun i => s i) B) P = s 0 * a + s 1 * w ∧ |w| ≤ N ∧ |β| ≤ N * β₀ ∧
      a * e2T (dec A (fun i => s i) B) P (dec A (fun i => d i) B) = s 0 * s 1 * d 1 * a ^ 2 + d 0 * (e2 (dec A (fun i => s i) B) P + s 0 * s 1 * β) := by
  have hX := fun i j => (abs_entry_le_nF (Aᵀ * P * B) i j).trans hN
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · refine ⟨(Aᵀ * P * B) 0 0, 0, 0, ?_, by rwa [abs_zero], by rw [abs_zero]; positivity, ?_⟩
    · rw [frob_dec_left]; simp
    · rw [e2T_dec_one hA hB, e2_dec_one, hs le_rfl]; ring
  · refine ⟨(Aᵀ * P * B) 0 0, (Aᵀ * P * B) 1 1, (Aᵀ * P * B) 0 1 * (Aᵀ * P * B) 1 0, ?_, hX 1 1, ?_, ?_⟩
    · rw [frob_dec_left, Fin.sum_univ_two]; rfl
    · rw [abs_mul]
      rcases hβ 0 1 rfl rfl with h1 | h1
      · rw [mul_comm]; exact mul_le_mul (hX 1 0) h1 (abs_nonneg _) hN0
      · exact mul_le_mul (hX 0 1) h1 (abs_nonneg _) hN0
    · rw [e2T_dec hA hB, e2_dec, Matrix.det_fin_two]
      simp only [Fin.val_zero, Fin.val_one]
      ring

/-- An off-diagonal entry in the frames is small when the image of the unit column `x` is nearly orthogonal to the
second column of the first frame. -/
theorem corner_small {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hk : k ≤ 2)
    {P : Matrix (Fin m) (Fin n) ℝ} (hP : nF P ≤ 2) {x : Col n} (hx : nF x = 1) {r : ℝ} (hr : r ≤ 1 / 4) {i j : Fin k} (hi : (i : ℕ) = 0) (hj : (j : ℕ) = 1)
    (h1 : |(Bᵀ * x) j 0| ≤ r) (h2 : nF (x - B * (Bᵀ * x)) ≤ r) (h3 : |(Aᵀ * (P * x)) j 0| ≤ r) : |(Aᵀ * P * B) j i| ≤ 26 * r := by
  obtain rfl : k = 2 := by have := j.2; omega
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = 1 := Fin.ext hj
  have hAn : nF Aᵀ ≤ 2 := by rw [nF_transpose]; exact_mod_cast nF_orth_le hA
  have hBn : nF B ≤ 2 := by exact_mod_cast nF_orth_le hB
  have hAP : nF (Aᵀ * P) ≤ 4 := (nF_mul _ _).trans (by nlinarith [nF_nonneg Aᵀ, nF_nonneg P])
  have hX : nF (Aᵀ * P * B) ≤ 8 := (nF_mul _ _).trans (by nlinarith [nF_nonneg (Aᵀ * P), nF_nonneg B])
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h1
  have e1 : (Aᵀ * (P * x)) 1 0 = (Aᵀ * P * B) 1 0 * (Bᵀ * x) 0 0 + (Aᵀ * P * B) 1 1 * (Bᵀ * x) 1 0 + ((Aᵀ * P) * (x - B * (Bᵀ * x))) 1 0 := by
    have e2 : Aᵀ * (P * x) = (Aᵀ * P * B) * (Bᵀ * x) + (Aᵀ * P) * (x - B * (Bᵀ * x)) := by
      rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
    conv_lhs => rw [e2]
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : |((Aᵀ * P) * (x - B * (Bᵀ * x))) 1 0| ≤ 4 * r := (abs_entry_le_nF _ _ _).trans ((nF_mul _ _).trans (mul_le_mul hAP h2 (nF_nonneg _) (by norm_num)))
  have e4 : |(Aᵀ * P * B) 1 1 * (Bᵀ * x) 1 0| ≤ 8 * r := by
    rw [abs_mul]; exact mul_le_mul ((abs_entry_le_nF _ _ _).trans hX) h1 (abs_nonneg _) (by norm_num)
  have e5 := frob_perp hB x
  rw [frob_self_one hx, frob_col, Fin.sum_univ_two] at e5
  have e6 : 1 / 2 ≤ |(Bᵀ * x) 0 0| := by
    by_contra hc
    have hc' := not_le.1 hc
    have e7 := sq_abs ((Bᵀ * x) 0 0)
    have e8 := sq_abs ((Bᵀ * x) 1 0)
    nlinarith [abs_nonneg ((Bᵀ * x) 0 0), abs_nonneg ((Bᵀ * x) 1 0), nF_nonneg (x - B * (Bᵀ * x))]
  have e7 : |(Aᵀ * P * B) 1 0 * (Bᵀ * x) 0 0| ≤ 13 * r := by
    have : (Aᵀ * P * B) 1 0 * (Bᵀ * x) 0 0 = (Aᵀ * (P * x)) 1 0 - (Aᵀ * P * B) 1 1 * (Bᵀ * x) 1 0 - ((Aᵀ * P) * (x - B * (Bᵀ * x))) 1 0 := by rw [e1]; ring
    rw [this]
    have f1 := abs_sub ((Aᵀ * (P * x)) 1 0 - (Aᵀ * P * B) 1 1 * (Bᵀ * x) 1 0) (((Aᵀ * P) * (x - B * (Bᵀ * x))) 1 0)
    have f2 := abs_sub ((Aᵀ * (P * x)) 1 0) ((Aᵀ * P * B) 1 1 * (Bᵀ * x) 1 0)
    linarith
  rw [abs_mul] at e7
  nlinarith [abs_nonneg ((Aᵀ * P * B) 1 0)]

end Two

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}

/-- The second symmetric function does not depend on the layer at which it is computed. -/
theorem e2_grad (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Z : Layers h) (l : Fin L) : e2 (grad M Z l) (lay Z l) = e2 M (net Z) := by
  rw [e2, e2, frob_grad_lay]
  congr 2
  have h1 : net Z = suf Z l.succ * lay Z l * pre Z l.castSucc := by
    rw [← suf_mul_pre Z l.succ, pre_succ, Matrix.mul_assoc]
  rw [h1, grad]
  simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem hasDerivAt_e2 {W : ℝ → Layers h} {J : Layers h} {t : ℝ} (hW : ∀ l, MD (fun τ => lay (W τ) l) (lay J l) t) :
    HasDerivAt (fun τ => e2 M (net (W τ))) (∑ l, e2T (grad M (W t) l) (lay (W t) l) (lay J l)) t := by
  have h1 : MD (fun τ => net (W τ)) (dpre (W t) J (Fin.last L)) t := hasDerivAt_pre (fun l i j => hW l i j) (Fin.last L)
  have h2 := (md_const M t).frob h1
  have h3 := (((md_const M t).mul h1.transpose).mul (md_const M t)).frob h1
  have h4 := ((h2.pow 2).sub h3).div_const 2
  refine h4.congr_deriv ?_
  set D := dpre (W t) J (Fin.last L)
  set P := net (W t)
  have e1 : frob (M * Dᵀ * M) P = frob (M * Pᵀ * M) D := by
    have e0 := Matrix.trace_mul_comm (Mᵀ * D) (Mᵀ * P)
    simp only [Matrix.mul_assoc] at e0
    simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    exact e0
  have e2 : ∀ l, grad M (W t) l * (lay (W t) l)ᵀ * grad M (W t) l = grad (M * Pᵀ * M) (W t) l := fun l => by
    have h5 : P = suf (W t) l.succ * lay (W t) l * pre (W t) l.castSucc := by
      show net (W t) = _
      rw [← suf_mul_pre (W t) l.succ, pre_succ, Matrix.mul_assoc]
    rw [h5, grad, grad]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have e3 : ∑ l, e2T (grad M (W t) l) (lay (W t) l) (lay J l) = frob M P * frob M D - frob (M * Pᵀ * M) D := by
    rw [frob_dpre, frob_dpre, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [e2T, e2, frob_grad_lay]
  rw [e3]
  simp only [frob_zero_left, zero_add, Matrix.zero_mul, Matrix.mul_zero, add_zero, Nat.cast_ofNat]
  rw [e1]
  ring

/-- The inequality before (7.8), for the products of the two singular values of the gradients. -/
theorem e2_pow_le {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {s : Fin 2 → ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ} (hM : IsCompactSVD M U s V)
    (hL : 0 < L) (Z : Layers h) : |e2 M (net Z)| ^ (L - 1) * (s 0 * s 1) ≤ ∏ l, top2 (grad M Z l) := by
  have hMd : M = dec U s V := hM.2.2.2.2
  have h1 : ∀ j : Fin (L + 1), top2 (gradProd M Z j) ≤ ∏ l : Fin L, if l.castSucc < j then top2 (grad M Z l) else 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have h0 : top2 (gradProd M Z 0) ≤ 1 := top2_one_le (h 0)
      simpa using h0
    | succ l ih =>
      have e1 : (∏ i : Fin L, if i.castSucc < l.succ then top2 (grad M Z i) else 1) = (∏ i : Fin L, if i.castSucc < l.castSucc then top2 (grad M Z i) else 1) * top2 (grad M Z l) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Finset.mul_prod_erase Finset.univ (fun i : Fin L => if i.castSucc < l.castSucc then _ else _) (Finset.mem_univ l),
          ite_eq_left l.castSucc_lt_succ, ite_eq_right (lt_irrefl _), one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hij := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
        have : i.castSucc < l.succ ↔ i.castSucc < l.castSucc := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
        simp only [this]
      rw [gradProd_succ, e1]
      refine (top2_mul _ _).trans ?_
      rw [top2_transpose]
      exact mul_le_mul_of_nonneg_right ih (top2_nonneg _)
  have h2 := h1 (Fin.last L)
  simp only [Fin.castSucc_lt_last, ite_true] at h2
  refine le_trans ?_ h2
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (show Fin.last L ≠ 0 from fun h0 => by have := congrArg Fin.val h0; simp at this; omega)
  have hlv : (l : ℕ) = L - 1 := by have := congrArg Fin.val hl; simp at this; omega
  have h3 := gradProd_eq M Z l
  rw [hl, suf_last, Matrix.mul_one, hlv] at h3
  have h4 := det_compress_le hM.2.1 hM.1 (gradProd M Z (Fin.last L))
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h4
  refine le_trans (le_of_eq ?_) h4
  set X := Matrix.diagonal s * (Uᵀ * net Z * V) with hX
  have e1 : ∀ n : ℕ, (Mᵀ * net Z) ^ n * V = V * X ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hMd]
      have : (dec U s V)ᵀ * net Z * V = V * X := by
        rw [hX, dec_transpose, dec]; simp only [Matrix.mul_assoc]
      rw [this, ← hMd, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]
  have e2' : Mᵀ * U = V * Matrix.diagonal s := by
    rw [hMd, dec_transpose, dec, Matrix.mul_assoc, hM.1, Matrix.mul_one]
  have e3 : Vᵀ * gradProd M Z (Fin.last L) * U = X ^ (L - 1) * Matrix.diagonal s := by
    rw [h3, Matrix.mul_assoc, Matrix.mul_assoc, e2', ← Matrix.mul_assoc _ V, e1, Matrix.mul_assoc V, ← Matrix.mul_assoc Vᵀ, hM.2.1, Matrix.one_mul]
  have e4 : e2 M (net Z) = X.det := by
    rw [hMd, e2_dec, hX, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [e3, Matrix.det_mul, Matrix.det_pow, Matrix.det_diagonal, Fin.prod_univ_two, abs_mul, abs_pow, e4,
    abs_of_pos (mul_pos (hM.2.2.2.1 0) (hM.2.2.2.1 1))]

end SchattenSteepestFlowDeepLinearNetworksEscapes
