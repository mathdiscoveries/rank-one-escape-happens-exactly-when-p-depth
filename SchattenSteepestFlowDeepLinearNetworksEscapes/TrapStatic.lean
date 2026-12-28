/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Perturb
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Escape
public import SchattenSteepestFlowDeepLinearNetworksEscapes.LevelRepel

/-!
# Weights near the critical weights of the second singular value

The target is `M = s₁ u₁ v₁ᵀ + s₂ u₂ v₂ᵀ` with orthonormal pairs of columns and `s₁ > s₂ > 0`. For weights `Z` the
columns `W_j ⋯ W_1 v₂` and `(W_L ⋯ W_{j+1})ᵀ u₂` play the part of the singular vectors `p_l` and `r_l` of the
written proof. At the critical weights with alignment `s₂` both are the same unit column, and all quantities that
the written proof calls `o(1)` vanish; so they are small near this compact set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-- Columns of length `n`, as matrices with one column. -/
abbrev Col (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℝ

section Columns
variable {m n : ℕ}

theorem outer_mul (x : Col m) (y z : Col n) : x * yᵀ * z = frob y z • x := by
  ext i j
  fin_cases j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  rw [Matrix.mul_apply, frob_eq_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Fin.sum_univ_one]; rfl

/-- The unit column in the direction of `x`. -/
def nrm (x : Col n) : Col n := (nF x)⁻¹ • x

theorem nF_pos {x : Matrix (Fin m) (Fin n) ℝ} (hx : x ≠ 0) : 0 < nF x := (nF_nonneg x).lt_of_ne fun h => hx (nF_eq_zero.1 h.symm)

theorem nF_nrm {x : Col n} (hx : x ≠ 0) : nF (nrm x) = 1 := by
  rw [nrm, nF_smul, abs_of_pos (inv_pos.2 (nF_pos hx)), inv_mul_cancel₀ (nF_pos hx).ne']

theorem smul_nrm {x : Col n} (hx : x ≠ 0) : nF x • nrm x = x := by
  rw [nrm, smul_smul, mul_inv_cancel₀ (nF_pos hx).ne', one_smul]

theorem nrm_of_unit {x : Col n} (hx : nF x = 1) : nrm x = x := by rw [nrm, hx, inv_one, one_smul]

theorem nrm_smul {c : ℝ} (hc : 0 < c) (x : Col n) : nrm (c • x) = nrm x := by
  rw [nrm, nrm, nF_smul, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp

theorem frob_self_one {x : Matrix (Fin m) (Fin n) ℝ} (hx : nF x = 1) : frob x x = 1 := by rw [← nF_sq, hx, one_pow]

theorem nF_one_of {x : Matrix (Fin m) (Fin n) ℝ} (hx : frob x x = 1) : nF x = 1 := by rw [nF, hx, Real.sqrt_one]

theorem abs_frob_le (A B : Matrix (Fin m) (Fin n) ℝ) : |frob A B| ≤ nF A * nF B := by
  rw [abs_le]
  constructor
  · have := frob_le_nF (-A) B
    rw [frob_neg_left] at this
    have h1 : nF (-A) = nF A := by have := nF_smul (-1) A; rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this
    rw [h1] at this; linarith
  · exact frob_le_nF A B

theorem nF_neg (A : Matrix (Fin m) (Fin n) ℝ) : nF (-A) = nF A := by
  have := nF_smul (-1) A; rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

theorem nF_outer (x : Col m) (y : Col n) : nF (x * yᵀ) = nF x * nF y := by
  have h1 : frob (x * yᵀ) (x * yᵀ) = frob x x * frob y y := by
    rw [frob_mul_right (x * yᵀ) x yᵀ, Matrix.transpose_transpose, outer_mul, frob_smul_left, mul_comm]
  rw [nF, h1, Real.sqrt_mul (frob_self_nonneg _)]; rfl

theorem continuous_nF {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin m) (Fin n) ℝ} {x : X} (hf : ContinuousAt f x) :
    ContinuousAt (fun z => nF (f z)) x := by
  have h1 : Continuous fun A : Matrix (Fin m) (Fin n) ℝ => nF A := Real.continuous_sqrt.comp (continuous_id.frob continuous_id)
  exact ContinuousAt.comp (f := f) h1.continuousAt hf

theorem continuousAt_nrm {X : Type*} [TopologicalSpace X] {f : X → Col n} {x : X} (hf : ContinuousAt f x) (h0 : f x ≠ 0) :
    ContinuousAt (fun z => nrm (f z)) x :=
  ((continuous_nF hf).inv₀ (nF_pos h0).ne').smul hf

theorem continuousAt_outer {X : Type*} [TopologicalSpace X] {f : X → Col m} {g : X → Col n} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : ContinuousAt (fun z => f z * (g z)ᵀ) x := by
  have h1 : Continuous fun q : Col m × Col n => q.1 * q.2ᵀ := continuous_fst.matrix_mul continuous_snd.matrix_transpose
  exact ContinuousAt.comp (f := fun z => (f z, g z)) h1.continuousAt (hf.prodMk hg)

end Columns

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The image of a column `v` after the first `j` layers. -/
def fw (v : Col (h 0)) (Z : Layers h) (j : Fin (L + 1)) : Col (h j) := pre Z j * v

/-- The image of a column `u` under the transposes of the layers above width `j`. -/
def bw (u : Col (h (Fin.last L))) (Z : Layers h) (j : Fin (L + 1)) : Col (h j) := (suf Z j)ᵀ * u

theorem fw_zero (v : Col (h 0)) (Z : Layers h) : fw v Z 0 = v := by rw [fw, pre_zero, Matrix.one_mul]

theorem bw_last (u : Col (h (Fin.last L))) (Z : Layers h) : bw u Z (Fin.last L) = u := by
  rw [bw, suf_last, Matrix.transpose_one, Matrix.one_mul]

theorem fw_succ (v : Col (h 0)) (Z : Layers h) (l : Fin L) : fw v Z l.succ = lay Z l * fw v Z l.castSucc := by
  rw [fw, pre_succ, Matrix.mul_assoc]; rfl

theorem bw_castSucc (u : Col (h (Fin.last L))) (Z : Layers h) (l : Fin L) : bw u Z l.castSucc = (lay Z l)ᵀ * bw u Z l.succ := by
  rw [bw, suf_castSucc, Matrix.transpose_mul, Matrix.mul_assoc]; rfl

/-- The pairing of the two columns does not depend on the layer. -/
theorem frob_bw_fw (u : Col (h (Fin.last L))) (v : Col (h 0)) (Z : Layers h) (j : Fin (L + 1)) :
    frob (bw u Z j) (fw v Z j) = frob u (net Z * v) := by
  rw [bw, fw, ← suf_mul_pre Z j]
  simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem fw_smul (v : Col (h 0)) (Z : Layers h) (a : ℝ) (j : Fin (L + 1)) : fw v (a • Z) j = a ^ (j : ℕ) • fw v Z j := by
  rw [fw, pre_smul, Matrix.smul_mul]; rfl

theorem bw_smul (u : Col (h (Fin.last L))) (Z : Layers h) (a : ℝ) (j : Fin (L + 1)) : bw u (a • Z) j = a ^ (L - (j : ℕ)) • bw u Z j := by
  rw [bw, suf_smul, Matrix.transpose_smul, Matrix.smul_mul]; rfl

theorem continuous_fw (v : Col (h 0)) (j : Fin (L + 1)) : Continuous fun Z : Layers h => fw v Z j :=
  (continuous_pre j).matrix_mul continuous_const

theorem continuous_bw (u : Col (h (Fin.last L))) (j : Fin (L + 1)) : Continuous fun Z : Layers h => bw u Z j :=
  (continuous_suf j).matrix_transpose.matrix_mul continuous_const

/-- The target with two singular values, written out. -/
structure PairTarget (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (s₁ s₂ : ℝ) (u₁ u₂ : Col (h (Fin.last L))) (v₁ v₂ : Col (h 0)) : Prop where
  pos : 0 < s₂
  lt : s₂ < s₁
  eq : M = s₁ • (u₁ * v₁ᵀ) + s₂ • (u₂ * v₂ᵀ)
  u11 : nF u₁ = 1
  u22 : nF u₂ = 1
  u12 : frob u₁ u₂ = 0
  v11 : nF v₁ = 1
  v22 : nF v₂ = 1
  v12 : frob v₁ v₂ = 0

variable {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ} {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)}

theorem PairTarget.grad_eq (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (Z : Layers h) (l : Fin L) :
    grad M Z l = s₂ • (bw u₂ Z l.succ * (fw v₂ Z l.castSucc)ᵀ) + s₁ • (bw u₁ Z l.succ * (fw v₁ Z l.castSucc)ᵀ) := by
  rw [grad, hT.eq]
  simp only [bw, fw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [add_comm]

/-- The weights `Z` are close to the critical weights of the second singular value, in all the quantities that the
estimates use. -/
structure Near (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (s₂ : ℝ) (u₁ u₂ : Col (h (Fin.last L))) (v₁ v₂ : Col (h 0)) (ε : ℝ)
    (Z : Layers h) : Prop where
  lay : ∀ l, nF (lay Z l - nrm (bw u₂ Z l.succ) * (nrm (fw v₂ Z l.castSucc))ᵀ) ≤ ε
  fw2 : ∀ j, |nF (fw v₂ Z j) - 1| ≤ ε
  bw2 : ∀ j, |nF (bw u₂ Z j) - 1| ≤ ε
  fw1 : ∀ j, j ≠ 0 → nF (fw v₁ Z j) ≤ ε
  bw1 : ∀ j, j ≠ Fin.last L → nF (bw u₁ Z j) ≤ ε
  ang : ∀ j, nF (nrm (bw u₂ Z j) - nrm (fw v₂ Z j)) ≤ ε
  ne : ∀ l, grad M Z l ≠ 0
  dfc : ∀ l, defect p (grad M Z l) ≤ ε
  gn : ∀ l, |gain p (grad M Z l) * s₂ - 1| ≤ ε
  top : ∀ l, |sval (grad M Z l) 0 - s₂| ≤ ε

/-- Critical weights of rank one, as a chain of unit columns from `v₂` to `u₂`. -/
def IsLine (u₂ : Col (h (Fin.last L))) (v₂ : Col (h 0)) (y : Layers h) (w : (j : Fin (L + 1)) → Col (h j)) : Prop :=
  (∀ j, nF (w j) = 1) ∧ w 0 = v₂ ∧ w (Fin.last L) = u₂ ∧ ∀ l, Matrix.of (y l) = w l.succ * (w l.castSucc)ᵀ

theorem line_lay {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w) (l : Fin L) :
    lay y l = w l.succ * (w l.castSucc)ᵀ := hy.2.2.2 l

theorem line_fw {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w) (j : Fin (L + 1)) : fw v₂ y j = w j := by
  induction j using Fin.induction with
  | zero => rw [fw_zero, hy.2.1]
  | succ l ih => rw [fw_succ, ih, line_lay hy l, outer_mul, frob_self_one (hy.1 _), one_smul]

theorem line_bw {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w) (j : Fin (L + 1)) : bw u₂ y j = w j := by
  induction j using Fin.reverseInduction with
  | last => rw [bw_last, hy.2.2.1]
  | cast l ih => rw [bw_castSucc, ih, line_lay hy l, Matrix.transpose_mul, Matrix.transpose_transpose, outer_mul, frob_self_one (hy.1 _), one_smul]

theorem line_fw1 (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w)
    (j : Fin (L + 1)) (hj : j ≠ 0) : fw v₁ y j = 0 := by
  induction j using Fin.induction with
  | zero => exact absurd rfl hj
  | succ l ih =>
    rw [fw_succ]
    by_cases hl : l.castSucc = 0
    · rw [line_lay hy l]
      have h1 : frob (w l.castSucc) (fw v₁ y l.castSucc) = 0 := by
        rw [hl, fw_zero, hy.2.1, frob_comm, hT.v12]
      rw [outer_mul, h1, zero_smul]
    · rw [ih hl, Matrix.mul_zero]

theorem line_bw1 (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w)
    (j : Fin (L + 1)) (hj : j ≠ Fin.last L) : bw u₁ y j = 0 := by
  induction j using Fin.reverseInduction with
  | last => exact absurd rfl hj
  | cast l ih =>
    rw [bw_castSucc]
    by_cases hl : l.succ = Fin.last L
    · rw [line_lay hy l, Matrix.transpose_mul, Matrix.transpose_transpose]
      have h1 : frob (w l.succ) (bw u₁ y l.succ) = 0 := by
        rw [hl, bw_last, hy.2.2.1, frob_comm, hT.u12]
      rw [outer_mul, h1, zero_smul]
    · rw [ih hl, Matrix.mul_zero]

theorem line_grad' (hL : 2 ≤ L) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)} (hy : IsLine u₂ v₂ y w)
    (l : Fin L) : grad M y l = s₂ • (w l.succ * (w l.castSucc)ᵀ) := by
  rw [hT.grad_eq, line_fw hy, line_bw hy]
  have h1 : bw u₁ y l.succ * (fw v₁ y l.castSucc)ᵀ = 0 := by
    by_cases hl : l.castSucc = 0
    · have h2 : l.succ ≠ Fin.last L := fun h3 => by
        have h4 := congrArg Fin.val hl
        have h5 := congrArg Fin.val h3
        simp at h4 h5; omega
      rw [line_bw1 hT hy _ h2, Matrix.zero_mul]
    · rw [line_fw1 hT hy _ hl, Matrix.transpose_zero, Matrix.mul_zero]
  rw [h1, smul_zero, add_zero]

theorem outer_dec {m n : ℕ} (x : Col m) (y : Col n) (s : ℝ) : s • (x * yᵀ) = dec x (fun _ => s) y := by
  have : (Matrix.diagonal fun _ : Fin 1 => s) = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [dec, this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem col_unit {n : ℕ} {x : Col n} (hx : nF x = 1) : xᵀ * x = 1 := by
  ext i j; fin_cases i; fin_cases j
  have h1 := frob_self_one hx
  rw [frob_col] at h1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
  rw [← h1]; exact Finset.sum_congr rfl fun i _ => (sq _).symm

theorem sval_outer {m n : ℕ} {x : Col m} {y : Col n} (hx : nF x = 1) (hy : nF y = 1) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    sval (s • (x * yᵀ)) i = if i = 0 then s else 0 := by
  rw [outer_dec, sval_dec (col_unit hx) (col_unit hy) (fun _ => hs) (fun _ _ _ => le_rfl)]
  by_cases hi : i = 0
  · rw [dite_eq_left (by omega), ite_eq_left hi]
  · rw [dite_eq_right (by omega), ite_eq_right hi]

theorem dnorm_outer {p : ℝ≥0} (hp : 1 < p) {m n : ℕ} {x : Col m} {y : Col n} (hx : nF x = 1) (hy : nF y = 1) {s : ℝ} (hs : 0 ≤ s) :
    dnorm p (s • (x * yᵀ)) = s := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  rw [outer_dec, dnorm_dec (coe_gt hp) ENNReal.coe_ne_top (col_unit hx) (col_unit hy) fun _ => hs]
  simp only [toReal_nn, Fin.sum_univ_one]
  rw [← Real.rpow_mul hs, div_mul_div_cancel₀ (by linarith), div_self (by linarith), Real.rpow_one]

theorem continuousAt_sval_grad (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) (i : ℕ) (y : Layers h) :
    ContinuousAt (fun Z : Layers h => sval (grad M Z l) i) y := ((continuous_sval i).comp (continuous_grad_right M l)).continuousAt

/-- Near critical weights of rank one all the quantities of `Near` are small. -/
theorem line_near (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) {y : Layers h} {w : (j : Fin (L + 1)) → Col (h j)}
    (hy : IsLine u₂ v₂ y w) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ Z in 𝓝 y, Near p M s₂ u₁ u₂ v₁ v₂ ε Z := by
  have hp' : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  have hα : 0 < 1 / ((p : ℝ) - 1) := by positivity
  have hw0 : ∀ j, w j ≠ 0 := fun j h0 => by have := hy.1 j; rw [h0, nF_zero] at this; exact zero_ne_one this
  have cf := fun j => continuousAt_nrm (continuous_fw v₂ j).continuousAt (x := y) (by rw [line_fw hy]; exact hw0 j)
  have cb := fun j => continuousAt_nrm (continuous_bw u₂ j).continuousAt (x := y) (by rw [line_bw hy]; exact hw0 j)
  have small : ∀ {f : Layers h → ℝ}, ContinuousAt f y → f y = 0 → ∀ᶠ Z in 𝓝 y, f Z ≤ ε := fun {f} hf h0 =>
    (hf.eventually (gt_mem_nhds (show f y < ε by rw [h0]; exact hε))).mono fun _ h => h.le
  have hG : ∀ l, grad M y l = s₂ • (w l.succ * (w l.castSucc)ᵀ) := line_grad' hL hT hy
  have hs0 : ∀ l, sval (grad M y l) 0 = s₂ := fun l => by rw [hG, sval_outer (hy.1 _) (hy.1 _) hT.pos.le, ite_eq_left rfl]
  have hs1 : ∀ l, sval (grad M y l) 1 = 0 := fun l => by rw [hG, sval_outer (hy.1 _) (hy.1 _) hT.pos.le, ite_eq_right one_ne_zero]
  have hGne : ∀ l, grad M y l ≠ 0 := fun l h0 => by have := hs0 l; rw [h0, sval_zero_matrix] at this; exact hT.pos.ne this
  have hN : ∀ l, dnorm p (grad M y l) = s₂ := fun l => by rw [hG, dnorm_outer hp (hy.1 _) (hy.1 _) hT.pos.le]
  have cr : ∀ l, ContinuousAt (fun Z : Layers h => ratio (grad M Z l)) y := fun l =>
    (continuousAt_sval_grad M l 1 y).div (continuousAt_sval_grad M l 0 y) (by rw [hs0]; exact hT.pos.ne')
  have hr0 : ∀ l, ratio (grad M y l) = 0 := fun l => by rw [ratio, hs1, zero_div]
  have cg : ∀ l, ContinuousAt (fun Z : Layers h => gain p (grad M Z l)) y := fun l => by
    refine ContinuousAt.div (ContinuousAt.mul (ContinuousAt.inv₀ ?_ ?_) ?_) (continuousAt_sval_grad M l 0 y) (by rw [hs0]; exact hT.pos.ne')
    · exact ((continuous_dnorm_grad (coe_gt hp) M l).continuousAt).rpow_const (Or.inr hα.le)
    · rw [hN]; exact (Real.rpow_pos_of_pos hT.pos _).ne'
    · exact (continuousAt_sval_grad M l 0 y).rpow_const (Or.inr hα.le)
  have hg1 : ∀ l, gain p (grad M y l) = s₂⁻¹ := fun l => by
    rw [gain, hN, hs0, inv_mul_cancel₀ (Real.rpow_pos_of_pos hT.pos _).ne', one_div]
  have a1 : ∀ᶠ Z in 𝓝 y, ∀ l, nF (lay Z l - nrm (bw u₂ Z l.succ) * (nrm (fw v₂ Z l.castSucc))ᵀ) ≤ ε := eventually_all.2 fun l => by
    refine small (continuous_nF ((continuous_lay l).continuousAt.sub (continuousAt_outer (cb _) (cf _)))) ?_
    rw [line_fw hy, line_bw hy, nrm_of_unit (hy.1 _), nrm_of_unit (hy.1 _)]
    have : lay y l = w l.succ * (w l.castSucc)ᵀ := line_lay hy l
    rw [this, sub_self, nF_zero]
  have a2 : ∀ᶠ Z in 𝓝 y, ∀ j, |nF (fw v₂ Z j) - 1| ≤ ε := eventually_all.2 fun j =>
    small ((continuous_nF (continuous_fw v₂ j).continuousAt).sub continuousAt_const).abs (by rw [line_fw hy, hy.1, sub_self, abs_zero])
  have a3 : ∀ᶠ Z in 𝓝 y, ∀ j, |nF (bw u₂ Z j) - 1| ≤ ε := eventually_all.2 fun j =>
    small ((continuous_nF (continuous_bw u₂ j).continuousAt).sub continuousAt_const).abs (by rw [line_bw hy, hy.1, sub_self, abs_zero])
  have a4 : ∀ᶠ Z in 𝓝 y, ∀ j, j ≠ 0 → nF (fw v₁ Z j) ≤ ε := eventually_all.2 fun j => by
    by_cases hj : j = 0
    · exact Eventually.of_forall fun Z h0 => absurd hj h0
    · filter_upwards [small (continuous_nF (continuous_fw v₁ j).continuousAt) (by rw [line_fw1 hT hy j hj, nF_zero])] with Z hZ _ using hZ
  have a5 : ∀ᶠ Z in 𝓝 y, ∀ j, j ≠ Fin.last L → nF (bw u₁ Z j) ≤ ε := eventually_all.2 fun j => by
    by_cases hj : j = Fin.last L
    · exact Eventually.of_forall fun Z h0 => absurd hj h0
    · filter_upwards [small (continuous_nF (continuous_bw u₁ j).continuousAt) (by rw [line_bw1 hT hy j hj, nF_zero])] with Z hZ _ using hZ
  have a6 : ∀ᶠ Z in 𝓝 y, ∀ j, nF (nrm (bw u₂ Z j) - nrm (fw v₂ Z j)) ≤ ε := eventually_all.2 fun j =>
    small (continuous_nF ((cb j).sub (cf j))) (by rw [line_fw hy, line_bw hy, sub_self, nF_zero])
  have a7 : ∀ᶠ Z in 𝓝 y, ∀ l, defect p (grad M Z l) ≤ ε := eventually_all.2 fun l =>
    small (((cr l).rpow_const (Or.inr hα.le)).max (cr l)) (by rw [defect, hr0, Real.zero_rpow hα.ne', max_self])
  have a8 : ∀ᶠ Z in 𝓝 y, ∀ l, |gain p (grad M Z l) * s₂ - 1| ≤ ε := eventually_all.2 fun l =>
    small (((cg l).mul continuousAt_const).sub continuousAt_const).abs (by rw [hg1, inv_mul_cancel₀ hT.pos.ne', sub_self, abs_zero])
  have a9 : ∀ᶠ Z in 𝓝 y, ∀ l, |sval (grad M Z l) 0 - s₂| ≤ ε := eventually_all.2 fun l =>
    small ((continuousAt_sval_grad M l 0 y).sub continuousAt_const).abs (by rw [hs0, sub_self, abs_zero])
  filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9, eventually_grad_ne hGne] with Z b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  exact ⟨b1, b2, b3, b4, b5, b6, b10, b7, b8, b9⟩

/-- A unit singular pair for the second singular value `s₂` is `± (u₂, v₂)`. -/
theorem PairTarget.pair_eq (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) {a : Col (h (Fin.last L))} {b : Col (h 0)} (hb : nF b = 1)
    (h1 : M * b = s₂ • a) (h2 : Mᵀ * a = s₂ • b) : ∃ δ : ℝ, δ * δ = 1 ∧ a = δ • u₂ ∧ b = δ • v₂ := by
  have e1 : s₁ • (frob v₁ b • u₁) + s₂ • (frob v₂ b • u₂) = s₂ • a := by
    rw [← h1, hT.eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, outer_mul, outer_mul]
  have e2 : s₁ • (frob u₁ a • v₁) + s₂ • (frob u₂ a • v₂) = s₂ • b := by
    rw [← h2, hT.eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, outer_mul, outer_mul]
  have f1 : s₁ * frob v₁ b = s₂ * frob u₁ a := by
    have := congrArg (frob u₁) e1
    simpa only [frob_add_right, frob_smul_right, frob_self_one hT.u11, hT.u12, mul_one, mul_zero, add_zero] using this
  have f2 : s₁ * frob u₁ a = s₂ * frob v₁ b := by
    have := congrArg (frob v₁) e2
    simpa only [frob_add_right, frob_smul_right, frob_self_one hT.v11, hT.v12, mul_one, mul_zero, add_zero] using this
  have f3 : frob v₁ b = 0 := by
    have : (s₁ ^ 2 - s₂ ^ 2) * frob v₁ b = 0 := by linear_combination s₁ * f1 + s₂ * f2
    rcases mul_eq_zero.1 this with h3 | h3
    · nlinarith [hT.pos, hT.lt]
    · exact h3
  have f4 : frob u₁ a = 0 := by
    rw [f3, mul_zero] at f1
    exact (mul_eq_zero.1 f1.symm).resolve_left hT.pos.ne'
  have g1 : a = frob v₂ b • u₂ := by
    rw [f3, zero_smul, smul_zero, zero_add] at e1
    exact (smul_right_injective _ hT.pos.ne' e1).symm
  have g2 : b = frob u₂ a • v₂ := by
    rw [f4, zero_smul, smul_zero, zero_add] at e2
    exact (smul_right_injective _ hT.pos.ne' e2).symm
  have g3 : frob u₂ a = frob v₂ b := by
    have := congrArg (frob u₂) g1
    rwa [frob_smul_right, frob_self_one hT.u22, mul_one] at this
  refine ⟨frob v₂ b, ?_, g1, by rw [← g3]; exact g2⟩
  have g4 : frob b b = frob v₂ b * frob v₂ b := by
    have := congrArg (frob b) g2
    rw [g3, frob_smul_right, frob_comm b v₂] at this; exact this
  rw [← g4, frob_self_one hb]

/-- The critical weights with alignment `s₂` are chains of unit columns from `v₂` to `u₂`. -/
theorem level_line (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hk : svdK M = 2)
    (hs1 : sval M 0 = s₁) (hs2 : sval M 1 = s₂) {y : Layers h} (hy : y ∈ levelSet p M s₂) : ∃ w, IsLine u₂ v₂ y w := by
  obtain ⟨k, σ, Q, e, hk0, hσ, hs, rfl, hQ, he⟩ := level_form hL hp hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hk1 : k = 1 := by
    by_contra hk1
    have hk2 : k = 2 := by
      have : k ≤ svdK M := by simpa using Fintype.card_le_of_embedding e
      omega
    have hsurj : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [hk, hk2]⟩).2
    obtain ⟨i, hi⟩ := hsurj ⟨1, by omega⟩
    obtain ⟨i', hi'⟩ := hsurj ⟨0, by omega⟩
    have e1 := he i
    have e2 := he i'
    rw [hi] at e1; rw [hi'] at e2
    simp only [hs1, hs2] at e1 e2
    rcases hpL.lt_or_eq with h1 | h1
    · have h2 : σ i < 1 := by
        have hii : i' ≠ i := fun h => by rw [h, hi] at hi'; exact absurd (congrArg Fin.val hi') (by simp)
        have h4 := Finset.add_le_sum (f := fun i => σ i ^ (p : ℝ)) (fun j _ => (Real.rpow_pos_of_pos (hσ j) _).le)
          (Finset.mem_univ i') (Finset.mem_univ i) hii
        rw [hs] at h4
        by_contra h5
        have := Real.one_le_rpow (not_lt.1 h5) hp0.le
        linarith [Real.rpow_pos_of_pos (hσ i') (p : ℝ)]
      have h3 : 1 < σ i ^ ((p : ℝ) - L) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hσ _) h2 (by
        have : (p : ℝ) < L := by exact_mod_cast h1
        linarith)
      nlinarith [hT.pos]
    · rw [show ((p : ℝ) - L) = 0 by rw [h1]; simp, Real.rpow_zero, mul_one] at e2
      exact hT.lt.ne' e2
  subst hk1
  have hσ0 : σ 0 = 1 := by
    rw [Fin.sum_univ_one] at hs
    have h2 : (σ 0 ^ (p : ℝ)) ^ (1 / (p : ℝ)) = 1 ^ (1 / (p : ℝ)) := by rw [hs]
    rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h2
  have hσ' : σ = fun _ => 1 := by funext i; fin_cases i; exact hσ0
  have hun : ∀ j, nF (Q j) = 1 := fun j => by rw [nF_orth (hQ.1 j)]; simp
  have hd : (Matrix.diagonal fun i : Fin 1 => s₂ * σ i ^ ((p : ℝ) - L)) = s₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [hσ0]
  have h1 := hQ.2.1
  have h2 := hQ.2.2
  rw [hd, Matrix.mul_smul, Matrix.mul_one] at h1 h2
  obtain ⟨δ, hδ, h3, h4⟩ := hT.pair_eq (hun 0) h1 h2
  have hδ1 : |δ| = 1 := by
    have : |δ| * |δ| = 1 := by rw [abs_mul_abs_self, hδ]
    nlinarith [abs_nonneg δ]
  refine ⟨fun j => δ • Q j, fun j => by rw [nF_smul, hun, hδ1, one_mul], ?_, ?_, fun l => ?_⟩
  · show δ • Q 0 = v₂
    rw [h4, smul_smul, hδ, one_smul]
  · show δ • Q (Fin.last L) = u₂
    rw [h3, smul_smul, hδ, one_smul]
  · have h5 : Matrix.of (diagLayers Q (fun _ => σ) l) = Q l.succ * (Q l.castSucc)ᵀ := by
      have : Matrix.of (diagLayers Q (fun _ => σ) l) = Q l.succ * Matrix.diagonal σ * (Q l.castSucc)ᵀ := rfl
      rw [this, hσ', Matrix.diagonal_one, Matrix.mul_one]
    rw [h5, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hδ, one_smul]

/-- Along a solution that approaches the level `s₂`, all the small quantities tend to zero. -/
theorem approaches_near (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hk : svdK M = 2)
    (hs1 : sval M 0 = s₁) (hs2 : sval M 1 = s₂) {γ : ℝ → Layers h} (hγ : Approaches γ (levelSet p M s₂)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Near p M s₂ u₁ u₂ v₁ v₂ ε (γ t) := by
  have h1 : levelSet p M s₂ ⊆ interior {Z : Layers h | Near p M s₂ u₁ u₂ v₁ v₂ ε Z} := fun y hy => by
    obtain ⟨w, hw⟩ := level_line (by omega) hp hpL hT hk hs1 hs2 hy
    exact mem_interior_iff_mem_nhds.2 (line_near hL hp hT hw hε)
  filter_upwards [hγ _ isOpen_interior h1] with t ht using interior_subset ht

end SchattenSteepestFlowDeepLinearNetworksEscapes
