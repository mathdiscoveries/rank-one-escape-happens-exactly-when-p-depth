/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SchattenSteepestFlowDeepLinearNetworksEscapes.OrbitPair
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SymForm

/-!
# The unstable direction at a rank-one critical point below the top

Part 2 of Lemma 5.3 of the written proof, for `L ≥ 2` and finite `p > 1`. Assume the early velocity is
differentiable at a rank-one chain for a unit singular pair of `M` with singular value `c > 0`. A unit
singular pair with singular value `s > c` gives an eigenvector of this derivative with eigenvalue `s / c`,
obtained by turning the first and the last layer towards those singular vectors.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {m n : ℕ}

theorem frob_vecMulVec (a c : Fin m → ℝ) (b d : Fin n → ℝ) :
    frob (Matrix.vecMulVec a b) (Matrix.vecMulVec c d) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  rw [frob_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem vecMulVec_eq_dec (a : Fin m → ℝ) (b : Fin n → ℝ) (x : ℝ) :
    x • Matrix.vecMulVec a b = dec (Matrix.of fun i (_ : Fin 1) => a i) (fun _ => x) (Matrix.of fun j (_ : Fin 1) => b j) := by
  ext i j
  simp [dec, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  ring

theorem col_orth {a : Fin m → ℝ} (ha : a ⬝ᵥ a = 1) : (Matrix.of fun i (_ : Fin 1) => a i)ᵀ * (Matrix.of fun i (_ : Fin 1) => a i) = 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, ← ha]
  simp [Matrix.mul_apply, dotProduct]

/-- For a gradient of rank one the steepest direction does not depend on the exponent. -/
theorem sdir_rank_one {p : ℝ≥0} (hp : 1 < p) {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) {x : ℝ} (hx : 0 < x) :
    sdir p (x • Matrix.vecMulVec a b) = Matrix.vecMulVec a b := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  rw [vecMulVec_eq_dec, sdir_dec hp (col_orth ha) (col_orth hb) fun _ => hx.le, ← vecMulVec_eq_dec, smul_smul]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← Real.rpow_mul hx.le, show (p : ℝ) / (p - 1) * (1 / p) = 1 / (p - 1) by field_simp,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hx _).ne', one_smul]

/-- The same with one vector that is not normalised. -/
theorem sdir_rank_one' {p : ℝ≥0} (hp : 1 < p) {a : Fin m → ℝ} {b : Fin n → ℝ} {x : ℝ} (hx : 0 < x) (h : (a ⬝ᵥ a) * (b ⬝ᵥ b) = x ^ 2)
    (h1 : a ⬝ᵥ a = 1 ∨ b ⬝ᵥ b = 1) : sdir p (Matrix.vecMulVec a b) = x⁻¹ • Matrix.vecMulVec a b := by
  rcases h1 with h1 | h1
  · have h2 : (x⁻¹ • b) ⬝ᵥ (x⁻¹ • b) = 1 := by
      rw [h1, one_mul] at h
      rw [smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul]; field_simp
    have h3 := sdir_rank_one hp h1 h2 hx
    rw [Matrix.vecMulVec_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at h3
    exact h3
  · have h2 : (x⁻¹ • a) ⬝ᵥ (x⁻¹ • a) = 1 := by
      rw [h1, mul_one] at h
      rw [smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul]; field_simp
    have h3 := sdir_rank_one hp h2 h1 hx
    rw [Matrix.smul_vecMulVec, smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at h3
    exact h3

theorem exists_top_pair {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    ∃ (u : Fin m → ℝ) (v : Fin n → ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ M *ᵥ v = sval M 0 • u ∧ Mᵀ *ᵥ u = sval M 0 • v := by
  obtain ⟨hU, hV, -, -, h1⟩ := isCompactSVD_svd M
  have hk := svdK_pos_of_ne hM
  set i₀ : Fin (svdK M) := ⟨0, hk⟩
  have h2 : M * svdV M = svdU M * Matrix.diagonal fun i : Fin (svdK M) => sval M i := by
    refine (congrArg (fun A : Matrix (Fin m) (Fin n) ℝ => A * svdV M) h1).trans ?_
    exact dec_mul_frame (A := svdU M) (B := svdV M) hV fun i : Fin (svdK M) => sval M i
  have h3 : Mᵀ * svdU M = svdV M * Matrix.diagonal fun i : Fin (svdK M) => sval M i := by
    refine (congrArg (fun A : Matrix (Fin m) (Fin n) ℝ => Aᵀ * svdU M) h1).trans ?_
    change (dec (svdU M) (fun i : Fin (svdK M) => sval M i) (svdV M))ᵀ * svdU M = _
    rw [dec_transpose]; exact dec_mul_frame hU _
  refine ⟨fun i => svdU M i i₀, fun i => svdV M i i₀, ?_, ?_, ?_, ?_⟩
  · have := congrFun (congrFun hU i₀) i₀
    rw [Matrix.one_apply_eq] at this; rw [← this]; rfl
  · have := congrFun (congrFun hV i₀) i₀
    rw [Matrix.one_apply_eq] at this; rw [← this]; rfl
  · funext r
    have := congrFun (congrFun h2 r) i₀
    rw [Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]; rfl
  · funext r
    have := congrFun (congrFun h3 r) i₀
    rw [Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]; rfl

/-- Singular vectors for different singular values are orthogonal. -/
theorem singular_perp {M : Matrix (Fin m) (Fin n) ℝ} {u u' : Fin m → ℝ} {v v' : Fin n → ℝ} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hne : s ≠ s')
    (h1 : M *ᵥ v = s • u) (h2 : Mᵀ *ᵥ u = s • v) (h1' : M *ᵥ v' = s' • u') (h2' : Mᵀ *ᵥ u' = s' • v') :
    u ⬝ᵥ u' = 0 ∧ v ⬝ᵥ v' = 0 := by
  have a1 : (M *ᵥ v) ⬝ᵥ u' = v ⬝ᵥ (Mᵀ *ᵥ u') := by
    rw [Matrix.mulVec_transpose, dotProduct_comm v, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have a2 : (M *ᵥ v') ⬝ᵥ u = v' ⬝ᵥ (Mᵀ *ᵥ u) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm v', ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [h1, h2', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at a1
  rw [h1', h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u', dotProduct_comm v'] at a2
  have a3 : (s ^ 2 - s' ^ 2) * (u ⬝ᵥ u') = 0 := by linear_combination s * a1 - s' * a2
  have a4 : (s ^ 2 - s' ^ 2) * (v ⬝ᵥ v') = 0 := by linear_combination s' * a1 - s * a2
  have a5 : s ^ 2 - s' ^ 2 ≠ 0 := by
    have : s ^ 2 - s' ^ 2 = (s - s') * (s + s') := by ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.2 hne) (by positivity)
  exact ⟨(mul_eq_zero.1 a3).resolve_left a5, (mul_eq_zero.1 a4).resolve_left a5⟩

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Weights with layers `y_{l+1} x_lᵀ`. -/
def chainW (y x : (j : Fin (L + 1)) → Fin (h j) → ℝ) : Layers h := fun l => Matrix.vecMulVec (y l.succ) (x l.castSucc)

theorem pre_chainW {y x : (j : Fin (L + 1)) → Fin (h j) → ℝ} (hxy : ∀ j, j ≠ 0 → j ≠ Fin.last L → x j ⬝ᵥ y j = 1) (j : Fin (L + 1)) (hj : j ≠ 0) :
    pre (chainW y x) j = Matrix.vecMulVec (y j) (x 0) := by
  induction j using Fin.induction with
  | zero => exact absurd rfl hj
  | succ l ih =>
    rw [pre_succ]
    have e : lay (chainW y x) l = Matrix.vecMulVec (y l.succ) (x l.castSucc) := rfl
    by_cases h0 : l.castSucc = 0
    · rw [e]
      have : ∀ j : Fin (L + 1), j = 0 → Matrix.vecMulVec (y l.succ) (x j) * pre (chainW y x) j = Matrix.vecMulVec (y l.succ) (x 0) := by
        rintro j rfl; rw [pre_zero, Matrix.mul_one]
      exact this _ h0
    · rw [ih h0, e, Matrix.vecMulVec_mul_vecMulVec, hxy _ h0 (Fin.castSucc_lt_last l).ne, one_smul]

theorem suf_chainW {y x : (j : Fin (L + 1)) → Fin (h j) → ℝ} (hxy : ∀ j, j ≠ 0 → j ≠ Fin.last L → x j ⬝ᵥ y j = 1) (j : Fin (L + 1)) (hj : j ≠ Fin.last L) :
    suf (chainW y x) j = Matrix.vecMulVec (y (Fin.last L)) (x j) := by
  induction j using Fin.reverseInduction with
  | last => exact absurd rfl hj
  | cast l ih =>
    rw [suf_castSucc]
    have e : lay (chainW y x) l = Matrix.vecMulVec (y l.succ) (x l.castSucc) := rfl
    by_cases h0 : l.succ = Fin.last L
    · rw [e]
      have : ∀ j : Fin (L + 1), j = Fin.last L → suf (chainW y x) j * Matrix.vecMulVec (y j) (x l.castSucc) = Matrix.vecMulVec (y (Fin.last L)) (x l.castSucc) := by
        rintro j rfl; rw [suf_last, Matrix.one_mul]
      exact this _ h0
    · rw [ih h0, e, Matrix.vecMulVec_mul_vecMulVec, hxy _ (Fin.succ_ne_zero l) h0, one_smul]

theorem grad_chainW {y x : (j : Fin (L + 1)) → Fin (h j) → ℝ} (hxy : ∀ j, j ≠ 0 → j ≠ Fin.last L → x j ⬝ᵥ y j = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) :
    grad M (chainW y x) l =
      if h0 : l.castSucc = 0 then
        if h1 : l.succ = Fin.last L then (suf (chainW y x) l.succ)ᵀ * M * (pre (chainW y x) l.castSucc)ᵀ
        else Matrix.vecMulVec (x l.succ) (pre (chainW y x) l.castSucc *ᵥ (Mᵀ *ᵥ y (Fin.last L)))
      else if h1 : l.succ = Fin.last L then Matrix.vecMulVec ((suf (chainW y x) l.succ)ᵀ *ᵥ (M *ᵥ x 0)) (y l.castSucc)
        else (y (Fin.last L) ⬝ᵥ (M *ᵥ x 0)) • Matrix.vecMulVec (x l.succ) (y l.castSucc) := by
  split_ifs with h0 h1 h1
  · rfl
  · rw [grad, suf_chainW hxy _ h1, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.mulVec_transpose,
      ← Matrix.vecMul_transpose]
  · rw [grad, pre_chainW hxy _ h0, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec]
  · rw [grad, suf_chainW hxy _ h1, pre_chainW hxy _ h0, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, Matrix.vecMulVec_smul]

/-- **Lemma 5.3, part 2.** The last inequality bounds the directional second derivative of `⟨M, P⟩` from below. -/
theorem eigen_single (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c s : ℝ} (hc : 0 < c)
    (hcs : c < s) {w : (j : Fin (L + 1)) → Fin (h j) → ℝ} (hw : ∀ j, w j ⬝ᵥ w j = 1) (h1 : M *ᵥ w 0 = c • w (Fin.last L))
    (h2 : Mᵀ *ᵥ w (Fin.last L) = c • w 0) {u : Fin (h (Fin.last L)) → ℝ} {v : Fin (h 0) → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (h3 : M *ᵥ v = s • u) (h4 : Mᵀ *ᵥ u = s • v)
    {T : Layers h →L[ℝ] Layers h} (hT : HasFDerivAt (fun W => dirL p M W) T (chainW w w)) :
    ∃ X : Layers h, X ≠ 0 ∧ T X = (s / c) • X ∧ s * ipL h X X ≤ ipL h (hessL M (chainW w w) X) X := by
  have hs : 0 < s := hc.trans hcs
  obtain ⟨huw, hvw⟩ := singular_perp hc hs hcs.ne h1 h2 h3 h4
  have h0L : (0 : Fin (L + 1)) ≠ Fin.last L := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  -- the two families of vectors along the line
  set y : ℝ → (j : Fin (L + 1)) → Fin (h j) → ℝ := fun τ => Function.update w (Fin.last L) (w (Fin.last L) + τ • u) with hy
  set x : ℝ → (j : Fin (L + 1)) → Fin (h j) → ℝ := fun τ => Function.update w 0 (w 0 + τ • v) with hx
  have hyL : ∀ τ, y τ (Fin.last L) = w (Fin.last L) + τ • u := fun τ => Function.update_self _ _ _
  have hy' : ∀ τ j, j ≠ Fin.last L → y τ j = w j := fun τ j hj => Function.update_of_ne hj _ _
  have hx0 : ∀ τ, x τ 0 = w 0 + τ • v := fun τ => Function.update_self _ _ _
  have hx' : ∀ τ j, j ≠ 0 → x τ j = w j := fun τ j hj => Function.update_of_ne hj _ _
  have hxy : ∀ τ j, j ≠ 0 → j ≠ Fin.last L → x τ j ⬝ᵥ y τ j = 1 := fun τ j h1 h2 => by rw [hx' τ j h1, hy' τ j h2, hw]
  -- the direction
  set X : Layers h := fun l => if h0 : l.castSucc = 0 then (if l.succ = Fin.last L then 0 else
      Matrix.vecMulVec (w l.succ) (pre (chainW w w) l.castSucc *ᵥ v))
    else if h1 : l.succ = Fin.last L then Matrix.vecMulVec ((suf (chainW w w) l.succ)ᵀ *ᵥ u) (w l.castSucc) else 0 with hX
  have hnot : ∀ l : Fin L, l.castSucc = 0 → l.succ ≠ Fin.last L := fun l h1 h2 => by
    have a1 := congrArg Fin.val h1; have a2 := congrArg Fin.val h2
    simp at a1 a2; omega
  have hX0 : ∀ l : Fin L, l.castSucc = 0 → lay X l = Matrix.vecMulVec (w l.succ) (pre (chainW w w) l.castSucc *ᵥ v) := fun l h0 =>
    (dite_eq_left h0).trans (ite_eq_right (hnot l h0))
  have hX1 : ∀ l : Fin L, ¬ l.castSucc = 0 → l.succ = Fin.last L → lay X l = Matrix.vecMulVec ((suf (chainW w w) l.succ)ᵀ *ᵥ u) (w l.castSucc) :=
    fun l h0 h1 => (dite_eq_right h0).trans (dite_eq_left h1)
  have hXm : ∀ l : Fin L, ¬ l.castSucc = 0 → ¬ l.succ = Fin.last L → lay X l = 0 := fun l h0 h1 => (dite_eq_right h0).trans (dite_eq_right h1)
  -- dependent rewriting at the two ends
  have pre0 : ∀ (W : Layers h) (j : Fin (L + 1)) (hj : j = 0) (z : (j : Fin (L + 1)) → Fin (h j) → ℝ), pre W j *ᵥ z 0 = z j := by
    rintro W j rfl z; rw [pre_zero, Matrix.one_mulVec]
  have sufL : ∀ (W : Layers h) (j : Fin (L + 1)) (hj : j = Fin.last L) (z : (j : Fin (L + 1)) → Fin (h j) → ℝ), (suf W j)ᵀ *ᵥ z (Fin.last L) = z j := by
    rintro W j rfl z; rw [suf_last, Matrix.transpose_one, Matrix.one_mulVec]
  have pre0' : ∀ (W W' : Layers h) (j : Fin (L + 1)) (hj : j = 0), pre W j = pre W' j := by
    rintro W W' j rfl; rw [pre_zero, pre_zero]
  have sufL' : ∀ (W W' : Layers h) (j : Fin (L + 1)) (hj : j = Fin.last L), suf W j = suf W' j := by
    rintro W W' j rfl; rw [suf_last, suf_last]
  have hW : ∀ τ : ℝ, chainW w w + τ • X = chainW (y τ) (x τ) := fun τ => by
    funext l
    change Matrix.vecMulVec (w l.succ) (w l.castSucc) + τ • lay X l = Matrix.vecMulVec (y τ l.succ) (x τ l.castSucc)
    by_cases h0 : l.castSucc = 0
    · have e1 := hX0 l h0
      have e2 : x τ l.castSucc = w l.castSucc + τ • (pre (chainW w w) l.castSucc *ᵥ v) := by
        rw [← pre0 (chainW w w) _ h0 (x τ), hx0, Matrix.mulVec_add, Matrix.mulVec_smul, pre0 _ _ h0]
      rw [e1, hy' τ _ (hnot l h0), e2, Matrix.vecMulVec_add, Matrix.vecMulVec_smul]
    · by_cases h1 : l.succ = Fin.last L
      · have e1 := hX1 l h0 h1
        have e2 : y τ l.succ = w l.succ + τ • ((suf (chainW w w) l.succ)ᵀ *ᵥ u) := by
          rw [← sufL (chainW w w) _ h1 (y τ), hyL, Matrix.mulVec_add, Matrix.mulVec_smul, sufL _ _ h1]
        rw [e1, hx' τ _ h0, e2, Matrix.add_vecMulVec, Matrix.smul_vecMulVec]
      · have e1 := hXm l h0 h1
        rw [e1, hy' τ _ h1, hx' τ _ h0, smul_zero, add_zero]
  -- the gradients along the line
  have hends : ∀ τ : ℝ, y τ (Fin.last L) ⬝ᵥ (M *ᵥ x τ 0) = c + τ ^ 2 * s := fun τ => by
    rw [hyL, hx0, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h3]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hw, hu, huw, dotProduct_comm u]
    ring
  have hgr : ∀ (τ : ℝ) (l : Fin L), grad M (chainW w w + τ • X) l =
      if l.castSucc = 0 ∨ l.succ = Fin.last L then c • lay (chainW w w) l + (τ * s) • lay X l else (c + τ ^ 2 * s) • lay (chainW w w) l := fun τ l => by
    rw [hW, grad_chainW (hxy τ)]
    have e0 : lay (chainW w w) l = Matrix.vecMulVec (w l.succ) (w l.castSucc) := rfl
    by_cases h0 : l.castSucc = 0
    · have e1 := hX0 l h0
      rw [dite_eq_left h0, dite_eq_right (hnot l h0), ite_eq_left (Or.inl h0), e0, e1, hx' τ _ (Fin.succ_ne_zero l), pre0' _ (chainW w w) _ h0,
        hyL, Matrix.mulVec_add, Matrix.mulVec_smul, h2, h4, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        pre0 _ _ h0, Matrix.vecMulVec_add, Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, smul_smul]
    · by_cases h1' : l.succ = Fin.last L
      · have e1 := hX1 l h0 h1'
        rw [dite_eq_right h0, dite_eq_left h1', ite_eq_left (Or.inr h1'), e0, e1, hy' τ _ (Fin.castSucc_lt_last l).ne, sufL' _ (chainW w w) _ h1',
          hx0, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h3, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          sufL _ _ h1', Matrix.add_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec, smul_smul]
      · rw [dite_eq_right h0, dite_eq_right h1', ite_eq_right (not_or.2 ⟨h0, h1'⟩), hends, hx' τ _ (Fin.succ_ne_zero l), hy' τ _ (Fin.castSucc_lt_last l).ne, e0]
  have hXmid : ∀ l : Fin L, ¬ (l.castSucc = 0 ∨ l.succ = Fin.last L) → X l = 0 := fun l h1 => by
    obtain ⟨a1, a2⟩ := not_or.1 h1
    exact hXm l a1 a2
  -- lengths at the two ends
  have hXX : ∀ l : Fin L, l.castSucc = 0 ∨ l.succ = Fin.last L → ∀ τ : ℝ, ∃ (a : Fin (h l.succ) → ℝ) (b : Fin (h l.castSucc) → ℝ),
      c • lay (chainW w w) l + (τ * s) • lay X l = Matrix.vecMulVec a b ∧ (a ⬝ᵥ a) * (b ⬝ᵥ b) = √(c ^ 2 + (τ * s) ^ 2) ^ 2 ∧ (a ⬝ᵥ a = 1 ∨ b ⬝ᵥ b = 1) := by
    intro l hl τ
    have e0 : lay (chainW w w) l = Matrix.vecMulVec (w l.succ) (w l.castSucc) := rfl
    rw [Real.sq_sqrt (by positivity)]
    by_cases h0 : l.castSucc = 0
    · have e1 := hX0 l h0
      have e2 : ∀ (j : Fin (L + 1)) (hj : j = 0), (c • w j + (τ * s) • (pre (chainW w w) j *ᵥ v)) ⬝ᵥ (c • w j + (τ * s) • (pre (chainW w w) j *ᵥ v)) = c ^ 2 + (τ * s) ^ 2 := by
        rintro j rfl
        rw [pre_zero, Matrix.one_mulVec]
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hw, hv, hvw, dotProduct_comm v]
        ring
      refine ⟨w l.succ, c • w l.castSucc + (τ * s) • (pre (chainW w w) l.castSucc *ᵥ v), ?_, by rw [hw, one_mul]; exact e2 _ h0, Or.inl (hw _)⟩
      · rw [e0, e1, Matrix.vecMulVec_add, Matrix.vecMulVec_smul, Matrix.vecMulVec_smul]
    · have h1' := hl.resolve_left h0
      have e1 := hX1 l h0 h1'
      have e2 : ∀ (j : Fin (L + 1)) (hj : j = Fin.last L), (c • w j + (τ * s) • ((suf (chainW w w) j)ᵀ *ᵥ u)) ⬝ᵥ (c • w j + (τ * s) • ((suf (chainW w w) j)ᵀ *ᵥ u)) = c ^ 2 + (τ * s) ^ 2 := by
        rintro j rfl
        rw [suf_last, Matrix.transpose_one, Matrix.one_mulVec]
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hw, hu, huw, dotProduct_comm u]
        ring
      refine ⟨c • w l.succ + (τ * s) • ((suf (chainW w w) l.succ)ᵀ *ᵥ u), w l.castSucc, ?_, by rw [hw, mul_one]; exact e2 _ h1', Or.inr (hw _)⟩
      · rw [e0, e1, Matrix.add_vecMulVec, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec]
  refine ⟨X, fun h0 => ?_, ?_, ?_⟩
  · -- compare the lengths at `τ = 1`
    set l₀ : Fin L := ⟨0, by omega⟩ with hl₀
    have h5 : l₀.castSucc = 0 := rfl
    obtain ⟨a, b, a1, a2, -⟩ := hXX l₀ (Or.inl h5) 1
    have a3 : lay X l₀ = 0 := by rw [h0]; rfl
    rw [a3, smul_zero, add_zero] at a1
    have a4 := congrArg (fun A => frob A A) a1
    simp only [frob_smul_left, frob_smul_right] at a4
    rw [frob_vecMulVec, a2, show lay (chainW w w) l₀ = Matrix.vecMulVec (w l₀.succ) (w l₀.castSucc) from rfl, frob_vecMulVec, hw, hw,
      Real.sq_sqrt (by positivity)] at a4
    nlinarith
  · have g1 := line_deriv hT X
    have g2 : HasDerivAt (fun τ : ℝ => (fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then (√(c ^ 2 + (τ * s) ^ 2))⁻¹ • (c • chainW w w l + (τ * s) • X l)
        else chainW w w l : Layers h)) ((s / c) • X) 0 := by
      refine hasDerivAt_pi.2 fun l => ?_
      by_cases hl : l.castSucc = 0 ∨ l.succ = Fin.last L
      · simp only [hl, ite_true]
        have b1 : HasDerivAt (fun τ : ℝ => c ^ 2 + (τ * s) ^ 2) 0 0 := by
          have := ((((hasDerivAt_id (0 : ℝ)).mul_const s).fun_pow 2).const_add (c ^ 2))
          convert this using 1; simp only [id, zero_mul]; norm_num
        have b2 : HasDerivAt (fun τ : ℝ => (√(c ^ 2 + (τ * s) ^ 2))⁻¹) 0 0 := by
          have := (b1.sqrt (by simp [hc.ne'])).fun_inv (by simp [Real.sqrt_sq hc.le, hc.ne'])
          convert this using 1; simp
        have b3 : HasDerivAt (fun τ : ℝ => c • chainW w w l + (τ * s) • X l) (s • X l) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).smul_const (X l)).const_add (c • chainW w w l)
        have b4 := b2.fun_smul b3
        convert b4 using 1
        simp [Real.sqrt_sq hc.le, smul_smul, div_eq_inv_mul]
      · simp only [hl, ite_false, Pi.smul_apply, hXmid l hl, smul_zero]
        exact hasDerivAt_const _ _
    have g3 : (fun τ : ℝ => dirL p M (chainW w w + τ • X)) = fun τ : ℝ => (fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then
        (√(c ^ 2 + (τ * s) ^ 2))⁻¹ • (c • chainW w w l + (τ * s) • X l) else chainW w w l : Layers h) := by
      funext τ l
      change sdir p (grad M (chainW w w + τ • X) l) = _
      rw [hgr]
      by_cases hl : l.castSucc = 0 ∨ l.succ = Fin.last L
      · simp only [hl, ite_true]
        obtain ⟨a, b, a1, a2, a3⟩ := hXX l hl τ
        rw [a1, sdir_rank_one' hp (Real.sqrt_pos.2 (by positivity)) a2 a3, ← a1]
        rfl
      · simp only [hl, ite_false]
        exact sdir_rank_one hp (hw _) (hw _) (by positivity)
    rw [g3] at g1
    exact g1.unique g2
  · have g1 := line_deriv (hasFDerivAt_gradL M (chainW w w)) X
    have g2 : HasDerivAt (fun τ : ℝ => (fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then c • chainW w w l + (τ * s) • X l
        else (c + τ ^ 2 * s) • chainW w w l : Layers h)) (s • X) 0 := by
      refine hasDerivAt_pi.2 fun l => ?_
      by_cases hl : l.castSucc = 0 ∨ l.succ = Fin.last L
      · simp only [hl, ite_true]
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).smul_const (X l)).const_add (c • chainW w w l)
      · simp only [hl, ite_false, Pi.smul_apply, hXmid l hl, smul_zero]
        have b1 : HasDerivAt (fun τ : ℝ => c + τ ^ 2 * s) 0 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const s).const_add c
          convert this using 1; simp only [id]; norm_num
        simpa using b1.smul_const (chainW w w l)
    have g3 : (fun τ : ℝ => gradL M (chainW w w + τ • X)) = fun τ : ℝ => (fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then
        c • chainW w w l + (τ * s) • X l else (c + τ ^ 2 * s) • chainW w w l : Layers h) := by
      funext τ l
      have := hgr τ l
      by_cases hl : l.castSucc = 0 ∨ l.succ = Fin.last L
      · simp only [hl, ite_true] at this ⊢; exact this
      · simp only [hl, ite_false] at this ⊢; exact this
    rw [g3] at g1
    rw [g1.unique g2, map_smul, _root_.smul_apply, smul_eq_mul]

end SchattenSteepestFlowDeepLinearNetworksEscapes
