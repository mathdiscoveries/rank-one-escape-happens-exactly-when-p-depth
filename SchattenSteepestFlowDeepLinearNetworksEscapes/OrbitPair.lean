/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.CriticalSet
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Sweep
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Cutoff
public import SchattenSteepestFlowDeepLinearNetworksEscapes.AlignMax

/-!
# Orthogonal maps between frames of singular vectors

For positive depth, two orthonormal singular frames of `M` with the same nonzero target singular data `d`
are carried to each other by layerwise orthogonal matrices whose endpoint maps `G`, `H` satisfy `G M = M H`.
The proof composes reflections, one for every pair of vectors. This gives the frame comparison used in the
orbit argument of Lemma 5.1 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {m n k : ℕ}

/-- The reflection that exchanges two vectors of equal length with difference `a`. -/
def hh (a : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := 1 - (2 * (a ⬝ᵥ a)⁻¹) • Matrix.vecMulVec a a

theorem hh_mulVec (a x : Fin m → ℝ) : hh a *ᵥ x = x - (2 * (a ⬝ᵥ a)⁻¹ * (a ⬝ᵥ x)) • a := by
  rw [hh, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem hh_transpose (a : Fin m → ℝ) : (hh a)ᵀ = hh a := by
  rw [hh, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

theorem hh_mul_self (a : Fin m → ℝ) : (hh a)ᵀ * hh a = 1 := by
  rw [hh_transpose]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hh_mulVec a (hh a *ᵥ _), hh_mulVec]
  set x : Fin m → ℝ := Pi.single i 1
  by_cases h0 : a ⬝ᵥ a = 0
  · simp [h0]
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_sub, ← add_smul]
    have : 2 * (a ⬝ᵥ a)⁻¹ * (a ⬝ᵥ x) + 2 * (a ⬝ᵥ a)⁻¹ * (a ⬝ᵥ x - 2 * (a ⬝ᵥ a)⁻¹ * (a ⬝ᵥ x) * (a ⬝ᵥ a)) = 0 := by
      field_simp; ring
    rw [this, zero_smul, sub_zero]

theorem dotProduct_self_eq_zero' {a : Fin m → ℝ} (h : a ⬝ᵥ a = 0) : a = 0 := dotProduct_self_eq_zero.1 h

theorem hh_swap {x y : Fin m → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) : hh (x - y) *ᵥ x = y := by
  rw [hh_mulVec]
  by_cases h0 : (x - y) ⬝ᵥ (x - y) = 0
  · have h1 := dotProduct_self_eq_zero' h0
    rw [h1, smul_zero, sub_zero]; exact sub_eq_zero.1 h1
  · have h1 : (x - y) ⬝ᵥ (x - y) = 2 * ((x - y) ⬝ᵥ x) := by
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, ← h, dotProduct_comm y x]; ring
    have h2 : 2 * ((x - y) ⬝ᵥ (x - y))⁻¹ * ((x - y) ⬝ᵥ x) = 1 := by
      have h3 : (x - y) ⬝ᵥ x ≠ 0 := fun h4 => h0 (by rw [h1, h4, mul_zero])
      rw [h1]; field_simp
    rw [h2, one_smul]; abel

theorem hh_fix {a x : Fin m → ℝ} (h : a ⬝ᵥ x = 0) : hh a *ᵥ x = x := by rw [hh_mulVec, h, mul_zero, zero_smul, sub_zero]

theorem hh_intertwine {M : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ} {d : ℝ} (h1 : M *ᵥ b = d • a)
    (h2 : Mᵀ *ᵥ a = d • b) (h3 : a ⬝ᵥ a = b ⬝ᵥ b) : hh a * M = M * hh b := by
  rw [hh, hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, h1, h3]
  congr 2
  have h4 : a ᵥ* M = d • b := by rw [← Matrix.mulVec_transpose, h2]
  rw [h4, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]

/-- **Lemma 5.1, the pair at the two ends of the network.** -/
theorem exists_orbit_pair {M : Matrix (Fin m) (Fin n) ℝ} {d : Fin k → ℝ} {A A' : Matrix (Fin m) (Fin k) ℝ}
    {B B' : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hA' : A'ᵀ * A' = 1) (hB' : B'ᵀ * B' = 1)
    (hd : ∀ i, d i ≠ 0)
    (h1 : M * B = A * Matrix.diagonal d) (h2 : Mᵀ * A = B * Matrix.diagonal d) (h1' : M * B' = A' * Matrix.diagonal d)
    (h2' : Mᵀ * A' = B' * Matrix.diagonal d) :
    ∃ (G : Matrix (Fin m) (Fin m) ℝ) (H : Matrix (Fin n) (Fin n) ℝ), Gᵀ * G = 1 ∧ Hᵀ * H = 1 ∧ G * A = A' ∧ H * B = B' ∧
      G * M = M * H := by
  -- the columns
  have col : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin a) (Fin k) ℝ) (Z : Matrix (Fin b) (Fin k) ℝ),
      X * Z = Y * Matrix.diagonal d → ∀ i, X *ᵥ (fun r => Z r i) = d i • fun r => Y r i := by
    intro a b X Y Z h i
    funext r
    have := congrFun (congrFun h r) i
    rw [Matrix.mul_diagonal] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, ← this]; rfl
  have orth : ∀ {a : ℕ} (X : Matrix (Fin a) (Fin k) ℝ), Xᵀ * X = 1 → ∀ i j, (fun r => X r i) ⬝ᵥ (fun r => X r j) = if i = j then 1 else 0 := by
    intro a X h i j
    have := congrFun (congrFun h i) j
    rw [Matrix.one_apply] at this
    rw [← this]; rfl
  have key : ∀ c : ℕ, c ≤ k → ∃ (G : Matrix (Fin m) (Fin m) ℝ) (H : Matrix (Fin n) (Fin n) ℝ), Gᵀ * G = 1 ∧ Hᵀ * H = 1 ∧
      G * M = M * H ∧ ∀ i : Fin k, (i : ℕ) < c → (G *ᵥ (fun r => A r i) = fun r => A' r i) ∧ (H *ᵥ (fun r => B r i) = fun r => B' r i) := by
    intro c
    induction c with
    | zero => exact fun _ => ⟨1, 1, by simp, by simp, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ c ih =>
      intro hc
      obtain ⟨G, H, hG, hH, hGH, hi⟩ := ih (by omega)
      set i₀ : Fin k := ⟨c, by omega⟩ with hi₀
      have dG : ∀ x y, (G *ᵥ x) ⬝ᵥ (G *ᵥ y) = x ⬝ᵥ y := fun x y => by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
      have dH : ∀ x y, (H *ᵥ x) ⬝ᵥ (H *ᵥ y) = x ⬝ᵥ y := fun x y => by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
      have hGH' : Mᵀ * G = H * Mᵀ := by
        have hH' : H * Hᵀ = 1 := mul_eq_one_comm.1 hH
        have hG' : G * Gᵀ = 1 := mul_eq_one_comm.1 hG
        have h3 := congrArg Matrix.transpose hGH
        rw [Matrix.transpose_mul, Matrix.transpose_mul] at h3
        calc Mᵀ * G = (H * Hᵀ) * Mᵀ * G := by rw [hH', Matrix.one_mul]
          _ = H * (Hᵀ * Mᵀ) * G := by rw [Matrix.mul_assoc H]
          _ = H * Mᵀ * (Gᵀ * G) := by rw [← h3]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hG, Matrix.mul_one]
      set u := G *ᵥ (fun r => A r i₀) with hu
      set v := H *ᵥ (fun r => B r i₀) with hv
      set u' : Fin m → ℝ := fun r => A' r i₀ with hu'
      set v' : Fin n → ℝ := fun r => B' r i₀ with hv'
      have m1 : M *ᵥ v = d i₀ • u := by
        rw [hv, Matrix.mulVec_mulVec, ← hGH, ← Matrix.mulVec_mulVec, col M A B h1, Matrix.mulVec_smul]
      have m2 : Mᵀ *ᵥ u = d i₀ • v := by
        rw [hu, Matrix.mulVec_mulVec, hGH', ← Matrix.mulVec_mulVec, col Mᵀ B A h2, Matrix.mulVec_smul]
      have m1' : M *ᵥ v' = d i₀ • u' := col M A' B' h1' i₀
      have m2' : Mᵀ *ᵥ u' = d i₀ • v' := col Mᵀ B' A' h2' i₀
      have nu : u ⬝ᵥ u = 1 := by rw [hu, dG, orth A hA]; simp
      have nv : v ⬝ᵥ v = 1 := by rw [hv, dH, orth B hB]; simp
      have nu' : u' ⬝ᵥ u' = 1 := by rw [hu', orth A' hA']; simp
      have nv' : v' ⬝ᵥ v' = 1 := by rw [hv', orth B' hB']; simp
      have hcross : u ⬝ᵥ u' = v ⬝ᵥ v' := by
        have h3 : (M *ᵥ v) ⬝ᵥ u' = v ⬝ᵥ (Mᵀ *ᵥ u') := by
          rw [Matrix.mulVec_transpose, dotProduct_comm v, ← Matrix.dotProduct_mulVec, dotProduct_comm]
        rw [m1, m2', smul_dotProduct, dotProduct_smul] at h3
        exact mul_left_cancel₀ (hd i₀) h3
      have hlen : (u - u') ⬝ᵥ (u - u') = (v - v') ⬝ᵥ (v - v') := by
        simp only [dotProduct_sub, sub_dotProduct]
        rw [nu, nv, nu', nv', dotProduct_comm u' u, dotProduct_comm v' v, hcross]
      refine ⟨hh (u - u') * G, hh (v - v') * H, orth_mul (hh_mul_self _) hG, orth_mul (hh_mul_self _) hH, ?_, fun i hic => ?_⟩
      · rw [Matrix.mul_assoc, hGH, ← Matrix.mul_assoc, hh_intertwine (d := d i₀) (b := v - v') ?_ ?_ hlen, Matrix.mul_assoc]
        · rw [Matrix.mulVec_sub, m1, m1', smul_sub]
        · rw [Matrix.mulVec_sub, m2, m2', smul_sub]
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hic with h3 | h3
        · have hne : i ≠ i₀ := fun h4 => by rw [h4] at h3; exact lt_irrefl _ h3
          obtain ⟨g1, g2⟩ := hi i h3
          refine ⟨?_, ?_⟩
          · rw [hh_fix, g1]
            rw [sub_dotProduct]
            nth_rewrite 1 [hu]
            rw [dG, g1, orth A hA, orth A' hA', ite_eq_right (Ne.symm hne)]; simp
          · rw [hh_fix, g2]
            rw [sub_dotProduct]
            nth_rewrite 1 [hv]
            rw [dH, g2, orth B hB, orth B' hB', ite_eq_right (Ne.symm hne)]; simp
        · have h4 : i = i₀ := Fin.ext h3
          subst h4
          exact ⟨hh_swap (nu.trans nu'.symm), hh_swap (nv.trans nv'.symm)⟩
  obtain ⟨G, H, hG, hH, hGH, hi⟩ := key k le_rfl
  refine ⟨G, H, hG, hH, ?_, ?_, hGH⟩
  · ext r i; exact congrFun (hi i i.2).1 r
  · ext r i; exact congrFun (hi i i.2).2 r

/-- The same for a single orthonormal frame. -/
theorem exists_orbit_single {A A' : Matrix (Fin m) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hA' : A'ᵀ * A' = 1) :
    ∃ G : Matrix (Fin m) (Fin m) ℝ, Gᵀ * G = 1 ∧ G * A = A' := by
  obtain ⟨G, H, hG, hH, h1, h2, -⟩ := exists_orbit_pair (M := 1) (d := fun _ => 1) hA hA hA' hA' (fun _ => one_ne_zero)
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨G, hG, h1⟩

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Transitivity on singular frames with fixed nonzero target singular data, a step in Lemma 5.1. -/
theorem exists_orbit (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    {Q Q' : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (hQ' : IsSingularFrame M d Q') :
    ∃ g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ, (∀ j, (g j)ᵀ * g j = 1) ∧ (∀ j, g j * Q j = Q' j) ∧
      g (Fin.last L) * M = M * g 0 := by
  obtain ⟨G, H, hG, hH, h1, h2, h3⟩ := exists_orbit_pair (hQ.1 _) (hQ.1 _) (hQ'.1 _) (hQ'.1 _) hd hQ.2.1 hQ.2.2 hQ'.2.1 hQ'.2.2
  choose g hg1 hg2 using fun j => exists_orbit_single (hQ.1 j) (hQ'.1 j)
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  refine ⟨Function.update (Function.update g 0 H) (Fin.last L) G, fun j => ?_, fun j => ?_, ?_⟩
  · by_cases hj : j = Fin.last L
    · subst hj; simpa using hG
    · rw [Function.update_of_ne hj]
      by_cases hj0 : j = 0
      · subst hj0; simpa using hH
      · rw [Function.update_of_ne hj0]; exact hg1 j
  · by_cases hj : j = Fin.last L
    · subst hj; simpa using h1
    · rw [Function.update_of_ne hj]
      by_cases hj0 : j = 0
      · subst hj0; simpa using h2
      · rw [Function.update_of_ne hj0]; exact hg2 j
  · rw [Function.update_self, Function.update_of_ne h0, Function.update_self]; exact h3

/-- The action of a tuple of matrices on the weights. -/
def act (g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ) (W : Layers h) : Layers h :=
  fun l i j => (g l.succ * lay W l * (g l.castSucc)ᵀ) i j

variable {g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ}

theorem lay_act (W : Layers h) (l : Fin L) : lay (act g W) l = g l.succ * lay W l * (g l.castSucc)ᵀ := rfl

theorem pre_act (hg : ∀ j, (g j)ᵀ * g j = 1) (W : Layers h) (k : Fin (L + 1)) : pre (act g W) k * g 0 = g k * pre W k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [pre_succ, pre_succ, Matrix.mul_assoc, ih, lay_act]
    calc _ = g l.succ * lay W l * ((g l.castSucc)ᵀ * g l.castSucc) * pre W l.castSucc := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_one, Matrix.mul_assoc]

theorem suf_act (hg : ∀ j, (g j)ᵀ * g j = 1) (W : Layers h) (k : Fin (L + 1)) :
    suf (act g W) k * g k = g (Fin.last L) * suf W k := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast l ih =>
    rw [suf_castSucc, suf_castSucc, lay_act]
    calc _ = suf (act g W) l.succ * g l.succ * lay W l * ((g l.castSucc)ᵀ * g l.castSucc) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_one, ih, Matrix.mul_assoc]

theorem grad_act {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hg : ∀ j, (g j)ᵀ * g j = 1)
    (hM : g (Fin.last L) * M = M * g 0) (W : Layers h) (l : Fin L) :
    grad M (act g W) l = g l.succ * grad M W l * (g l.castSucc)ᵀ := by
  have hg' : ∀ j, g j * (g j)ᵀ = 1 := fun j => mul_eq_one_comm.1 (hg j)
  have h1 : (suf (act g W) l.succ)ᵀ = g l.succ * (suf W l.succ)ᵀ * (g (Fin.last L))ᵀ := by
    have h2 : suf (act g W) l.succ = g (Fin.last L) * suf W l.succ * (g l.succ)ᵀ := by
      rw [← suf_act hg, Matrix.mul_assoc, hg', Matrix.mul_one]
    rw [h2]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h3 : (pre (act g W) l.castSucc)ᵀ = g 0 * (pre W l.castSucc)ᵀ * (g l.castSucc)ᵀ := by
    have h2 : pre (act g W) l.castSucc = g l.castSucc * pre W l.castSucc * (g 0)ᵀ := by
      rw [← pre_act hg, Matrix.mul_assoc, hg', Matrix.mul_one]
    rw [h2]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h4 : (g (Fin.last L))ᵀ * M * g 0 = M := by rw [Matrix.mul_assoc, ← hM, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  rw [grad, grad, h1, h3]
  calc _ = g l.succ * (suf W l.succ)ᵀ * ((g (Fin.last L))ᵀ * M * g 0) * (pre W l.castSucc)ᵀ * (g l.castSucc)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]; simp only [Matrix.mul_assoc]

theorem frob_conj {R : Matrix (Fin m) (Fin m) ℝ} {R' : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hR' : R'ᵀ * R' = 1)
    (A B : Matrix (Fin m) (Fin n) ℝ) : frob (R * A * R'ᵀ) (R * B * R'ᵀ) = frob A B := by
  rw [frob_mul_right, Matrix.transpose_transpose, Matrix.mul_assoc _ _ R', hR', Matrix.mul_one, frob_mul_left, ← Matrix.mul_assoc,
    hR, Matrix.one_mul]

theorem sdir_conj {p : ℝ≥0} (hp : 1 < p) {R : Matrix (Fin m) (Fin m) ℝ} {R' : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1)
    (hR' : R'ᵀ * R' = 1) (G : Matrix (Fin m) (Fin n) ℝ) : sdir p (R * G * R'ᵀ) = R * sdir p G * R'ᵀ := by
  obtain ⟨-, U, V, hU, hV, h1, -, h2⟩ := svdK_spec G
  have ha : ∀ i : Fin (svdK G), 0 ≤ sval G i := fun i => sval_nonneg _ _
  have e1 : sdir p G = _ := (congrArg (sdir (p : ℝ≥0∞)) h2).trans (sdir_dec hp hU hV ha)
  have e2 : R * G * R'ᵀ = dec (R * U) (fun i : Fin (svdK G) => sval G i) (R' * V) := by
    conv_lhs => rw [h2]
    exact conj_dec _ _ _ _ _
  rw [e2, sdir_dec hp (orth_mul hR hU) (orth_mul hR' hV) ha, e1, Matrix.mul_smul, Matrix.smul_mul, conj_dec]

theorem dirL_act {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hg : ∀ j, (g j)ᵀ * g j = 1)
    (hM : g (Fin.last L) * M = M * g 0) (W : Layers h) : dirL p M (act g W) = act g (dirL p M W) := by
  funext l
  have h1 : sdir p (grad M (act g W) l) = g l.succ * sdir p (grad M W l) * (g l.castSucc)ᵀ := by
    rw [grad_act hg hM, sdir_conj hp (hg _) (hg _)]
  exact h1

/-- The action as a continuous linear map. -/
def actL (g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ) : Layers h →L[ℝ] Layers h :=
  LinearMap.toContinuousLinearMap
    { toFun := act g
      map_add' := fun W W' => by
        funext l i j
        have : lay (W + W') l = lay W l + lay W' l := rfl
        simp only [act, this, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun a W => by
        funext l i j
        have : lay (a • W) l = a • lay W l := rfl
        simp only [act, this, Matrix.mul_smul, Matrix.smul_mul]; rfl }

theorem actL_apply (W : Layers h) : actL g W = act g W := rfl

theorem act_act_transpose (hg : ∀ j, (g j)ᵀ * g j = 1) (W : Layers h) : act g (act (fun j => (g j)ᵀ) W) = W := by
  have hg' : ∀ j, g j * (g j)ᵀ = 1 := fun j => mul_eq_one_comm.1 (hg j)
  funext l i j
  have h1 : lay (act g (act (fun j => (g j)ᵀ) W)) l = lay W l := by
    rw [lay_act, lay_act, Matrix.transpose_transpose]
    calc _ = (g l.succ * (g l.succ)ᵀ) * lay W l * (g l.castSucc * (g l.castSucc)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg', hg', Matrix.one_mul, Matrix.mul_one]
  exact congrFun (congrFun h1 i) j

theorem act_diagLayers {Q Q' : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : ∀ j, g j * Q j = Q' j)
    (w : Fin L → Fin k → ℝ) : act g (diagLayers Q w) = diagLayers Q' w := by
  funext l i j
  have h1 : lay (act g (diagLayers Q w)) l = lay (diagLayers Q' w) l := by
    rw [lay_act, lay_diagLayers, lay_diagLayers, conj_dec, hQ, hQ]
  exact congrFun (congrFun h1 i) j

/-- The eigenvalues of the linearised velocity are the same on an orbit. -/
theorem eigen_act {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hg : ∀ j, (g j)ᵀ * g j = 1)
    (hM : g (Fin.last L) * M = M * g 0) {y : Layers h} {T T' : Layers h →L[ℝ] Layers h}
    (hT : HasFDerivAt (fun W => dirL p M W) T y) (hT' : HasFDerivAt (fun W => dirL p M W) T' (act g y)) {μ : ℝ} {a : Layers h}
    (ha : T' a = μ • a) (ha0 : a ≠ 0) : ∃ b : Layers h, b ≠ 0 ∧ T b = μ • b := by
  have h1 : HasFDerivAt (fun W => dirL p M (act g W)) (T'.comp (actL g)) y := hT'.comp y (actL g).hasFDerivAt
  have h2 : HasFDerivAt (fun W => act g (dirL p M W)) ((actL g).comp T) y := (actL g).hasFDerivAt.comp y hT
  have h3 : T'.comp (actL g) = (actL g).comp T := h1.unique (by simp only [dirL_act hp hg hM]; exact h2)
  have hinj : ∀ x y : Layers h, act g x = act g y → x = y := fun x y hxy => by
    have h4 : ∀ x : Layers h, act (fun j => (g j)ᵀ) (act g x) = x := fun x => by
      have := act_act_transpose (g := fun j => (g j)ᵀ) (fun j => by
        rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (hg j)) x
      simpa only [Matrix.transpose_transpose] using this
    rw [← h4 x, hxy, h4]
  refine ⟨act (fun j => (g j)ᵀ) a, fun h0 => ha0 ?_, hinj _ _ ?_⟩
  · rw [← act_act_transpose hg a, h0]; exact (actL g).map_zero
  · have h4 := congrArg (fun A : Layers h →L[ℝ] Layers h => A (act (fun j => (g j)ᵀ) a)) h3
    simp only [ContinuousLinearMap.comp_apply, actL_apply, act_act_transpose hg] at h4
    rw [← h4, ha, ← actL_apply, map_smul, actL_apply, act_act_transpose hg]

end SchattenSteepestFlowDeepLinearNetworksEscapes
