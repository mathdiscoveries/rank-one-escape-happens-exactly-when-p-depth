/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import SchattenSteepestFlowDeepLinearNetworksEscapes.OrbitPair
public import SchattenSteepestFlowDeepLinearNetworksEscapes.SymForm

/-!
# An eigenvalue at critical weights with at least two positive singular values

Part 1 of Lemma 5.3 of the written proof, for `L ≥ 2` and finite `p > 1`: suppose the early velocity is
differentiable at the normalized critical tuple `Q_l diag(σ) Q_{l-1}ᵀ` with at least two positive entries
`σ_i` in the stated singular frame. Varying the entries `σ_i` together across layers gives an eigenvector of
the derivative with eigenvalue `(L - 1) / (p - 1)` (which exceeds `1` when `p < L`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k : ℕ}

/-- The weights `diagLayers Q w` depend linearly on `w`. -/
def diagL (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : (Fin k → ℝ) →L[ℝ] Layers h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => diagLayers Q fun _ => w
      map_add' := fun w w' => by
        funext l i j
        have h1 : Matrix.diagonal (w + w') = Matrix.diagonal w + Matrix.diagonal w' := (Matrix.diagonal_add _ _).symm
        simp only [diagLayers, h1, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun a w => by
        funext l i j
        have h1 : Matrix.diagonal (a • w) = a • Matrix.diagonal w := Matrix.diagonal_smul _ _
        simp only [diagLayers, h1, Matrix.mul_smul, Matrix.smul_mul]; rfl }

theorem diagL_apply (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin k → ℝ) :
    diagL Q w = diagLayers Q fun _ => w := rfl

theorem ipL_diagL {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (a b : Fin k → ℝ) :
    ipL h (diagL Q a) (diagL Q b) = L * ∑ i, a i * b i := by
  rw [ipL_apply]
  simp only [diagL_apply, lay_diagLayers, frob_dec_same (hQ _) (hQ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The singular values of the velocity at the weights with the singular values `σ i (1 + τ w i)`. -/
def velS (p c : ℝ) (L : ℕ) (σ w : Fin k → ℝ) (τ : ℝ) (i : Fin k) : ℝ :=
  ((∑ i, (c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) ^ (p / (p - 1))) ^ (1 / p))⁻¹ *
    (c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) ^ (1 / (p - 1))

/-- The normalised powers that occur in the velocity, along a change of the singular values that keeps the sum of
the `p`-th powers to first order. -/
theorem hasDerivAt_normalised {p Λ c : ℝ} (hp : 1 < p) (hc : 0 < c) {L : ℕ} (hL : 1 ≤ L) (hΛ : Λ = ((L : ℝ) - 1) / (p - 1))
    {σ w : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) (hs : ∑ i, σ i ^ p = 1) (hw : ∑ i, σ i ^ p * w i = 0) (i : Fin k) :
    HasDerivAt (fun τ : ℝ => velS p c L σ w τ i) (Λ * (σ i * w i)) 0 := by
  have hp0 : p - 1 ≠ 0 := by linarith
  have hpp : p ≠ 0 := by linarith
  have hb : ∀ i, HasDerivAt (fun τ : ℝ => c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) (c * σ i ^ (p - 1) * ((L - 1 : ℝ) * w i)) 0 := by
    intro i
    have h1 : HasDerivAt (fun τ : ℝ => 1 + τ * w i) (w i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add 1
    have h2 := (h1.fun_pow (L - 1)).const_mul (c * σ i ^ (p - 1))
    convert h2 using 1
    rw [zero_mul, add_zero, one_pow, mul_one, Nat.cast_sub hL, Nat.cast_one]
  have hb0 : ∀ i, c * σ i ^ (p - 1) * (1 + 0 * w i) ^ (L - 1) = c * σ i ^ (p - 1) := fun i => by simp
  have hpos : ∀ i, 0 < c * σ i ^ (p - 1) := fun i => mul_pos hc (Real.rpow_pos_of_pos (hσ i) _)
  have hr : ∀ (e : ℝ) i, HasDerivAt (fun τ : ℝ => (c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) ^ e)
      ((c * σ i ^ (p - 1)) ^ e * (e * ((L - 1 : ℝ) * w i))) 0 := by
    intro e i
    have h1 := (hb i).rpow_const (p := e) (Or.inl (by rw [hb0]; exact (hpos i).ne'))
    convert h1 using 1
    rw [hb0, Real.rpow_sub_one (hpos i).ne']
    have h2 := (hpos i).ne'
    set z := c * σ i ^ (p - 1)
    field_simp
  have e1 : ∀ i, (c * σ i ^ (p - 1)) ^ (p / (p - 1)) = c ^ (p / (p - 1)) * σ i ^ p := fun i => by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le]
    congr 2; field_simp
  have e2 : (c * σ i ^ (p - 1)) ^ (1 / (p - 1)) = c ^ (1 / (p - 1)) * σ i := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le, mul_one_div_cancel hp0, Real.rpow_one]
  have hsum0 : ∑ i, (c * σ i ^ (p - 1) * (1 + 0 * w i) ^ (L - 1)) ^ (p / (p - 1)) = c ^ (p / (p - 1)) := by
    simp only [hb0, e1, ← Finset.mul_sum, hs, mul_one]
  have hS : HasDerivAt (fun τ : ℝ => ∑ i, (c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) ^ (p / (p - 1))) 0 0 := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hr (p / (p - 1)) i
    convert h1 using 1
    have h2 : ∀ i, (c * σ i ^ (p - 1)) ^ (p / (p - 1)) * (p / (p - 1) * ((L - 1 : ℝ) * w i)) =
        c ^ (p / (p - 1)) * (p / (p - 1)) * (L - 1) * (σ i ^ p * w i) := fun i => by rw [e1]; ring
    simp only [h2, ← Finset.mul_sum, hw, mul_zero]
  have hn : HasDerivAt (fun τ : ℝ => ((∑ i, (c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)) ^ (p / (p - 1))) ^ (1 / p))⁻¹) 0 0 := by
    have hcq : 0 < c ^ (p / (p - 1)) := Real.rpow_pos_of_pos hc _
    have h1 := (hS.rpow_const (p := 1 / p) (Or.inl (by rw [hsum0]; exact hcq.ne'))).fun_inv
      (by rw [hsum0]; exact (Real.rpow_pos_of_pos hcq _).ne')
    convert h1 using 1
    simp
  have h3 := hn.fun_mul (hr (1 / (p - 1)) i)
  simp only [velS]
  convert h3 using 1
  rw [zero_mul, zero_add, hsum0, ← Real.rpow_mul hc.le, e2]
  have h4 : p / (p - 1) * (1 / p) = 1 / (p - 1) := by field_simp
  have h5 : c ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [h4, hΛ]
  field_simp

/-- The diagonal coefficients of the gradients along the line. For positive `c` and `σ i` and for `τ` near `0`
they are positive, and then they are the nonzero singular values. -/
def graS (p c : ℝ) (L : ℕ) (σ w : Fin k → ℝ) (τ : ℝ) (i : Fin k) : ℝ := c * σ i ^ (p - 1) * (1 + τ * w i) ^ (L - 1)

section

variable {p : ℝ≥0} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {σ : Fin k → ℝ}
  {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ}

theorem line_grad (hL : 2 ≤ L) (hσ : ∀ i, 0 < σ i) (hQ : IsSingularFrame M (fun i => c * σ i ^ ((p : ℝ) - L)) Q) (w : Fin k → ℝ) (τ : ℝ) :
    gradL M (diagL Q σ + τ • diagL Q fun i => σ i * w i) = diagL Q (graS p c L σ w τ) := by
  have e : diagL Q σ + τ • diagL Q (fun i => σ i * w i) = diagLayers Q fun _ i => σ i * (1 + τ * w i) := by
    rw [← map_smul, ← map_add, diagL_apply]
    congr 1; funext _ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  have h1 : ∀ l, lay (gradL M (diagLayers Q fun _ i => σ i * (1 + τ * w i))) l = lay (diagL Q (graS p c L σ w τ)) l := fun l => by
    rw [lay_gradL, grad_diag hL hQ.1 hQ.2.1 hQ.2.2, diagL_apply, lay_diagLayers]
    congr 1; funext i
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin, mul_pow]
    have h1 : σ i ^ ((p : ℝ) - L) * σ i ^ (L - 1) = σ i ^ ((p : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hσ i), Nat.cast_sub (by omega), Nat.cast_one]; congr 1; ring
    rw [graS, ← h1]; ring
  exact funext h1

theorem line_dir (hL : 2 ≤ L) (hp : 1 < p) (hc : 0 < c) (hσ : ∀ i, 0 < σ i) (hQ : IsSingularFrame M (fun i => c * σ i ^ ((p : ℝ) - L)) Q)
    (w : Fin k → ℝ) :
    (fun τ : ℝ => dirL p M (diagL Q σ + τ • diagL Q fun i => σ i * w i)) =ᶠ[𝓝 0] fun τ => diagL Q (velS p c L σ w τ) := by
  have h4 : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i, 0 < 1 + τ * w i := eventually_all.2 fun i => by
    have h5 : ContinuousAt (fun τ : ℝ => 1 + τ * w i) 0 := by fun_prop
    exact h5.eventually (lt_mem_nhds (by simp))
  filter_upwards [h4] with τ hτ
  have ha : ∀ i, 0 ≤ graS p c L σ w τ i := fun i =>
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hσ i).le _)) (pow_nonneg (hτ i).le _)
  have h5 : ∀ l, lay (dirL p M (diagL Q σ + τ • diagL Q fun i => σ i * w i)) l = lay (diagL Q (velS p c L σ w τ)) l := fun l => by
    have h6 : lay (dirL p M (diagL Q σ + τ • diagL Q fun i => σ i * w i)) l = sdir p (lay (gradL M (diagL Q σ + τ • diagL Q fun i => σ i * w i)) l) := rfl
    rw [h6, line_grad hL hσ hQ, diagL_apply, lay_diagLayers, sdir_dec hp (hQ.1 _) (hQ.1 _) ha, ← dec_smul, diagL_apply, lay_diagLayers]
    rfl
  exact funext h5

/-- The change of the singular values that keeps the sum of the `p`-th powers to first order. -/
theorem exists_balanced (hk : 2 ≤ k) (hσ : ∀ i, 0 < σ i) (q : ℝ) :
    ∃ w : Fin k → ℝ, ∑ i, σ i ^ q * w i = 0 ∧ 0 < ∑ i, σ i * w i * (σ i * w i) := by
  set i₀ : Fin k := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin k := ⟨1, by omega⟩ with hi₁
  have hne : i₀ ≠ i₁ := by simp [hi₀, hi₁]
  set w : Fin k → ℝ := fun i => if i = i₀ then σ i₁ ^ q else if i = i₁ then -σ i₀ ^ q else 0 with hw
  have hw0 : w i₀ = σ i₁ ^ q := by simp [hw]
  have hw1 : w i₁ = -σ i₀ ^ q := by simp [hw, hne.symm]
  refine ⟨w, ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}), Finset.sum_pair hne, hw0, hw1]
    · ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hw, hi.1, hi.2]
  · refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ _, mul_self_pos.2 ?_⟩
    rw [hw0]
    exact mul_ne_zero (hσ _).ne' (Real.rpow_pos_of_pos (hσ _) _).ne'

/-- **Lemma 5.3, part 1.** The last statement bounds the second derivative of `⟨M, P⟩` in this direction. -/
theorem eigen_multi (hL : 2 ≤ L) (hp : 1 < p) (hc : 0 < c)
    (hσ : ∀ i, 0 < σ i) (hs : ∑ i, σ i ^ (p : ℝ) = 1) (hk : 2 ≤ k)
    (hQ : IsSingularFrame M (fun i => c * σ i ^ ((p : ℝ) - L)) Q)
    {T : Layers h →L[ℝ] Layers h} (hT : HasFDerivAt (fun W => dirL p M W) T (diagLayers Q fun _ => σ)) {β : ℝ}
    (hβ : ∀ i, β * σ i ^ 2 ≤ (L - 1) * c * σ i ^ (p : ℝ)) :
    ∃ X : Layers h, X ≠ 0 ∧ T X = (((L : ℝ) - 1) / (p - 1)) • X ∧
      β * ipL h X X ≤ ipL h (hessL M (diagLayers Q fun _ => σ) X) X := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨w, hws, hwp⟩ := exists_balanced hk hσ (p : ℝ)
  rw [← diagL_apply] at hT ⊢
  set ξ : Fin k → ℝ := fun i => σ i * w i with hξ
  refine ⟨diagL Q ξ, fun h0 => ?_, ?_, ?_⟩
  · have h1 := ipL_diagL hQ.1 ξ ξ
    rw [h0, map_zero] at h1
    exact (mul_pos hL0 hwp).ne h1
  · have h1 := line_deriv hT (diagL Q ξ)
    have h2 : HasDerivAt (fun τ : ℝ => diagL Q (velS p c L σ w τ)) (diagL Q fun i => ((L : ℝ) - 1) / (p - 1) * (σ i * w i)) 0 :=
      (diagL Q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 fun i => hasDerivAt_normalised hp' hc (by omega) rfl hσ hs hws i)
    have h4 := (h2.congr_of_eventuallyEq (line_dir hL hp hc hσ hQ w)).unique h1
    rw [← h4, ← map_smul]
    congr 1
  · have h1 := line_deriv (hasFDerivAt_gradL M (diagL Q σ)) (diagL Q ξ)
    have h2 : HasDerivAt (fun τ : ℝ => diagL Q (graS p c L σ w τ)) (diagL Q fun i => c * σ i ^ ((p : ℝ) - 1) * (((L : ℝ) - 1) * w i)) 0 := by
      refine (diagL Q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
      have h1 : HasDerivAt (fun τ : ℝ => 1 + τ * w i) (w i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add 1
      have h2 := (h1.fun_pow (L - 1)).const_mul (c * σ i ^ ((p : ℝ) - 1))
      simp only [graS]
      convert h2 using 1
      rw [zero_mul, add_zero, one_pow, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    have h3 := (funext fun τ => line_grad hL hσ hQ w τ : (fun τ : ℝ => gradL M (diagL Q σ + τ • diagL Q ξ)) = _)
    rw [h3] at h1
    rw [h1.unique h2, ipL_diagL hQ.1, ipL_diagL hQ.1, ← mul_assoc, mul_comm β, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hL0.le
    have h4 := mul_le_mul_of_nonneg_right (hβ i) (sq_nonneg (w i))
    have h5 : σ i ^ (p : ℝ) = σ i ^ ((p : ℝ) - 1) * σ i := by
      rw [Real.rpow_sub_one (hσ i).ne', div_mul_cancel₀ _ (hσ i).ne']
    rw [h5] at h4
    simp only [hξ]
    calc β * (σ i * w i * (σ i * w i)) = β * σ i ^ 2 * w i ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring

end

end SchattenSteepestFlowDeepLinearNetworksEscapes
