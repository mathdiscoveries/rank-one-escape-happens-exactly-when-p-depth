/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Cutoff
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Potential

/-!
# Smoothness of partial products and the norms of the layers

The entries of the partial products are smooth functions of the weights, and the Frobenius norm of
every layer is bounded by a constant times the norm of the weights.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {N : WithTop ℕ∞}

theorem contDiff_entry (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) : ContDiff ℝ N fun W : Layers h => W l i j := by
  fun_prop

theorem contDiff_pre (k : Fin (L + 1)) : ∀ i j, ContDiff ℝ N fun W : Layers h => pre W k i j := by
  induction k using Fin.induction with
  | zero => intro i j; simp only [pre_zero]; exact contDiff_const
  | succ l ih =>
    intro i j
    simp only [pre_succ, Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (contDiff_entry l i k).mul (ih k j)

theorem contDiff_suf (k : Fin (L + 1)) : ∀ i j, ContDiff ℝ N fun W : Layers h => suf W k i j := by
  induction k using Fin.reverseInduction with
  | last => intro i j; simp only [suf_last]; exact contDiff_const
  | cast l ih =>
    intro i j
    simp only [suf_castSucc, Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (ih i k).mul (contDiff_entry l k j)

/-- A constant that compares the Frobenius norms of the layers with the norm of the weights. -/
def layF (h : Fin (L + 1) → ℕ) : ℝ := ∑ l : Fin L, √((h l.succ : ℝ) * h l.castSucc)

theorem layF_nonneg (h : Fin (L + 1) → ℕ) : 0 ≤ layF h := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem nF_lay_le (X : Layers h) (l : Fin L) : nF (lay X l) ≤ layF h * ‖X‖ := by
  have h1 : nF (lay X l) ≤ √((h l.succ : ℝ) * h l.castSucc) * ‖X‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), frob_eq_sum]
    calc ∑ i, ∑ j, lay X l i j * lay X l i j ≤ ∑ _i : Fin (h l.succ), ∑ _j : Fin (h l.castSucc), ‖X‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          exact ((norm_le_pi_norm (X l i) j).trans (norm_le_pi_norm (X l) i)).trans (norm_le_pi_norm X l)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l : Fin L =>
    √((h l.succ : ℝ) * h l.castSucc)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ l)) (norm_nonneg _))


end SchattenSteepestFlowDeepLinearNetworksEscapes
