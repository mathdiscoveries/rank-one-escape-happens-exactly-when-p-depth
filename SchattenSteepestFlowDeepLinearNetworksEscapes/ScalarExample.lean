/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Scalar

/-!
# Objects for the tests

The target `diag(2, 1)` with all widths `2`, and the residual norm and loss of the scalar network of
`Scalar.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-- The widths `2, 2, 2`. -/
abbrev twos : Fin (2 + 1) → ℕ := fun _ => 2

/-- The target `diag(2, 1)`. -/
abbrev diagTarget : Matrix (Fin (twos (Fin.last 2))) (Fin (twos 0)) ℝ :=
  (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)

theorem diagTarget_eq : diagTarget =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![2, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  simp

theorem diagTarget_ne_zero : diagTarget ≠ 0 := fun H => by
  have := congrFun (congrFun H 0) 0
  simp at this

theorem unitTarget_apply (i : Fin (ones (Fin.last 2))) (j : Fin (ones 0)) : unitTarget i j = 1 := by
  fin_cases i
  fin_cases j
  simp

theorem residual_ones {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers ones) :
    schatten p (unitTarget - net W) = |1 - W 1 0 0 * W 0 0 0| := by
  rw [schatten_ones hp, Matrix.sub_apply, net_apply, unitTarget_apply]

theorem loss_ones (W : Layers ones) : loss unitTarget W = (1 - W 1 0 0 * W 0 0 0) ^ 2 / 2 := by
  rw [loss, residual_ones two_ne_zero, sq_abs]

end SchattenSteepestFlowDeepLinearNetworksEscapes
