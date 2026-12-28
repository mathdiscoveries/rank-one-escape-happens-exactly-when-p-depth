/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Definitions

The objects of `Challenge.lean`: Schatten norms, products of layers, the full and the early Schatten-`p`
steepest flow, and the matrices and sets of matrices that occur as limits.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

/-! ## Matrices -/

/-- The inner product `⟨A, B⟩ = trace (Aᵀ B)` of two real matrices of the same size. -/
def frob {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := (Aᵀ * B).trace

/-- The singular values of `A`: the square roots of the eigenvalues of `Aᵀ A` in descending order, with
multiplicity and counted from `0`, and then zeros. The nonzero ones are those with index below the rank. -/
def sval {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The Schatten-`p` norm `‖A‖_p` for `0 < p ≤ ∞`: the `ℓ^p` norm of the singular values. For `p = ∞` it
is the largest singular value, which is the operator norm; for `p = 2` it is the Frobenius norm; for
`p < 1` it is only a quasi-norm. -/
def schatten {m n : ℕ} (p : ℝ≥0∞) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if p = ∞ then sval A 0 else (∑ i : Fin n, sval A i ^ p.toReal) ^ (1 / p.toReal)

/-! ## Networks and the two flows -/

/-- The weights of a linear network with `L` layers and widths `h 0, …, h L`. Layer `l` is a real matrix
with `h (l + 1)` rows and `h l` columns, given by its entries. Lebesgue measure on this space is the product
measure over all entries of all layers. -/
abbrev Layers {L : ℕ} (h : Fin (L + 1) → ℕ) : Type :=
  (l : Fin L) → Fin (h l.succ) → Fin (h l.castSucc) → ℝ

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The product `P(W) = W_L ⋯ W_1` of all layers, the last layer on the left. -/
def net (W : Layers h) : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) 1
    (fun l Q => Matrix.of (W l) * Q) (Fin.last L)

/-- The loss `(1/2) ‖M - P(W)‖_F²`. -/
def loss (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  schatten 2 (M - net W) ^ 2 / 2

/-- `⟨R, P(W with layer l replaced by X)⟩`. It is linear in `X`, and equal to `⟨G_l, X⟩` for the matrix
`G_l = (W_L ⋯ W_{l+1})ᵀ R (W_{l-1} ⋯ W_1)ᵀ`, where layers are counted from `1`. For `R = M - P(W)` this `G_l`
is the negative gradient of the loss in layer `l`; for `R = M` it is the gradient of `W ↦ ⟨M, P(W)⟩`. -/
def layerPairing (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : ℝ :=
  frob R (net (Function.update W l X))

/-- `X` is a steepest direction in layer `l`: it maximises `⟨G_l, X⟩`, with `G_l` as in `layerPairing`, over
the unit ball `‖X‖_p ≤ 1`. If `G_l = 0`, every `X` in the ball is one. -/
def IsSteepest (p : ℝ≥0∞) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : Prop :=
  schatten p (Matrix.of X) ≤ 1 ∧
    ∀ Y : Fin (h l.succ) → Fin (h l.castSucc) → ℝ, schatten p (Matrix.of Y) ≤ 1 →
      layerPairing R W l Y ≤ layerPairing R W l X

/-- `W` is absolutely continuous on every interval `[0, T]`, so it is differentiable at almost every time
`t ≥ 0` and satisfies `W(t) = W(0) + ∫₀ᵗ W′(s) ds` for every `t ≥ 0`. All curves of weights are functions on the
real line, but their values at negative times play no part. -/
def IsPath (W : ℝ → Layers h) : Prop :=
  ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval W 0 T

/-- The entrywise derivative `dW/dt` at time `t`. An entry without a derivative at `t` gets the value `0`; for
the curves of `IsPath` this happens only on a set of times of measure zero. -/
def velocity (W : ℝ → Layers h) (t : ℝ) : Layers h :=
  fun l i j => deriv (fun τ => W τ l i j) t

/-- `W` is a solution on `[0, ∞)` of the full flow: it is absolutely continuous, and at almost every time
`t ≥ 0` the velocity of every layer is a steepest direction for the matrix `M - P(W(t))`, that is, for the
negative gradient of the loss. A start may have several solutions. -/
def Flow (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
    IsSteepest p (M - net (W t)) (W t) l (velocity W t l)

/-- `W` is a solution on `[0, ∞)` of the early flow. This is the full flow with `M` in place of
`M - P(W(t))`, so the gradient of `W ↦ ⟨M, P(W)⟩` replaces the negative gradient of the loss. -/
def EarlyFlow (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l, IsSteepest p M (W t) l (velocity W t l)

/-- `W̄` is a start: `‖W̄_l‖_p ≤ 1` for every layer `l`. -/
def UnitStart (p : ℝ≥0∞) (Wbar : Layers h) : Prop :=
  ∀ l, schatten p (Matrix.of (Wbar l)) ≤ 1

/-! ## Limits of the product -/

/-- The matrix `u_1 v_1ᵀ`, where `u_1` and `v_1` are the first columns of `U` and `V`. It is also
`U diag(1, 0) Vᵀ`. -/
def topPair {m n : ℕ} (U : Matrix (Fin m) (Fin 2) ℝ) (V : Matrix (Fin n) (Fin 2) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i => U i 0) (fun j => V j 0)

/-- The matrix `(s_1 ^ (p/(p-L)) + s_2 ^ (p/(p-L))) ^ (-L/p) U diag(s_1 ^ (L/(p-L)), s_2 ^ (L/(p-L))) Vᵀ`. It is
used for `p > L` and `s_1, s_2 > 0`. -/
def rankTwoLimit {m n : ℕ} (L : ℕ) (p s₁ s₂ : ℝ) (U : Matrix (Fin m) (Fin 2) ℝ)
    (V : Matrix (Fin n) (Fin 2) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (s₁ ^ (p / (p - L)) + s₂ ^ (p / (p - L))) ^ (-(L / p)) •
    (U * Matrix.diagonal ![s₁ ^ (L / (p - L)), s₂ ^ (L / (p - L))] * Vᵀ)

/-- The set of the matrices `U x xᵀ Vᵀ` with a unit vector `x` in the plane. -/
def rotatedPairs {m n : ℕ} (U : Matrix (Fin m) (Fin 2) ℝ) (V : Matrix (Fin n) (Fin 2) ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {B | ∃ x : Fin 2 → ℝ, x ⬝ᵥ x = 1 ∧ B = U * Matrix.vecMulVec x x * Vᵀ}

/-- The set of the matrices `a bᵀ` with unit vectors `a`, `b` for which `M b = s_1 a` and `Mᵀ a = s_1 b`, where
`s_1` is the largest singular value of `M`. It has only one element if `s_1` is positive and simple. -/
def topSingularProducts {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {B | ∃ (a : Fin m → ℝ) (b : Fin n → ℝ), a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ M *ᵥ b = sval M 0 • a ∧
    Mᵀ *ᵥ a = sval M 0 • b ∧ B = Matrix.vecMulVec a b}

/-- The Frobenius distance from `A(t)` to the set `S` tends to `0` as `t → ∞`: for every `η > 0` and all large
`t`, some member of `S` is closer than `η` to `A(t)`. This is false for the empty set `S`. -/
def TendsToSet {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∃ B ∈ S, schatten 2 (A t - B) < η

end SchattenSteepestFlowDeepLinearNetworksEscapes
