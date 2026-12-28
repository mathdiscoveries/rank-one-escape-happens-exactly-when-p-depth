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
# Schatten-`p` steepest flow of deep linear networks: rank-one escape from zero and the depth

A deep linear network with `L ≥ 2` layers is a product `P(W) = W_L ⋯ W_1` of real matrices. It is trained
towards a target matrix `M` in continuous time: every layer moves in a direction of steepest descent of
`(1/2) ‖M - P(W)‖_F²`, with speed at most one in the Schatten-`p` norm, `1 < p < ∞`. This is the full flow. The
early flow is its limit near zero, in which `M - P(W)` is replaced by `M`. All hidden widths are at least `2`.
A start `W̄` has layers with `‖W̄_l‖_p ≤ 1`, and "almost every" refers to Lebesgue measure on the weights.

Most theorems are about a target `M = U diag(s_1, s_2) Vᵀ` of rank two, with `s_1 ≥ s_2 > 0` and orthonormal
columns in `U` and in `V`. The first columns of `U` and `V` are `u_1` and `v_1`.

* `sharp_rank_one_threshold`: let `s_1 > s_2`. From almost every start `P(W(t)) / t ^ L → u_1 v_1ᵀ` along
  every solution of the early flow, if and only if `p ≤ L`. For `p > L` a nonempty open set of starts has a
  limit of rank two. For `p ≤ L`, from almost every start `W̄`, the full flow from `ε W̄` stays close to
  `t ^ L u_1 v_1ᵀ` up to the time `(s_1 - s_2) ^ (1/L)`, as `ε → 0`.
* `sharp_threshold`, `rank_one_escape`, `rank_two_escape`, `small_starts_learn_top`: the parts of this
  statement separately. `rank_two_escape` names an explicit set of such starts and allows `s_1 = s_2`.
  `small_starts_learn_top` adds the residual `M - P(W)` at the time `(s_1 - s_2) ^ (1/L)`.
* `rank_one_escape_equal`: for `s_1 = s_2` and `p < L`, from almost every start `P(W(t)) / t ^ L` approaches the
  set of the rank-one matrices `U x xᵀ Vᵀ` with `|x| = 1` along every solution of the early flow.
* `rank_one_escape_any_rank`: the corresponding result for targets `M ≠ 0` of any rank, for `1 < p ≤ 2` and
  `p < L`.
* `loss_derivative`, `early_flow_is_limit`, `solutions_exist`, `solutions_not_unique`: facts about the two
  flows.

In formulas using `W_l` and `s_i` the indices begin at `1`. Comments describing Lean indices such as the
argument of `sval` use zero-based indexing. In Lean they are numbered from `0`:
the layer `W l` has `h (l + 1)` rows and `h l` columns, `sval M 0` is the largest singular value, and the
hidden widths are the `h k` with `k ≠ 0` and `k ≠ L`.

The proofs in this file are placeholders.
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

/-! ## The sharp threshold -/

/-- **The main statement.** Let `L ≥ 2` and `1 < p < ∞`, let all hidden widths be at least `2`, and let
`M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns.
1. The following holds if and only if `p ≤ L`: for almost every start, every solution of the early flow
   satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ` as `t → ∞`.
2. If `p > L`, there is a nonempty open set of starts from which, along every solution of the early flow,
   `P(W(t)) / t ^ L` tends to the matrix `rankTwoLimit`, which has rank two.
3. If `p ≤ L`, then for almost every start `W̄` the full flow from `ε W̄` satisfies
   `‖P(W(t)) - t ^ L u_1 v_1ᵀ‖_F → 0` as `ε → 0`, uniformly for `0 ≤ t ≤ (s_1 - s_2) ^ (1/L)` and over all
   solutions from `ε W̄`. -/
theorem sharp_rank_one_threshold {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    ((∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
        Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V))) ↔ p ≤ L) ∧
    (L < p → (rankTwoLimit L p s₁ s₂ U V).rank = 2 ∧
      ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧ (∀ Wbar ∈ O, UnitStart p Wbar) ∧
        ∀ Wbar ∈ O, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
          Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (rankTwoLimit L p s₁ s₂ U V))) ∧
    (p ≤ L → ∀ᵐ Wbar : Layers h, UnitStart p Wbar →
      ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
        Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → t ≤ (s₁ - s₂) ^ (1 / (L : ℝ)) →
          schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η) := by
  sorry

/-- **Corollary, the sharp threshold.** Let `L ≥ 2` and `1 < p < ∞`, let all hidden widths be at least `2`, and
let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns. The property
"for almost every start, every solution of the early flow satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ`" holds if
and only if `p ≤ L`. -/
theorem sharp_threshold {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V))) ↔ p ≤ L := by
  sorry

/-! ## The early flow -/

/-- **Theorem 1(a), rank-one escape.** Let `L ≥ 2` and `1 < p ≤ L`, let all hidden widths be at least `2`, and
let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have orthonormal columns. For almost every
start, every solution of the early flow satisfies `P(W(t)) / t ^ L → u_1 v_1ᵀ` as `t → ∞`. -/
theorem rank_one_escape {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p ≤ L)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (topPair U V)) := by
  sorry

/-- **Theorem 1(b), rank-one escape for equal singular values.** Let `L ≥ 2` and `1 < p < L`, let all hidden
widths be at least `2`, and let `M = s U Vᵀ` with `s > 0`, where `U` and `V` have two orthonormal columns. For
almost every start, along every solution of the early flow, the distance from `P(W(t)) / t ^ L` to the set of
the matrices `U x xᵀ Vᵀ` with `|x| = 1` tends to `0` as `t → ∞`. -/
theorem rank_one_escape_equal {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p < L)
    (s : ℝ) (hs : 0 < s)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s, s] * Vᵀ) :
    ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      TendsToSet (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) (rotatedPairs U V) := by
  sorry

/-- **Theorem 2, rank-two escape.** Let `p > L ≥ 2` with `p < ∞`, let all hidden widths be at least `2`, and let
`M = U diag(s_1, s_2) Vᵀ` with `s_1 ≥ s_2 > 0`, where `U` and `V` have orthonormal columns. The set of starts
with `⟨M, P(W̄)⟩ > s_1` has positive Lebesgue measure. From each of them, along every solution of the early
flow, `P(W(t)) / t ^ L` tends to the matrix `rankTwoLimit` as `t → ∞`. This matrix has rank two. -/
theorem rank_two_escape {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : L < p)
    (s₁ s₂ : ℝ) (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    0 < volume {Wbar : Layers h | UnitStart p Wbar ∧ s₁ < frob M (net Wbar)} ∧
    (∀ Wbar : Layers h, UnitStart p Wbar → s₁ < frob M (net Wbar) →
      ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
        Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (rankTwoLimit L p s₁ s₂ U V))) ∧
    (rankTwoLimit L p s₁ s₂ U V).rank = 2 := by
  sorry

/-- **Theorem 4, targets of arbitrary rank.** Let `L ≥ 2`, `1 < p ≤ 2` and `p < L`, let all hidden widths be at
least `2`, and let `M ≠ 0` have the largest singular value `s_1`, of any multiplicity. For almost every start,
along every solution of the early flow, the distance from `P(W(t)) / t ^ L` to the set of the matrices `a bᵀ`
with `|a| = |b| = 1`, `M b = s_1 a` and `Mᵀ a = s_1 b` tends to `0` as `t → ∞`. If `s_1` is simple and `u`, `v`
are unit vectors with `M v = s_1 u`, then `P(W(t)) / t ^ L → u vᵀ`. -/
theorem rank_one_escape_any_rank {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hp2 : p ≤ 2) (hpL : p < L)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      TendsToSet (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) (topSingularProducts M)) ∧
    (sval M 1 < sval M 0 → ∀ (u : Fin (h (Fin.last L)) → ℝ) (v : Fin (h 0) → ℝ),
      u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → M *ᵥ v = sval M 0 • u →
        ∀ᵐ Wbar : Layers h, UnitStart p Wbar → ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
          Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (Matrix.vecMulVec u v))) := by
  sorry

/-! ## The full flow from small starts -/

/-- **Theorem 3, small starts learn only the top direction.** Let `L ≥ 2` and `1 < p ≤ L`, let all hidden
widths be at least `2`, and let `M = U diag(s_1, s_2) Vᵀ` with `s_1 > s_2 > 0`, where `U` and `V` have
orthonormal columns. For almost every start `W̄` and for solutions of the full flow from `ε W̄`:
1. `‖P(W(t)) - t ^ L u_1 v_1ᵀ‖_F → 0` as `ε → 0`, uniformly for `0 ≤ t ≤ (s_1 - s_2) ^ (1/L)` and over all
   solutions from `ε W̄`;
2. at the time `(s_1 - s_2) ^ (1/L)` the residual `M - P(W)` tends to `s_2 U Vᵀ` as `ε → 0`, uniformly over all
   solutions from `ε W̄`.
The matrix `s_2 U Vᵀ` has exactly two nonzero singular values, both equal to `s_2`. -/
theorem small_starts_learn_top {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p) (hpL : p ≤ L)
    (s₁ s₂ : ℝ) (h12 : s₂ < s₁) (h2 : 0 < s₂)
    (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    (∀ᵐ Wbar : Layers h, UnitStart p Wbar →
      ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
        Flow p M W → W 0 = ε • Wbar →
          (∀ t : ℝ, 0 ≤ t → t ≤ (s₁ - s₂) ^ (1 / (L : ℝ)) →
            schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η) ∧
          schatten 2 (M - net (W ((s₁ - s₂) ^ (1 / (L : ℝ)))) - s₂ • (U * Vᵀ)) ≤ η) ∧
    ∀ i : ℕ, sval (s₂ • (U * Vᵀ)) i = if i < 2 then s₂ else 0 := by
  sorry

/-! ## The two flows -/

/-- **The pairing in the full flow is the descent rate of the loss.** For all widths, weights and `M`: if layer
`l` moves from `W_l` in the direction `X`, the derivative of `(1/2) ‖M - P(W)‖_F²` is `-⟨G_l, X⟩`, with `G_l` as
in `layerPairing` for `R = M - P(W)`. So the maximisers in `Flow` are the directions of steepest descent. -/
theorem loss_derivative {L : ℕ} {h : Fin (L + 1) → ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    HasDerivAt (fun τ : ℝ => loss M (Function.update W l (W l + τ • X)))
      (-layerPairing (M - net W) W l X) 0 := by
  sorry

/-- **The early flow is the limit of the full flow near zero.** Let `L ≥ 2` and `1 < p < ∞`, let `ε_n → 0` with
`ε_n > 0`, and let `W_n` be solutions of the full flow from `ε_n W̄`, for any weights `W̄` and any `M`. A
subsequence of the rescaled curves `x ↦ W_n(ε_n x) / ε_n` converges, uniformly on every interval `[0, T]`, to a
solution of the early flow from `W̄`. -/
theorem early_flow_is_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) (Wbar : Layers h)
    (ε : ℕ → ℝ) (W : ℕ → ℝ → Layers h) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hW : ∀ n, Flow p M (W n) ∧ W n 0 = ε n • Wbar) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ EarlyFlow p M Y ∧ Y 0 = Wbar ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n x => (ε (φ n))⁻¹ • W (φ n) (ε (φ n) * x)) Y atTop
        (Icc 0 T) := by
  sorry

/-- **Solutions exist.** For `L ≥ 2`, `1 < p < ∞`, all widths and every `M`, the full flow and the early flow
have a solution on `[0, ∞)` from all weights. So the statements about every solution from a start are never
empty. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) (W₀ : Layers h) :
    (∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀) ∧ ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = W₀ := by
  sorry

/-- **Solutions need not be unique.** Let `L ≥ 2`, `1 < p < ∞` and `M ≠ 0`, and let all hidden widths be at least
`2`. From zero weights, which are a start, both flows have the solution that stays at zero, and both have
another one, whose weights are not zero at some time `t ≥ 0`. -/
theorem solutions_not_unique {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) (p : ℝ≥0) (hp : 1 < p)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) :
    UnitStart p (0 : Layers h) ∧
    (Flow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ W t ≠ 0) ∧
    (EarlyFlow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ W t ≠ 0) := by
  sorry

end SchattenSteepestFlowDeepLinearNetworksEscapes
