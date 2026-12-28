/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Defs

/-!
# Definitions used only in the proofs

Compact singular value decompositions, the alignment functional, the set of critical weights, weights that
are diagonal in a frame, and curves that approach a set. The statements of `Challenge.lean` do not use them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- `M = U diag(s) Vᵀ` is a compact singular value decomposition with `r` positive singular values in
descending order `s 0 ≥ s 1 ≥ …`: the columns of `U` are orthonormal, and so are those of `V`. In
particular `r` is the rank of `M`. -/
def IsCompactSVD {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone s ∧ (∀ i, 0 < s i) ∧ M = U * Matrix.diagonal s * Vᵀ

/-- At almost every time `t ≥ 0` every layer moves with speed at most one in the Schatten-`p` norm. -/
def HasUnitSpeed (p : ℝ≥0∞) (W : ℝ → Layers h) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l, schatten p (Matrix.of (velocity W t l)) ≤ 1

/-- The speed limit `T_p^* = ‖M‖_{p/L} ^ (1/L)`. For `p = ∞` it is `‖M‖_∞ ^ (1/L)`. -/
def speedLimit (L : ℕ) {m n : ℕ} (p : ℝ≥0∞) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  schatten (p / (L : ℝ≥0∞)) M ^ (1 / (L : ℝ))

/-- The alignment functional `J_p(W) = ⟨M, P(W)⟩ / ∏_l ‖W_l‖_p`. It is meant for weights with all layers
nonzero; otherwise the quotient is `0` by convention. -/
def align (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  frob M (net W) / ∏ l, schatten p (Matrix.of (W l))

/-- `J_p^max = (∑ s_i ^ (p/(p-L))) ^ ((p-L)/p)` for `p > L`, the sum over the nonzero singular values
of `M`. -/
def alignMax (L : ℕ) {m n : ℕ} (p : ℝ≥0) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (∑ i ∈ Finset.range M.rank, sval M i ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p)

/-- The bound `ρ(t) = ∏_l (t - t₀ + ‖W_l(t₀)‖_p)` for the growth of the product after the time `t₀`. -/
def growthBound (p : ℝ≥0∞) (W : ℝ → Layers h) (t₀ t : ℝ) : ℝ :=
  ∏ l, (t - t₀ + schatten p (Matrix.of (W t₀ l)))

/-- The set `K`: the weights `V` for which every layer `V_l` is a steepest direction of the early flow at
`V` itself, with nonzero gradient in every layer. For `1 < p < ∞` a gradient `G ≠ 0` has only one steepest
direction `Φ_p(G)`, and the condition is that the gradients `G_l` of `V ↦ ⟨M, P(V)⟩` are nonzero and
`V_l = Φ_p(G_l)` for every `l`. -/
def criticalSet (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : Set (Layers h) :=
  {V | ∀ l, (∃ X, layerPairing M V l X ≠ 0) ∧ IsSteepest p M V l (V l)}

/-- The maximising part of `K`: the members of `K` at which `J_p` is largest among the members of `K`. -/
def maxCriticalSet (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : Set (Layers h) :=
  {V | V ∈ criticalSet p M ∧ ∀ V' ∈ criticalSet p M, align p M V' ≤ align p M V}

/-- The curve `γ` approaches the set `S` as `t → ∞`: it is eventually in every open set that contains `S`.
For a compact nonempty `S` this says that the distance from `γ(t)` to `S` tends to `0`. -/
def Approaches (γ : ℝ → Layers h) (S : Set (Layers h)) : Prop :=
  ∀ O : Set (Layers h), IsOpen O → S ⊆ O → ∀ᶠ t in atTop, γ t ∈ O

/-- The weights `W_l = Q_l diag(w_l) Q_{l-1}ᵀ`, with one matrix `Q_k` of `k` columns for every width and
one vector `w_l` for every layer. If every `Q_k` has orthonormal columns and all `w_l` are the same vector,
the weights are balanced. -/
def diagLayers {k : ℕ} (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) :
    Layers h :=
  fun l i j => (Q l.succ * Matrix.diagonal (w l) * (Q l.castSucc)ᵀ) i j

/-- The matrices `Q_0, …, Q_L` have orthonormal columns, `Q_0 = V` and `Q_L = U`. Weights
`diagLayers Q w` with such `Q` are aligned with `M = U diag(s) Vᵀ`. -/
def IsAlignedFrame {r : ℕ} (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ Q 0 = V ∧ Q (Fin.last L) = U

/-- The matrices `Q_0, …, Q_L` have `k` orthonormal columns, and the columns of `Q_0` and `Q_L` are matching
right and left singular vectors of `M`: `M v_i = d_i u_i` and `Mᵀ u_i = d_i v_i` for the `i`-th column `v_i`
of `Q_0` and the `i`-th column `u_i` of `Q_L`. -/
def IsSingularFrame {k : ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : Fin k → ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ M * Q 0 = Q (Fin.last L) * Matrix.diagonal d ∧
    Mᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d

end SchattenSteepestFlowDeepLinearNetworksEscapes
