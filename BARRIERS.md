# Formalization Status (`SchattenSteepestFlowDeepLinearNetworksEscapes`)

**Remaining barriers: 0 of 11 compared theorems. External hypotheses: 0.**

All 11 compared theorems listed in `comparator.json` are proved unconditionally in
`SchattenSteepestFlowDeepLinearNetworksEscapes/Main.lean` and exported by `Solution.lean`. These proofs are
pure-kernel Lean 4: `0 sorry`, `0 native_decide`, `0` external hypotheses, and only the standard Lean 4
axioms `[propext, Classical.choice, Quot.sound]`. `Challenge.lean` is the specification. It states the same
11 theorems with `sorry` placeholders in place of proofs, and the claims about proofs and axioms do not
concern it.

## Status of the 11 compared theorems

The 11 compared statements are six theorems including the summary (rows 1 and 3 to 7), one corollary
that repeats the equivalence of the summary (row 2), and four supporting propositions (rows 8 to 11).

`SchattenSteepestFlowDeepLinearNetworksEscapes/Verify.lean` prints the kernel axioms of all 11
compared theorems and all other source-written public library theorems via `#print axioms`. Every
theorem listed there depends on no axioms other than `[propext, Classical.choice, Quot.sound]`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `sharp_rank_one_threshold` | proved (unconditional) | `Main` |
| 2 | `sharp_threshold` | proved (unconditional) | `Main` |
| 3 | `rank_one_escape` | proved (unconditional) | `Main` |
| 4 | `rank_one_escape_equal` | proved (unconditional) | `Main` |
| 5 | `rank_two_escape` | proved (unconditional) | `Main` |
| 6 | `rank_one_escape_any_rank` | proved (unconditional) | `Main` |
| 7 | `small_starts_learn_top` | proved (unconditional) | `Main` |
| 8 | `loss_derivative` | proved (unconditional) | `Main` |
| 9 | `early_flow_is_limit` | proved (unconditional) | `Main` |
| 10 | `solutions_exist` | proved (unconditional) | `Main` |
| 11 | `solutions_not_unique` | proved (unconditional) | `Main` |

## Earlier work

For aligned, balanced starts the threshold `p = L` is due to Moshtaghifar, Garrod, Schmidt, and
Thrampoulidis, *Power Steepest Mirror Flow* (OPT 2026 workshop, paper 126, Proposition 1 and
Section 5.2). They study a scalar equation for each singular value of the flow of the Schatten
power. The theorems here concern the flow with layerwise normalized velocities at nonzero gradients and starts that need not be
aligned or balanced: almost every start for `p <= L`, and a nonempty open set of starts for `p > L`.

For `p = 2` the generic escape argument has a direct antecedent in S. Agrawal, *Saddle-to-saddle
training of deep linear networks can stop twice at the same rank* (doi:10.5281/zenodo.25602336),
Section 6. That proof finds the critical points of the homogeneous cost on the unit sphere, with
balance and singular-pair equations, shows by variations of the
outer singular vectors and the singular weights that those with a positive value outside the top
direction are strict saddles, and uses a volume argument to show that the pairing with the target
becomes positive from almost every start. It treats gradient flow
without normalization and one Euclidean sphere for all weights together. The theorems here have a
separate constraint for each layer in the Schatten `p`-norm.

Two earlier works on `p = 2` concern the same question for flows without normalization. A. Jacot,
F. Ged, B. Şimşek, C. Hongler, and F. Gabriel, *Saddle-to-saddle dynamics in deep linear networks*
(arXiv:2106.15933), Theorem 2, assume equal hidden widths, small Gaussian weights, a differentiable
convex cost that zero does not minimise, and a simple largest singular value of its gradient at zero.
Gradient flow, seen from an escape time, then converges to a rotated path of width one, with
probability one for `L <= 3` and at least 1/2 for `L > 3`. Y. Shmalo, *Avoiding degenerate saddles
of the homogeneous cost of deep linear networks* (doi:10.5281/zenodo.24272919), studies the gradient
flow of the homogeneous cost that approximates the loss near zero. For a gradient of full rank it
excludes convergence to a saddle from almost every start at depth three (Remark 3.3) and, with equal
hidden widths, at depth four (Theorem 5.1). Remark 3.3 shows that a lemma in the proof of Jacot et
al. for depth three holds only for equal input and output dimensions. Theorem 5.1 raises their
probability bound to one at depth four for such gradients. The theorems here concern another flow,
in which each layer’s velocity is normalized when its gradient is nonzero, and use none of these results.

The proof in the companion paper that the pairing with the target becomes positive uses a formula for
the product of the transposed layer gradients. With the residual in the place of the target, this
formula is, up to transposition, Lemma 2.3 of A. Elhishi, C. Roux, and A. d'Aspremont, *Sharp
worst-case Kurdyka-Łojasiewicz exponents for deep matrix factorization* (arXiv:2612.01289). At this
step `sources/proof.md` uses the Łojasiewicz gradient inequality instead. The library theorem
`gradProd_eq` proves the formula, and `gradient_inequality` uses it on the way to
`early_alignment_positive`. No Lean theorem here imports or assumes that work.

The inequality `‖P(W)‖_{p/L} <= ∏_l ‖W_l‖_p` for the Schatten norms of the product and of the layers
is used for the early flow and for the full flow. For `p <= L` it follows from F. Shang,
Y. Liu, and J. Cheng, *Unified scalable equivalent formulations for Schatten quasi-norms*
(arXiv:1606.00668), Theorem 5. That theorem writes the Schatten quasi-norm of a matrix, with exponent
at most 1, as the minimum of the product of the Schatten quasi-norms of its factors over all
factorizations. With `L` factors of the same exponent `p`, the minimum is at most the product for any
one factorization. The library theorem `schatten_net_le` in `Products.lean` proves this one inequality
for all `L > 0` and `0 < p <= ∞`, by way of Horn's inequality, so `p/L` may exceed 1. It does not say
that the minimum is attained. The proof does not import or assume the cited theorem, so the citation
adds no hypothesis to any Lean theorem.

The formula for the steepest direction in the Schatten `p`-norm is in two earlier works. Y. Dong and
W. Sawin, *Muon^p: Muon with Fractional Spectral Powers* (arXiv:2606.13867), Theorem 2.1, give it for
square matrices with `p > 2`. T. Massena, C. Friedrich, and M. Serrurier, *From SGD to Muon: Adaptive
Optimization via Schatten-p Norms* (arXiv:2605.19781), Proposition 1, give it for finite `p >= 2` and positive singular values. The
library theorem `steepest_direction_unique` proves that the maximiser exists and is unique for every
finite `p > 1` and every nonzero matrix of any size. It does not import or assume these works.

The written proof that almost every start avoids the exceptional set uses a bound on the volume of
neighbourhoods of real algebraic sets by R. Wongkew, *Volumes of tubular neighbourhoods of real
algebraic varieties* (Pacific J. Math. 159, 1993, doi:10.2140/pjm.1993.159.177). The Lean proof does
not use this bound. It works with measure-preserving coordinate sweeps and integrable minors instead,
so the citation adds no hypothesis to any Lean theorem.

The foundational modules on singular values, Schatten norms, duality, flows, early-flow
monotonicity, critical sets and positive alignment are adapted from the package
`SchattenPDeepLinearCriticalExponents` by the same maintainer, as listed under
`related_formalizations` in `formalization.yaml`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
