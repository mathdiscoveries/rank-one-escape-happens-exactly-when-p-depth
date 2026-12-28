# Target statement

## Summary

Train a product of L matrices toward a rank-two target with singular values s_1 > s_2, moving each factor at unit speed in the Schatten p-norm (the l^p norm of singular values). We prove a sharp threshold for the limiting flow near zero: from almost every start the product aligns with the top singular direction alone if and only if p <= L. For p > L an open set of starts escapes in rank two. For p <= L, small starts learn only that direction until time (s_1-s_2)^(1/L).

Here "at unit speed" is a short form: a factor moves at speed one while its gradient G_l, defined below, is not zero, and it may take any velocity in the closed unit ball of the Schatten p-norm while G_l = 0. The conditions are L >= 2, 1 < p < infinity, a target of rank exactly two with s_1 > s_2 > 0, hidden widths at least 2, and continuous time. The "limiting flow near zero" is the early flow defined below, and "aligns" and "escapes" refer to the limit of P(W(t))/t^L along it as t -> infinity. The last sentence is about the full flow from the starts eps Wbar, for almost every Wbar, as eps -> 0. The sentence with "if and only if" is the Corollary below, the next one is part of Theorem 2, and the last one is Theorem 3. Theorems 1(b), 2 and 4 also treat equal singular values, and Theorem 4 treats targets of other ranks.

## Setting

Let `L >= 2` be an integer and let `h_0,...,h_L` be positive integers with `h_l >= 2` for `1 <= l <= L-1`. The variables are tuples `W = (W_1,...,W_L)` of real matrices, `W_l` of size `h_l x h_{l-1}`, and `P(W) = W_L W_{L-1} ... W_1`. The target `M` is a fixed nonzero real `h_L x h_0` matrix.

For matrices, `<A,B> = tr(A^T B)`, `||A||_F = <A,A>^{1/2}`, and for `0 < a < infinity`, `||A||_a = (sum_i sigma_i(A)^a)^{1/a}` over the singular values of `A`. Fix a finite real `p > 1`. For each `l` put `A_l = W_L ... W_{l+1}` and `B_l = W_{l-1} ... W_1` (an empty product is the identity).

* **Full flow.** The differential inclusion in which, for every `l` and almost every `t >= 0`, `dW_l/dt` belongs to the set of maximisers of `<G_l,X>` over `{X : ||X||_p <= 1}`, where `G_l = A_l^T (M - P(W)) B_l^T`.
* **Early flow.** The same inclusion with `G_l = A_l^T M B_l^T`.

The full flow is defined by this inclusion. It is steepest descent on the loss `(1/2)||M - P(W)||_F^2`, one layer at a time, because of the following identity for its `G_l`, every tuple `W`, every `l` and every real matrix `X` of the size of `W_l`: when only layer `l` moves, along `W_l + tau X`, the derivative of the loss at `tau = 0` is `-<G_l,X>`.

If `G_l = 0`, the set of maximisers is the whole unit ball. A solution is an absolutely continuous curve on `[0,infinity)` satisfying the inclusion for almost every `t`. Solutions exist for every start and need not be unique.

A *start* is a tuple `Wbar` with `||Wbar_l||_p <= 1` for all `l`. "Almost every start" refers to Lebesgue measure on the space of tuples. For `eps > 0`, `W^eps` denotes any solution of the full flow with `W^eps(0) = eps Wbar`, and `P^eps(t) = P(W^eps(t))`. No alignment with `M`, balance between layers, or sign condition is assumed.

In Theorems 1, 2 and 3, `M` has rank exactly 2, with singular values `s_1 >= s_2 > 0` and compact singular value decomposition `M = U diag(s_1,s_2) V^T`; `u_1, v_1` denote the first columns of `U, V`.

## Theorem 1 (exponent at most the depth: rank-one escape)

**(a)** Let `1 < p <= L` and `s_1 > s_2`. For almost every start `Wbar`, every early-flow solution `W` with `W(0) = Wbar` satisfies

    P(W(t))/t^L  ->  u_1 v_1^T      as t -> infinity.

**(b)** Let `1 < p < L` and `s_1 = s_2`. For almost every start `Wbar`, every early-flow solution with `W(0) = Wbar` satisfies

    dist( P(W(t))/t^L , { U x x^T V^T : x in R^2, |x| = 1 } )  ->  0      as t -> infinity.

## Theorem 2 (exponent above the depth: an open set of rank-two escapes)

Let `p > L` and `s_1 >= s_2`. The set of starts with `<M,P(Wbar)> > s_1` has positive Lebesgue measure, and for each of them every early-flow solution satisfies, as `t -> infinity`,

    P(W(t))/t^L  ->  (s_1^{p/(p-L)} + s_2^{p/(p-L)})^{-L/p}  U diag(s_1^{L/(p-L)}, s_2^{L/(p-L)}) V^T .

**Corollary (sharp threshold).** Let `s_1 > s_2` and `1 < p < infinity`. The property "for almost every start, every early-flow solution has `P(W(t))/t^L -> u_1 v_1^T`" holds if and only if `p <= L`.

## Theorem 3 (the full flow from small starts)

Let `1 < p <= L` and `s_1 > s_2`. For almost every start `Wbar` and every choice of solutions `W^eps`,

    sup { || P^eps(t) - t^L u_1 v_1^T ||_F  :  0 <= t <= (s_1 - s_2)^{1/L} }  ->  0      as eps -> 0.

(At the final time the residual `M - P^eps` is therefore close to `s_2 U V^T`, whose two nonzero singular values are equal.)

## Theorem 4 (targets of arbitrary rank, 1 < p <= 2)

Let `M` be any nonzero real `h_L x h_0` matrix, with largest singular value `s_1` of any multiplicity. Let `1 < p <= 2` and `p < L`. For almost every start `Wbar`, every early-flow solution with `W(0) = Wbar` satisfies

    dist( P(W(t))/t^L , { a b^T : |a| = |b| = 1, M b = s_1 a, M^T a = s_1 b } )  ->  0      as t -> infinity.

In particular, if `s_1` is a simple singular value with unit singular vectors `u_1, v_1` (`M v_1 = s_1 u_1`), then `P(W(t))/t^L -> u_1 v_1^T`.
