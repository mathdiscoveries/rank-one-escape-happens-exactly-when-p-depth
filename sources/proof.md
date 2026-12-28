# Proof

> This package omits the external script described here.

Notation is that of `target.md`. Throughout `1 < p < infinity`,

    q = p/(p-1),   alpha = q-1 = 1/(p-1),   N(G) = ||G||_q ,   Lambda = (L-1)/(p-1) = (L-1) alpha .

`p <= L` is equivalent to `Lambda >= 1`, with equality exactly for `p = L`; and `alpha >= 1` is equivalent to `p <= 2`. `|.|` is the Euclidean/Frobenius norm, `D` the dimension of the space of tuples, `C,c > 0` constants that may change from line to line, `|A|` also the Lebesgue measure of a set `A`.

For `G != 0` with singular value decomposition `G = sum_i sigma_i x_i y_i^T` the maximiser of `<G,X>` over `||X||_p <= 1` is unique (`1<p<infinity`), and equals

    J(G) = N(G)^{-alpha} sum_i sigma_i^alpha x_i y_i^T ,     <G,J(G)> = N(G),   ||J(G)||_p = 1 .                 (0.1)

For orthogonal `Q,R`, `J(QGR) = Q J(G) R`; `J(cG) = J(G)` for `c>0`. We write `F(W) = <M,P(W)>` and, for the early flow, `G_l(W) = A_l^T M B_l^T = dF/dW_l`. `G_l` does not depend on `W_l`, and `F(W) = <G_l,W_l>` for each `l`. For early-flow solutions, a.e.,

    dF/dt = sum_l N(G_l) >= 0 .                                                                                  (0.2)

Hölder's inequality for Schatten (quasi-)norms holds for all positive exponents: `||W_L...W_1||_{p/L} <= prod_l ||W_l||_p`.

**Plan.** §1: Lyapunov function and all possible limits (every `p`). §2: Theorem 2. §3: reduction to `h_0=h_L=2`. §4: for a.e. start the flow is unique, avoids a small set, and does not decrease volume; two solutions from the zero start. §5: a lemma on repelling critical sets. §6: Theorem 4, and the rank-two critical points of Theorem 1. §7: rank-one alignments with the wrong singular value, by a volume count. §8: end of Theorem 1. §9: Theorem 3.

---

## 1. The Lyapunov function and the possible limits (`M != 0` of any rank, every `p > 1`)

Let `W` be an early-flow solution from a start, `Z(t) = W(t)/(1+t)`, `s = log(1+t)`. As `||W_l'||_p <= 1`, we have `||Z_l||_p <= 1`. Since `F` is homogeneous of degree `L`, (0.2) gives

    dF(Z)/ds = sum_l ( N(G_l(Z)) - F(Z) ) ,    each summand >= 0 because F(Z) = <G_l(Z),Z_l> <= N(G_l(Z)).        (1.1)

So `F(Z(s))` is nondecreasing and bounded; let `c` be its limit.

**Lemma 1.1.** *If `c>0`, every limit point `Z` of `Z(s)` satisfies `Z_l = J(G_l(Z))` and `N(G_l(Z)) = F(Z) = c` for all `l`.*

*Proof.* The summands in (1.1) are nonnegative, integrable in `s`, and Lipschitz in `s`, so they tend to 0. At a limit point `<G_l,Z_l> = c = N(G_l) > 0`, `||Z_l||_p <= 1`, and the maximiser is unique. ∎

**Lemma 1.2.** *Let `Z` be as in Lemma 1.1. There are `r >= 1`, numbers `zeta_1,...,zeta_r > 0` with `sum_j zeta_j^p = 1`, and for each `l=0,...,L` an orthonormal system `u_l^1,...,u_l^r` in `R^{h_l}` with*

    Z_l = sum_j zeta_j u_l^j (u_{l-1}^j)^T   (all l),     M u_0^j = t_j u_L^j ,  M^T u_L^j = t_j u_0^j ,   t_j = c zeta_j^{p-L} .   (1.2)

*Consequently `P(Z) = sum_j zeta_j^L u_L^j (u_0^j)^T`, and each `t_j` is a singular value of `M`. Moreover:*

1. *if `r=1`, then `zeta_1=1`, `c = t_1`, `P(Z) = u_L u_0^T`;*
2. *if `p<L` and `r>=2`, then `c < s_1`;*
3. *if `p=L`, all `t_j` equal `c`; in particular `r=1` if all nonzero singular values of `M` are simple.*

*Proof.* For `Z = sum z_i x_i y_i^T` (SVD) write `Z^{(b)} = sum z_i^b x_i y_i^T`. By (0.1), `Z_l = J(G_l)` with `N(G_l)=c` means `G_l = c Z_l^{(p-1)}`. Now `W_{l+1}^T G_{l+1} = A_l^T M B_{l+1}^T = G_l W_l^T`; at `Z` this reads `Z_{l+1}^T Z_{l+1}^{(p-1)} = Z_l^{(p-1)} Z_l^T`, that is `(Z_{l+1}^T Z_{l+1})^{p/2} = (Z_l Z_l^T)^{p/2}`, so `Z_{l+1}^T Z_{l+1} = Z_l Z_l^T`. Start from an SVD `Z_1 = sum_{j<=r} zeta_j u_1^j (u_0^j)^T` and put successively `u_{l+1}^j = Z_{l+1} u_l^j/zeta_j`; these are orthonormal and `Z_{l+1} = sum_j zeta_j u_{l+1}^j (u_l^j)^T`. As `||Z_1||_p=1`, `sum zeta_j^p=1`. Then `G_L = M (Z_{L-1}...Z_1)^T = sum_j zeta_j^{L-1} M u_0^j (u_{L-1}^j)^T` equals `c sum_j zeta_j^{p-1} u_L^j (u_{L-1}^j)^T`, which gives `M u_0^j = c zeta_j^{p-L} u_L^j`; `G_1` gives the second relation in the same way. 1. is clear. 2.: `zeta_j<1`, so `c = t_j zeta_j^{L-p} < t_j <= s_1`. 3. is clear. ∎

---

## 2. Proof of Theorem 2

Let `p>L`, `M` of rank 2, `c* = (s_1^{p/(p-L)}+s_2^{p/(p-L)})^{(p-L)/p}`; `c*>s_1`. Take unit vectors `u_0^j,u_L^j` the columns of `V,U`, orthonormal pairs `u_l^1,u_l^2` in the hidden spaces, `zeta_j = (s_j/c*)^{1/(p-L)}` and `Z*_l = sum_j zeta_j u_l^j (u_{l-1}^j)^T`. Then `||Z*_l||_p=1` and `F(Z*) = sum_j s_j zeta_j^L = c* sum_j zeta_j^p = c* > s_1`. By continuity `F > s_1` in a neighbourhood of `(1-delta)Z*` for small `delta>0`, and this point is interior to the set of starts. So `{F > s_1}` has positive measure in the set of starts.

Let `F(Wbar)>s_1` and let `W` be any solution from `Wbar`. As `F(Z(s))` is nondecreasing, `c>s_1`. By Lemma 1.2, `r=1` is impossible (it gives `c=t_1<=s_1`). As `M` has rank 2 and the `(u_0^j,u_L^j)` are orthonormal singular pairs with `t_j>0`, `r=2` and `{t_1,t_2}={s_1,s_2}` with multiplicity. From `zeta_j=(t_j/c)^{1/(p-L)}` and `sum zeta_j^p=1`, `c=c*`, and `P(Z)=sum_j (t_j/c*)^{L/(p-L)} u_L^j(u_0^j)^T`. This is the matrix in Theorem 2 (if `s_1=s_2=s`, use `sum_j u_L^j(u_0^j)^T = M/s = UV^T`). All limit points `Z` have the same `P(Z)`, so `P(W(t))/(1+t)^L=P(Z(s))` converges to it. ∎

The Corollary follows from Theorems 1(a) and 2: the limit in Theorem 2 has rank 2, so it is not `u_1v_1^T`.

---

## 3. Reduction of Theorem 1 to `h_0 = h_L = 2`, `M` diagonal

Let `W` be an early-flow solution from a start for `M=U diag(s_1,s_2)V^T`. Put `W'_1=W_1V`, `W'_L=U^TW_L`, `W'_l=W_l` otherwise, `M'=diag(s_1,s_2)`. The gradients for `(W',M')` are `G'_1=G_1V`, `G'_L=U^TG_L`, and `G'_l=G_l` for `1<l<L`, and `G_1=G_1VV^T`, `G_L=UU^TG_L`. So the nonzero singular values are unchanged. Multiplication by `V` or `U^T` does not increase `||.||_p`. If `X` maximises `<G_1,X>` on the unit ball, then `<G'_1,XV>=<G_1,X>=N(G_1)=N(G'_1)`, so `XV` is a maximiser for `G'_1`; likewise for `L`. Hence `W'` is an early-flow solution for `M'` from a start.

Suppose `G'_1,G'_L` never vanish along `W'`. Then `dW_1/dt=J(G_1)` has row space in the range of `V`, so `W_1(I-VV^T)` is constant in time, and so is `(I-UU^T)W_L`. These belong to different factors (`L>=2`) and `|W_l(t)|<=C(1+t)`, so

    P(W(t)) = U P(W'(t)) V^T + O((1+t)^{L-1}) .                                                                  (3.1)

The map `W -> W'` is linear and surjective, so preimages of null sets are null. Therefore it suffices to prove Theorem 1 for `h_0=h_L=2`, `M=diag(s_1,s_2)`, together with the statement that for a.e. start no `G_l` vanishes along any solution (Prop. 4.2).

---

## 4. Uniqueness for almost every start; volume is not decreased

We work in one of two situations:

* **(S1)** `h_0=h_L=2`, `M=diag(s_1,s_2)` invertible, hidden widths `>=2`, any `p>1`;
* **(S2)** `M != 0` arbitrary, `h_0,h_L>=1`, hidden widths `>=2`, `1<p<=2` (i.e. `alpha>=1`).

### 4.1 The exceptional set `K`

**Case `alpha>=1`.** `K := {W : G_l(W)=0 for some l}`. *`K` is a real algebraic set of dimension `<=D-2`.* `G_l = W_{l+1}^T...W_L^T M W_1^T...W_{l-1}^T` is obtained from `M != 0` by multiplying successively by factors `W_j^T` on the left (`j=L,...,l+1`) or on the right (`j=1,...,l-1`). If `X != 0` is the product so far, `W_j^TX=0` forces `W_j^Tx=0` for a nonzero column `x` of `X`: `h_{j-1}` independent linear equations on `W_j`, and `1<=l<=j-1<=L-1`, so `h_{j-1}>=2`. Similarly `XW_j^T=0` forces `h_j>=2` equations, `1<=j<=l-1`. So at each step the first vanishing has codimension `>=2`.

For `alpha>=1`, `J` is `C^1` on nonzero matrices: `x -> sgn(x)|x|^alpha` is an odd `C^1` function, so by the Daleckii-Krein theorem applied to the dilation `[[0,G],[G^T,0]]` the map `G -> sum sigma_i^alpha x_iy_i^T` is `C^1`, and `N` is `C^1` and positive off 0. So `V(W):=(J(G_l(W)))_l` is `C^1` on `R^D\K`, and solutions which do not meet `K` are the `C^1` solutions of `W'=V(W)`; they are locally unique, forward and backward.

**Case `alpha<1`** (only in (S1)). Let `0=k_0<k_1<...<k_m=L` be the indices `k` with `h_k=2`. Block `i` is `{k_{i-1}+1,...,k_i}`, `C_i=W_{k_i}...W_{k_{i-1}+1}` (a `2x2` matrix), so `P=C_m...C_1`. Widths strictly inside a block are `>=3`. A *proper partial product* of block `i` is `W_{k_i}...W_{l+1}` or `W_l...W_{k_{i-1}+1}` with `k_{i-1}<l<k_i`. Let `K_0` be the set of `W` such that (i) `det C_i=det C_j=0` for some `i != j`, or (ii) some `C_i=0`, or (iii) some proper partial product has rank `<=1`.

*`K_0` is real algebraic of dimension `<=D-2`.* (i): two nonzero polynomials in disjoint sets of variables. (iii): build the product from the left; the first factor is `2xh` with `h>=3` and rank `<=1` has codimension `h-1>=2`; if `Q` has rank 2 then `W -> QW` is a surjection onto `2xh` matrices, `h>=3`, and again rank `<=1` has codimension `>=2`. From the right the argument is the same. (ii): off (iii), `C_i=QW` with `Q` of rank 2 or `Q=I`, so `C_i=0` has codimension 4.

Let `Omega=R^D\K_0`, `d_i=det C_i`, `S_i={d_i=0} ∩ Omega` (disjoint, relatively closed), `S=∪S_i`.

1. On `Omega` outside `S`, all `C_i` are invertible and all proper partial products have rank 2, so every `G_l` has rank 2. On `S_i`, `C_i` has rank 1. If `l` lies in block `i`, then `G_l` contains only invertible `C_j` and proper partial products of block `i`, so it has rank 2. If `l` is not in block `i`, then `G_l=XCY` with `C` equal to `C_i` or `C_i^T`, and `X` (`h_lx2`), `Y` (`2xh_{l-1}`) of rank 2, so `G_l` has rank 1. Thus `G_l != 0` on `Omega`; `V` is continuous on `Omega`, and solutions inside `Omega` are the `C^1` solutions of `W'=V(W)`.
2. `grad d_i != 0` on `S_i`: with `a` the first layer of block `i`, `C_i=QW_a` with `Q` of rank 2, so `W_a -> C_i` is a submersion, and `grad det != 0` at rank-one matrices.
3. `J` is smooth on matrices `XHY` with `H` an invertible `2x2` matrix and `X,Y` of rank 2, as a function of `(X,H,Y)`: write `X=O_XR_X`, `Y=R_YO_Y^T` with orthonormal columns in `O_X,O_Y`; then `J(XHY)=O_X J(R_XHR_Y) O_Y^T`, and `J` is smooth on invertible matrices. So `V` is smooth on `Omega\S`, and near `S_i` the function `g_i=sum_{l in block i}<d(d_i)/dW_l, J(G_l)>`, the derivative of `d_i` along solutions, is smooth.
4. Near a point of `S_i` and for `l` not in block `i`, put `H=R_XCR_Y`, a `2x2` matrix near a nonzero rank-one matrix. Then `H=Q_1 diag(sigma,kappa) Q_2^T` with rotations `Q_1,Q_2` and `sigma>0` smooth in `W` and `kappa=det H/sigma=d_i·(smooth, nonvanishing)`, and `J(H)=(sigma^q+|kappa|^q)^{-1/p} Q_1 diag(sigma^alpha, sgn(kappa)|kappa|^alpha) Q_2^T`. Hence near that point, with `Psi` smooth,

       V(W) = Psi( W, sgn(d_i)|d_i|^alpha, |d_i|^q ) .                                                           (4.1)

Let `E=∪_i{W in S_i : g_i(W)=0}` and `K:=K_0 ∪ E`; `K` is closed and `|K|=0`.

*Local uniqueness off `K`.* Off `S`, `V` is smooth. At a point of `S_i\E` take local coordinates `(y,d)`, `d=d_i`. Along a solution `d'=g_i != 0`, so `d` may be used as parameter, and `dy/dd=Psi_y/g_i` is by (4.1) Lipschitz in `y` and continuous in `d`. So the orbit is unique, and then the time parametrisation as well; the argument is the same backward in time.

### 4.2 Non-compression

In both cases `K` is closed, null, and `G_l != 0` for all `l` off `K`. For `T>=0` let `U_T` be the set of `x` such that no early-flow solution from `x` meets `K` during `[0,T]`. The maximiser map has compact convex values and closed graph, and all solutions have speed `<=C`, so limits of solutions are solutions (Arzela-Ascoli); hence `U_T` is open. On `U_T` the solution is unique on `[0,T]`; `phi_T:U_T -> R^D` denotes its value at time `T`, a continuous map.

**Lemma 4.1.** *For compact `A ⊂ U_T`, `|phi_T(A)|>=|A|`. Hence `|{x in U_T : phi_T(x) in Q}|<=|Q|` for closed `Q`.*

*Proof.* Let `J^e` be mollifications of `J` (with `J(0)=0`). They are smooth, take values in the unit ball of `||.||_p` (averages), and converge to `J` uniformly on compact subsets of `{G != 0}`. The field `V^e(W)=(J^e(G_l(W)))_l` is smooth, bounded, and *divergence free because `G_l` does not depend on `W_l`*. So its flow `phi^e_T` preserves volume. If `e_n->0` and `x_n->x` in `A`, a subsequence of the curves `phi^{e_n}_t(x_n)` converges uniformly on `[0,T]` to a Lipschitz curve, which solves the inclusion: where `G_l != 0` by uniform convergence, where `G_l=0` because the derivative lies in the unit ball. So it is `phi_t(x)`. Therefore `phi^e_T -> phi_T` uniformly on `A`, and for every open `O ⊃ phi_T(A)`, `|A|=|phi^e_T(A)|<=|O|` for small `e`. Take the infimum over `O`. The second statement follows by inner regularity. ∎

**Proposition 4.2.** *For a.e. `x`, no early-flow solution from `x` ever meets `K`. So for a.e. `x` the solution is unique, and `G_l(W(t)) != 0` for all `l` and `t`.*

*Proof.* Fix `R,T` and consider `|x|<=R`, `x not in K`. If some solution from `x` meets `K` during `[0,T]`, let `t*(x)>0` be the least time at which some solution does (attained by compactness). Let `tau=T/n` and `t* in (k tau,(k+1)tau]`, `0<=k<n`. Then `x in U_{k tau}`.

*Hits at an algebraic set `K_1` of dimension `<=D-2`* (`K_1=K` if `alpha>=1`, `K_1=K_0` if `alpha<1`). Then `phi_{k tau}(x)` lies within `C tau` of `K_1` in a fixed ball, a closed set of volume `<=C tau^2`. By Lemma 4.1 and summation over `k`, these `x` have outer measure `<=nC tau^2=CT^2/n -> 0`.

*Hits at `E`* (`alpha<1`). `E` is a countable union of compact sets `E_j`, each in one `S_i` and with a compact neighbourhood `O_j` on which `d_i,g_i` are smooth and `grad d_i != 0`. If the hit is in `E_j` and `tau` is small, the solution is in `O_j` during `[k tau,t*]`; there `|g_i|<=C_j tau` because `g_i=0` at `t*`, and so `|d_i(phi_{k tau}(x))|<=C_j tau^2` because `d_i=0` at `t*`. The set `{|d_i|<=C_j tau^2} ∩ O_j` has volume `<=C_j' tau^2`. The sum over `k<n` again tends to 0. ∎

A start is called **regular** if it satisfies the conclusion of Prop. 4.2. Regular starts have full measure.

**Lemma 4.3.** *For a regular start, `F(W(t))>0` for large `t`; so the limit `c` of §1 is positive.*

*Proof.* By (0.2) `F'>0`, since `G_l != 0`. So if the claim fails, `F(W(t))<0` for all `t`. Euler's identity gives `grad F != 0` where `F != 0`; so by the Lojasiewicz gradient inequality and compactness there are `vt in [1/2,1)`, `c_1>0` with `|grad F(Z)|>=c_1|F(Z)|^{vt}` whenever `||Z_l||_p<=1`. By scaling `|grad F(W)|>=c_1(1+t)^{L-1-L vt}|F(W)|^{vt}`. With (0.2), `d/dt|F|^{1-vt}<=-c_2(1+t)^{L-1-L vt}`. As `L-1-L vt>-1`, the integral of the right side diverges to `-infinity`: contradiction. ∎

### 4.3 Two solutions from the zero start

**Proposition 4.4.** *Let `M != 0` have any rank, `L>=2` and `1<p<infinity`. Then the early flow and the full flow both have more than one solution with `W(0)=0`.*

*Proof.* The zero tuple is a start, and it equals `eps·0` for every `eps>0`. Let `P=P(W)`, and let `R=M` for the early flow and `R=M-P` for the full flow, so that `G_l=A_l^TRB_l^T` in both cases.

*The constant solution.* At `W=0` every `G_l` has at least one factor `W_k=0`, because `L>=2`. So `G_l=0`, every matrix of the unit ball is a maximiser, and `0` is one of them. Hence `W(t)=0` for all `t` is a solution of both flows.

*A solution that leaves zero.* Let `s_1` be the largest singular value of `M`, and let `u_0,u_L` be unit vectors with `Mu_0=s_1u_L`, `M^Tu_L=s_1u_0`. Choose any unit vectors `u_l in R^{h_l}`, `1<=l<=L-1`. For `x>=0` let `W_l=x u_lu_{l-1}^T` for all `l`. Then `P=x^Lu_Lu_0^T`, `A_l=x^{L-l}u_Lu_l^T` for `l<L` and `B_l=x^{l-1}u_{l-1}u_0^T` for `l>1`, while `A_L` and `B_1` are identity matrices. Moreover `Ru_0=lambda u_L` and `R^Tu_L=lambda u_0`, with `lambda=s_1` for the early flow and `lambda=s_1-x^L` for the full flow. Therefore

    G_l = lambda x^{L-1} u_lu_{l-1}^T      (1<=l<=L) .

If `lambda x^{L-1}>0`, the maximiser is `J(G_l)=u_lu_{l-1}^T` by (0.1). If `lambda=0`, then `G_l=0`, and `0` is a maximiser. So for the early flow `x(t)=t` gives a solution: `W_l'=u_lu_{l-1}^T=J(G_l)` for every `t>0`. For the full flow `x(t)=min(t,s_1^{1/L})` gives a solution: for `0<t<s_1^{1/L}` we have `lambda>0` and `W_l'=u_lu_{l-1}^T=J(G_l)`, and for `t>s_1^{1/L}` we have `lambda=0` and `W_l'=0`. Both curves are Lipschitz, start at zero and are not constant. ∎

This does not conflict with Prop. 4.2: the zero tuple belongs to the null set excluded there.

---

## 5. Repelling critical sets

Let `X(Z)=V(Z)-Z`. In the variables `Z=W/(1+t)`, `s=log(1+t)` the early flow, where all `G_l != 0`, is the autonomous equation `dZ/ds=X(Z)`.

Let `H` be the compact group of `g=(g_0,...,g_L)`, `g_l in O(h_l)`, with `g_LM=Mg_0`, acting by `(gW)_l=g_lW_lg_{l-1}^T`. Then `G_l(gW)=g_lG_l(W)g_{l-1}^T`, so `V` and `X` are equivariant, and the action is by isometries.

**Lemma 5.1.** *Let `c>0`, `p<L`. The set of tuples (1.2) with this `c` is a finite union of `H`-orbits, which are compact smooth submanifolds.*

*Proof.* The `t_j` lie in the finite set of singular values of `M`, and `r<=rank M`. For given `(t_1,...,t_r)`, the `zeta_j=(c/t_j)^{1/(L-p)}` are determined. If `(u_l^j)`, `(w_l^j)` are two systems with the same `t_j`, there are `g_l in O(h_l)`, `1<=l<L`, with `g_lu_l^j=w_l^j`; and `g_0,g_L` with `g_0u_0^j=w_0^j`, `g_Lu_L^j=w_L^j`, `g_LM=Mg_0`: on the right singular space of each singular value `s>0` choose an orthogonal map taking the `u_0^j` with `t_j=s` to the `w_0^j`, let `g_L` act on the left singular space by the corresponding map `g_L(Mv/s)=M(g_0v)/s`, and take the identity on the null spaces of `M` and `M^T`. So the tuples with given `(t_j)` form one orbit. ∎

**Lemma 5.2.** *Let `Kc` be one `H`-orbit of zeros of `X`. Suppose `V` is `C^1` near `Kc` and `DV(Z)` has an eigenvalue with real part `>1` at one (hence every) `Z in Kc`. Then the set of regular starts whose solution satisfies `dist(Z(s),Kc) -> 0` is null.*

*Proof.* For `y in Kc` let `R^D=E_u(y) ⊕ E_c(y)` be the splitting into the spectral subspaces of `DX(y)=DV(y)-I` for eigenvalues with real part `>0` and `<=0`, and `Pi_u,Pi_c` the projections. `E_u != 0`. As `X=0` on `Kc`, `T_yKc ⊂ ker DX(y) ⊂ E_c(y)`. Let `2beta` be the least positive real part of an eigenvalue. Define

    |v|_y^2 = ∫_0^∞ |e^{-x DX(y)}v|^2 e^{2 beta x}dx  (v in E_u(y)),    |v|_y^2 = ∫_0^∞ |e^{x DX(y)}v|^2 e^{-beta x/2}dx  (v in E_c(y)).

Along `v'=DX(y)v` one finds `(|v|_y^2)'=2beta|v|_y^2+|v|^2` on `E_u`, and `(|v|_y^2)'=(beta/2)|v|_y^2-|v|^2` on `E_c`. So `|v|_y` grows at rate at least `beta` on `E_u` and at most `beta/4` on `E_c`. By equivariance (`E_u(gy)=gE_u(y)`, `|gv|_{gy}=|v|_y`) these data depend smoothly on `y in Kc`, with uniform constants. Let `pi` be the nearest-point projection on `Kc`, smooth near `Kc`.

Let `z(s), z~(s)` be two solutions within distance `d_0` of `Kc`, `Delta=z~-z`, `|Delta|<=d_1`, `y(s)=pi(z(s))`, `n_u=|Pi_u(y)Delta|_y`, `n_c=|Pi_c(y)Delta|_y`. Since `V` is `C^1`, `Delta'=X(z~)-X(z)=DX(y)Delta+o(1)|Delta|`, and `|y'|<=C|X(z)|=o(1)`, where `o(1)->0` as `d_0,d_1->0`. So for small `d_0,d_1`

    n_u' >= (3beta/4) n_u - (beta/8) n_c ,       n_c' <= (3beta/8) n_c + (beta/8) n_u .                          (5.1)

*Claim.* There are `d_0<d_1` such that if `z,z~` are distinct solutions which stay within `d_0` of `Kc` for all `s>=s_0`, and `|Delta(s_0)|<=d_1`, then `n_u(s_0)<n_c(s_0)`. Otherwise `n_u>=n_c` at `s_0`. By (5.1) this persists while `|Delta|<=d_1`, and `n_u'>=(beta/2)n_u`, so there is a first time at which `|Delta|=d_1`. There `|Pi_u(y)Delta|>=c_1d_1`, with `c_1>0` depending only on `Kc`. But `|Delta-(pi(z~)-pi(z))|<=2d_0`, and `pi(z~)-pi(z)` is within `C d_1^2` of `T_yKc ⊂ ker Pi_u(y)`; so `|Pi_u(y)Delta|<=C(d_0+d_1^2)`. This is a contradiction if first `d_1` and then `d_0` is chosen small.

Let `Tr` be the closed set of all `z` with `dist(z,Kc)<=d_0` whose forward orbit under `dZ/ds=X(Z)` stays within `d_0` of `Kc`. By the claim, and by continuity of `Pi_u,Pi_c,|.|_y` in `y`, every point has a neighbourhood in which any two points of `Tr` satisfy `|Pi_u(y_0)Delta|<=C|Pi_c(y_0)Delta|` for a fixed `y_0`. So there `Tr` lies in a Lipschitz graph over `E_c(y_0)`, whose dimension is `<D`. Hence `|Tr|=0`.

If `x` is regular and `dist(Z(s),Kc)->0`, then `phi_n(x) in (1+n)Tr` for some integer `n`. By Lemma 4.1 these `x` form a null set for each `n`. ∎

**Lemma 5.3.** *Let `p<L` and let `Z` be a tuple (1.2). Suppose `V` is `C^1` near `Z`.*
1. *If `r>=2`, `DV(Z)` has the eigenvalue `Lambda=(L-1)/(p-1)>1`.*
2. *If `r=1`, `1<p<=2` and `t_1<s_1`, then `DV(Z)` has the eigenvalue `s_1/t_1>1`.*

*Proof.* 1. For `y in (0,infinity)^r` let `Z(y)_l=sum_j y_ju_l^j(u_{l-1}^j)^T`. Then `G_l(Z(y))=sum_j t_jy_j^{L-1}u_l^j(u_{l-1}^j)^T`, so `V(Z(y))=Z(psi(y))` with `psi_j(y)=(t_jy_j^{L-1})^alpha/nu(y)`, `nu` a common factor. In coordinates `w_j=log y_j`, the derivative of `psi` at the fixed point `zeta` is `w -> Lambda w-(common shift)(1,...,1)`, and `(1,...,1)` is mapped to 0 because `psi` is homogeneous of degree 0. So on the quotient by `(1,...,1)`, of dimension `r-1>=1`, it is multiplication by `Lambda`. Thus `Lambda` is an eigenvalue of `D psi(zeta)`, hence of `DV(Z)`.

2. `Z_l=u_lu_{l-1}^T`, `Mu_0=t_1u_L`, `M^Tu_L=t_1u_0`. Choose unit vectors `v,u` with `Mv=s_1u`, `M^Tu=s_1v`; as `t_1 != s_1`, `v⊥u_0`, `u⊥u_L`. Let `W_1=u_1(u_0+xv)^T`, `W_L=(u_L+yu)u_{L-1}^T`, `W_l=Z_l` otherwise. Then `G_l=(t_1+s_1xy)u_lu_{l-1}^T` for `1<l<L`, `G_1=u_1(t_1u_0+s_1yv)^T`, `G_L=(t_1u_L+s_1xu)u_{L-1}^T`. For rank-one `G`, `J(G)=G/|G|`. So `V(W)_l=Z_l+O(x^2+y^2)` for `1<l<L`, `V(W)_1=u_1(u_0+(s_1/t_1)yv)^T+O(x^2+y^2)` and `V(W)_L=(u_L+(s_1/t_1)xu)u_{L-1}^T+O(x^2+y^2)`. So `DV(Z)` maps the direction `(x,y)` to `(s_1/t_1)(y,x)`, and `(1,1)` is an eigenvector. ∎

---

## 6. Proof of Theorem 4, and rank-two critical points in Theorem 1

**Theorem 4.** We are in (S2) with `p<L`. Take a regular start. By Lemma 4.3 `c>0`, and by Lemmas 1.1, 1.2 all limit points have the form (1.2) with this `c`. If `c=s_1`, then `r=1` by Lemma 1.2.2, `t_1=s_1`, and `P(Z)=u_Lu_0^T` with `Mu_0=s_1u_L`, `M^Tu_L=s_1u_0`: this is the conclusion of Theorem 4. Suppose `c<s_1`. There are finitely many such values `c`, because `c=(sum_j t_j^{-p/(L-p)})^{-(L-p)/p}`. The limit set of `Z(s)` is connected and contained in a finite union of disjoint compact orbits (Lemma 5.1), so `dist(Z(s),Kc)->0` for one orbit `Kc`. Near `Kc` `V` is `C^1`, since `N(G_l)=c>0` there and `alpha>=1`. By Lemma 5.3 (`r>=2`, or `r=1` and `t_1=c<s_1`) and Lemma 5.2, these starts form a null set. If `s_1` is simple, `u_Lu_0^T=u_1v_1^T`. ∎

**Lemma 6.1.** *In (S1) with `p<L`, the set of regular starts having a limit point (1.2) with `r=2` is null.*

*Proof.* For `r=2`, `{t_1,t_2}={s_1,s_2}` with multiplicity, so `c=c_*:=(s_1^{-p/(L-p)}+s_2^{-p/(L-p)})^{-(L-p)/p}<s_2`. So all limit points have `F=c_*<s_2`, hence `r=2` (for `r=1`, `c in {s_1,s_2}`), and they lie in finitely many orbits; as before `Z(s)` tends to one orbit `Kc`. At `Z in Kc` all `Z_l` have rank 2 and `P(Z)` is invertible; so `G_l=A_l^TMB_l^T` with `A_l,B_l` of rank 2, and by item 3 of §4.1 (which does not use `alpha<1`) `V` is smooth near `Kc`. Apply Lemmas 5.3.1 and 5.2. ∎

---

## 7. Alignment with the smaller singular value

In this section (S1) holds, `1<p<=L` and `s_1>s_2`.

**Proposition 7.1.** *The set of regular starts with `c=s_2` is null.*

By Lemma 1.2, for `c=s_2` every limit point has `r=1` (for `p<L`, `r=2` gives `c_*<s_2`; for `p=L` use Lemma 1.2.3). Interchange the two coordinates of `R^{h_0}` and of `R^{h_L}` and write

    M = diag(sigma,s') ,   sigma=s_2 ,  s'=s_1 ,   r:=s'/sigma > 1

(the rank `r` of §1 does not occur any more). Limit points are `Z_l=u_lu_{l-1}^T` with `Mu_0=sigma u_L`, `M^Tu_L=sigma u_0`, so `u_0=u_L=±e_1`, and after changing the sign of all `u_l`, `u_0=u_L=e_1`. Let `Mfd` be the compact set of all such `Z`. So `dist(W(t)/t,Mfd)->0`.

Suppose the set in Prop. 7.1 has positive measure (it is Borel, as `c` is a limit of continuous functions on the set of regular starts). By Egorov's theorem and inner regularity there is a compact subset `B`, `|B|>0`, on which `dist(W(t)/t,Mfd)->0` uniformly. **All constants, and all `o(1)` as `t->infinity`, are uniform over the solutions started in `B`; `t>=T_1` with `T_1` large.**

### 7.1 Coordinates

Near `t·Mfd` write `W_l=a_lp_lr_l^T+E_l`, with `a_l` the largest singular value, `|p_l|=|r_l|=1`, `E_lr_l=0`, `p_l^TE_l=0`. Signs are chosen so that `r_1` is close to `e_1`, `p_l` is close to `r_{l+1}`, and then `p_L` is close to `e_1`. Put

    vartheta_l=r_{l+1}-p_l (1<=l<=L-1),  phi=p_L·e_2 ,  psi=r_1·e_2 ,  theta=|(vartheta_1,...,vartheta_{L-1},phi,psi)| ,  e=max_l|E_l|/t .

Let `q_1^l,q_2^l` be the top left and right singular vectors of `G_l`, with signs making them close to `p_l,r_l`, `q_1'^l,q_2'^l` the second ones, `sigma_1^l>sigma_2^l` the singular values (`G_l` has rank `<=2`), `rho_l=sigma_2^l/sigma_1^l`, `rho=max rho_l`. By (0.1)

    J(G_l)=j_1q_1q_2^T+j_2q_1'q_2'^T ,   j_1=(1+rho_l^q)^{-1/p} ,  j_2=rho_l^alpha j_1 .                          (7.1)

On `B`, `theta,e,rho->0`, `a_l/t->1`, `sigma_1^l=(1+o(1))sigma t^{L-1}`, `F=(1+o(1))sigma t^L`.

**Lemma 7.2.** *Near `t·Mfd`, up to errors `O(e theta)`:*

    q_1^l=r_{l+1} (l<L),   q_1^L=Mr_1/|Mr_1| ,   q_2^l=p_{l-1} (l>1),   q_2^1=M^Tp_L/|M^Tp_L| .

*Proof.* By homogeneity take `t=1`. Near a point of `Mfd`, using smooth local orthonormal frames of `p_l^⊥,r_l^⊥`, the tuple `W` has smooth coordinates consisting of the `a_l`, of `p_1,...,p_{L-1}`, of `Th=`(tangential coordinates of `r_{l+1}` relative to `p_l`; `phi,psi`), `|Th| ~ theta`, and of matrices `Eh_l` of size `(h_l-1)x(h_{l-1}-1)` representing `E_l`. Each difference `f` in the Lemma is a smooth function of these coordinates, as the top singular value of `G_l` is simple. We show that `f=0` if `Eh=0` and that `f=0` if `Th=0`. Then `f(Th,Eh)=∫∫ (d^2/dxdy) f(x Th,y Eh)dxdy=O(|Th||Eh|)`, uniformly by compactness.

*`Eh=0`.* All `W_l=a_lp_lr_l^T`, so `A_l` is a nonzero multiple of `p_Lr_{l+1}^T` (`l<L`) and `B_l` of `p_{l-1}r_1^T` (`l>1`). So `G_l` is a positive multiple of `r_{l+1}p_{l-1}^T` (`1<l<L`), of `Mr_1p_{L-1}^T` (`l=L`), of `r_2(M^Tp_L)^T` (`l=1`).

*`Th=0`.* Then `r_{l+1}=p_l`, `r_1=p_L=e_1`, and `W_lr_l=a_lp_l`, `W_l^Tp_l=a_lr_l`. With `Me_1=M^Te_1=sigma e_1`, `G_lp_{l-1}=A_l^TMB_l^Tp_{l-1}` (with `p_0:=e_1`) is a positive multiple of `A_l^TMe_1=sigma A_l^Tp_L`, i.e. of `p_l` (`=r_{l+1}` for `l<L`; `=e_1` for `l=L`), and in the same way `G_l^Tp_l` is a positive multiple of `p_{l-1}`. So `(p_l,p_{l-1})` is a singular pair of `G_l`, and it is the top one, by closeness. ∎

### 7.2 Evolution of the angles and of `a_l`, `E_l`

**Lemma 7.3.** *On `B`, as `t->infinity`,*

    t vartheta_l' = -2vartheta_l+o(1)theta ,   t phi' = -phi+r psi+o(1)theta ,   t psi' = -psi+r phi+o(1)theta ,      (7.2)
    a_l' = 1+O(theta^2+rho^q) + O(rho^alpha theta^2),     |E_l|' <= C(theta^2+rho^alpha)+C|E_l|theta/t .                (7.3)

*Proof.* Fix `l`, `W=W_l`, `X=W_l'=J(G_l)`, and let `⊥` denote projection off `p` resp. `r`. Differentiating `Wr=ap` and `W^Tp=ar`,

    a'=p^TXr ,   a p'=(Xr)_⊥+E r' ,   a r'=(X^Tp)_⊥+E^Tp' .                                                      (7.4)

By Lemma 7.2, `|q_1-p|+|q_2-r|<=C theta`. By (7.1) `Xr=j_1(q_2·r)q_1+j_2(q_2'·r)q_1'`, with `q_2·r=1+O(theta^2)`, `q_2'·r=q_2'·(r-q_2)=O(theta)`, `|(q_1)_⊥|=O(theta)`, `j_1=1+O(rho^q)`. So `(Xr)_⊥=(q_1)_⊥+o(1)theta`, and likewise `(X^Tp)_⊥=(q_2)_⊥+o(1)theta`. By (7.4), `tp'=(q_1)_⊥+o(1)theta`, `tr'=(q_2)_⊥+o(1)theta`. By Lemma 7.2, for `l<L`: `(q_1^l)_⊥=vartheta_l-(p_l·vartheta_l)p_l+O(e theta)=vartheta_l+o(1)theta` and `(q_2^{l+1})_⊥=-vartheta_l+o(1)theta`; so `t vartheta_l'=t r_{l+1}'-t p_l'=-2vartheta_l+o(1)theta`. Next, `Mr_1/|Mr_1|=(1,r psi)+O(theta^2)` and `p_L=(1,phi)+O(theta^2)`, so `t phi'=(q_1^L)_⊥·e_2+o(1)theta=r psi-phi+o(1)theta`; `psi` is the same with the roles exchanged.

(7.3): `a'=p^TXr` and the expansion of `Xr` give the first statement. For the second, `E'=X-(apr^T)'`; as `p^TE=0`, `Er=0`, we get `E'=(I-pp^T)X(I-rr^T)-pp'^TE-Er'r^T`. The first term is `j_1(q_1)_⊥(q_2)_⊥^T+O(j_2)=O(theta^2+rho^alpha)`, and `|p'|+|r'|<=C theta/t`. ∎

**Lemma 7.4.** *For every `eta in (0,1/4)`, `theta<=C t^{-2+2eta}`.*

*Proof.* Let `Th_+=(phi+psi)/sqrt2` and let `Th_-` be the vector of `(phi-psi)/sqrt2` and all `vartheta_l`. The linear part of (7.2) multiplies `Th_+` by `r-1>0`, `(phi-psi)/sqrt2` by `-1-r<-2`, and `vartheta_l` by `-2`. So for `eta>0` small compared with `r-1` and `t` large

    t|Th_+|' >= (r-1-eta)|Th_+|-eta|Th_-| ,     t|Th_-|' <= -(2-eta)|Th_-|+eta|Th_+| .

If `|Th_+|>=|Th_-|` and `Th_+ != 0` at some time `>=T_1`, then `t(|Th_+|-|Th_-|)'>0` as long as this holds, so it holds forever, and `t|Th_+|'>=(r-1-2eta)|Th_+|`: `|Th_+|` grows without bound, contradicting `theta->0`. So `|Th_+|<=|Th_-|` for all `t>=T_1`, hence `t|Th_-|'<=-(2-2eta)|Th_-|`. (For smaller `eta` the bound only improves, with a larger constant.) ∎

### 7.3 `rho` is controlled by `e`

For the second compound `Λ²`: `|Λ²W_k|=|a_kp_kr_k^T∧E_k+Λ²E_k|<=C t^2e`, and `sigma_1^lsigma_2^l=|Λ²G_l|<=C prod_{k != l}|Λ²W_k|<=C(t^2e)^{L-1}`. Dividing by `(sigma_1^l)^2 ~ t^{2(L-1)}`,

    rho_l <= C e^{L-1} ,      rho^alpha <= C e^Lambda ,   Lambda=(L-1)/(p-1)>=1 .                                  (7.5)

**Proposition 7.5.** *On `B`, `|E_l(t)|<=C` and `|a_l(t)-t|<=C` for `t>=T_1`.*

*Proof for `p<L`.* Here `Lambda>1`. Let `m(t)=1+max_l|E_l|`, so `e<=m/t`. By (7.3), (7.5) and Lemma 7.4 (with `eta=1/8`), a.e.

    t m'/m <= C t theta^2 + C e^{Lambda-1} + C theta .

The right side tends to 0, so `m<=Ct^{1/2}` and `e<=Ct^{-1/2}`. Then the right side is `O(t^{-c})`, `c>0`, which is integrable with respect to `dt/t`. So `m<=C`. Finally `|a_l'-1|<=C(theta^2+rho^alpha)<=C(t^{-3}+t^{-Lambda})` for large `t` (note `rho^q<=rho^alpha`), which is integrable.

*Proof for `p=L`.* Now `Lambda=1`, `alpha=1/(L-1)`, `q=L/(L-1)`, and (7.5) is not enough. Let `S=s_1s_2 det P(W)`, `kappa=S/F`, `k=kappa t^{-L}`. As `|det P|<=prod_k|Λ²W_k|<=C(t^2e)^L`, `|k|<=Ce^L->0`.

(i) *Derivative of `kappa`.* In the frames of `G_l` let `a^l=q_1^TW_lq_2`, `b^l=q_1^TW_lq_2'`, `b'^l=q_1'^TW_lq_2`, `e^l=q_1'^TW_lq_2'`. By multiplicativity of `Λ²`, `S=<Λ²M,Λ²P>=<Λ²G_l,Λ²W_l>=sigma_1^lsigma_2^l(a^le^l-b^lb'^l)` for each `l`, and `F=<G_l,W_l>=sigma_1^la^l+sigma_2^le^l`. As `G_l` does not depend on `W_l`, the contribution of `W_l'=J(G_l)` to `S'` is `sigma_1sigma_2(aj_2+ej_1)`; and `F'=sum_lsigma_1(1+rho_l^q)^{1/q}`. With `x_l=e^l/a^l`, `kappa'=S'/F-SF'/F^2` is the sum over `l` of (index `l` omitted)

    sigma_2/(1+rho x) · [ j_2 + x( j_1-(1+rho^q)^{1/q}/(1+rho x) ) + (bb'/a^2)(1+rho^q)^{1/q}/(1+rho x) ] .        (7.6)

Here `W_l=a_lp_lr_l^T+E_l`, `q_1^TE_l=(q_1-p_l)^TE_l=O(theta|E_l|)`, `r_l·q_2'=O(theta)`, etc., so `a^l=(1+o(1))t`, `|b^l|+|b'^l|<=Ct theta`, `|x_l|<=C(theta^2+e)=o(1)`. The middle term in the bracket is `O(|x|(rho^q+rho|x|))=o(1)rho^alpha`, because `alpha<=1<q`; `j_2=(1+o(1))rho^alpha`; the last is `O(theta^2)`. Since `sigma_2^l=rho_lsigma_1^l=(1+o(1))sigma t^{L-1}rho_l` and `rho_l·rho_l^alpha=rho_l^q`, there is a constant `C_1` such that, for `t` large, (7.6) is at least

    t^{L-1} [ (1-o(1)) sigma rho_l^q - C_1 rho_l theta^2 ] .

Young's inequality with the conjugate exponents `q` and `p` gives, for every fixed number `delta>0` and all values of `rho_l` and `theta`,

    rho_l theta^2 <= delta rho_l^q + C(delta) theta^{2p} ,     C(delta) = (delta q)^{-p/q}/p .

Here `delta` does not depend on `t`, and `C(delta)` grows without bound as `delta->0`. Let `eta_0>0`. Take `delta=eta_0sigma/(2C_1)`, and then `t` so large that the `o(1)` above is at most `eta_0/2`. As `p=L`, summation over `l` gives, with `s=log t`, `t` large (depending on `eta_0`) and a constant `C` that depends on `eta_0` but not on `t` or on the solution,

    dk/ds >= -Lk+(1-eta_0)sigma sum_l rho_l^q - C theta^{2L} .                                                    (7.7)

(ii) *Lower bound for `sum rho_l^q`.* `det P=Λ²A_l·Λ²B_{l+1}` for `1<=l<=L-1` (row times column, `B_{l+1}=W_l...W_1`), `sigma_1^lsigma_2^l=|Λ²G_l|=s_1s_2|Λ²A_l||Λ²B_l|`, and `Λ²A_L=Λ²B_1=1`. So

    |det P|^{L-1} <= prod_{l=1}^{L-1}|Λ²A_l||Λ²B_{l+1}| = prod_{l=1}^L|Λ²A_l||Λ²B_l| = (s_1s_2)^{-L}prod_l(sigma_1^l)^2rho_l .

Insert `s_1s_2|det P|=|k|t^LF=(1+o(1))sigma|k|t^{2L}`, `sigma_1^l=(1+o(1))sigma t^{L-1}`, `s_1s_2=r sigma^2`: `prod_lrho_l>=(1-o(1)) r sigma^{1-L}|k|^{L-1}`. By the inequality of the arithmetic and geometric means, with `q/L=1/(L-1)=alpha`,

    sigma sum_l rho_l^q >= L sigma (prod_l rho_l)^{q/L} >= (1-o(1)) L r^alpha |k| .                                (7.8)

(iii) *Conclusion.* `r^alpha>1`. Choose `c_0 in (0,1)` and `eta_0>0` with `(1-3eta_0)r^alpha>=1+c_0`. Using (7.8) for the part `(1-2eta_0)` of the sum in (7.7), for `t` large

    dk/ds >= -Lk+L(1+c_0)|k|+eta_0sigma sum_lrho_l^q-C theta^{2L} .                                                (7.9)

By Lemma 7.4 the last term is `>=-C'g(s)`, `g=e^{-(4-4eta)Ls}`, where `eta` is so small that `4-4eta>2+c_0`. If `k>0` and `Lc_0k>2C'g` at some time, then `dk/ds>=(Lc_0/2)k` from then on (`k` increases, `g` decreases), contradicting `k->0`. So `k<=Cg` always. For the negative part `n=max(-k,0)`, (7.9) gives `dn/ds<=-L(2+c_0)n+Cg`, so `n<=Ct^{-L(2+c_0)}`. Hence `|k|<=Ct^{-L(2+c_0)}`, and integrating (7.9) over an `s`-interval of length one, `∫sum_lrho_l^qds<=Ct^{-L(2+c_0)}`. By Hölder's inequality, with `alpha/q=1/p=1/L`, `∫rho^alpha ds<=Ct^{-(2+c_0)}`. In the variable `t`, `∫_t^{et}rho^alpha dt'<=Ct^{-1-c_0}`, so `∫_{T_1}^∞rho^alpha dt<infinity`. Also `theta^2` and `theta/t` are integrable in `t`. By (7.3) and Gronwall's inequality `|E_l|<=C`, and `|a_l-t|<=C`, as `rho^q<=rho^alpha`. ∎

### 7.4 The volume count

Let `Nh=sum_{l=1}^{L-1}(h_l-1)` and choose `eta<1/4` with `2eta(Nh+2)<=1`. By Lemma 7.4 and Prop. 7.5, `phi_t(B)` is contained, for `t>=T_1`, in the set `R_t` of all `W` near `t·Mfd` with

    |a_l-t|<=C ,  |E_l|<=C ,  |r_{l+1}-p_l|<=Ct^{-2+2eta} (1<=l<L) ,  |phi|,|psi|<=Ct^{-2+2eta} .

In the coordinates `(a_l,p_l,r_l,E_l)`, with `E_l` represented by an `(h_l-1)x(h_{l-1}-1)` matrix in local orthonormal frames, Lebesgue measure on `W_l` has a density `<=Ca_l^{(h_l-1)+(h_{l-1}-1)}` near `t·Mfd`. As `h_0=h_L=2`, the total power is `t^{2Nh+2}`. The variables `a_l,E_l` range over sets of bounded measure; `p_1,...,p_{L-1}` are free; `r_{l+1}` is confined to a set of measure `<=Ct^{-(2-2eta)(h_l-1)}` on its sphere, and `r_1`, `p_L` to arcs of length `<=Ct^{-2+2eta}`. So

    |R_t| <= C t^{2Nh+2-(2-2eta)(Nh+2)} = C t^{-2+2eta(Nh+2)} <= C t^{-1} -> 0 .

But `B` is a compact subset of `U_t`, so `|R_t|>=|phi_t(B)|>=|B|>0` by Lemma 4.1. This contradiction proves Prop. 7.1. ∎

---

## 8. Proof of Theorem 1

By §3 we may assume (S1). Take a regular start; by Lemma 4.3 `c>0`.

(a) `s_1>s_2`, `p<=L`. By Lemma 1.2, `c in {s_1,s_2}` if limit points have `r=1`, and `r=2` is possible only for `p<L`. By Lemma 6.1 and Prop. 7.1, after discarding a null set of starts, `c=s_1` and all limit points have `r=1`, `Mu_0=s_1u_L`, `M^Tu_L=s_1u_0`; so `P(Z)=u_Lu_0^T=e_1e_1^T`. Hence `P(W(t))/t^L->e_1e_1^T`, which by (3.1) gives `u_1v_1^T` in general.

(b) `s_1=s_2=s`, `p<L`. By Lemma 6.1, off a null set all limit points have `r=1`, so `P(Z)=xx^T` with `x=u_0=u_L`, `|x|=1`. By (3.1) this gives (b).

In both cases the solution of the reduced problem is unique and its `G_l` never vanish, so the statement holds for *every* solution from a.e. start. ∎

---

## 9. Proof of Theorem 3

Let `1<p<=L`, `s_1>s_2`, `d:=s_1-s_2`. Let `Wbar` be a start for which the conclusion of Theorem 1(a) holds; we show the claim for `Wbar`. Suppose it fails. Then there are `eta>0`, `eps_n->0` and solutions `W^n` of the full flow from `eps_nWbar` whose supremum is `>=eta`. Write `P=P(W^n)`, `T=t+eps_n`.

*Norms.* `||W_l^n||_p<=T`. Since `p/L<=1`, `||P||_F<=||P||_1<=||P||_{p/L}<=prod||W_l^n||_p<=T^L`.

*Early phase.* `Y^n(x)=eps_n^{-1}W^n(eps_nx)` starts at `Wbar`, has speed `<=1` in `||.||_p`, and solves the inclusion with `G_l=A_l^T(M-eps_n^LP(Y^n))B_l^T` (positive factors do not change the set of maximisers). Along a subsequence it converges locally uniformly; since the maximiser map has closed graph and convex values, the limit `Y` is an early-flow solution from `Wbar`. So `F(Y(x))/(1+x)^L -> <M,u_1v_1^T>=s_1`. Given `delta>0` choose `x_0` with `F(Y(x_0))>=(s_1-delta)(1+x_0)^L`.

*A monotone quantity.* Let `R=M-P`, `f(t)=<M,P>-||P||_F^2/2`. Then a.e. `f'=<R,P'>=sum_l<G_l,W_l'>=sum_lN(G_l)`, and `<G_l,W_l>=<R,P>`, so `N(G_l)>=<R,P>/T` (trivially if `<R,P><0`). As `<R,P>=f-||P||_F^2/2>=f-T^{2L}/2`,

    f' >= (L/T)(f-T^{2L}/2) ,  that is   ( f T^{-L}+T^L/2 )' >= 0 .                                              (9.1)

At `t_n=eps_nx_0`, `f(t_n)>=(s_1-2delta)(eps_n(1+x_0))^L` for large `n` in the subsequence. So for `t>=t_n`

    f(t) >= (s_1-2delta)T^L-T^{2L}/2 .                                                                             (9.2)

*Conclusion.* Let `t>=t_n`, `x:=T^L<=d`, `Q=P/T^L`; `||Q||_F<=||Q||_1<=1`. By (9.2)

    <M,Q>+(x/2)(1-||Q||_F^2) >= s_1-2delta .                                                                       (9.3)

Let `q_i=u_i^TQv_i`. Then `|q_1|+|q_2|<=||Q||_1<=1`, `<M,Q>=s_1q_1+s_2q_2`, `||Q||_F^2>=q_1^2`. If `q_1<0`, the left side of (9.3) is `<=s_2+x/2<=s_1-d/2`, impossible for `delta<d/4`. If `q_1>=0`, it is at most

    s_1q_1+s_2(1-q_1)+(x/2)(1-q_1^2) = s_1-(d-x)(1-q_1)-(x/2)(1-q_1)^2 .

So `(d-x)(1-q_1)+(x/2)(1-q_1)^2<=2delta`. For `x<=d/2` this gives `1-q_1<=4delta/d`; for `d/2<=x<=d` it gives `(1-q_1)^2<=8delta/d`. In all cases

    ||P-T^Lu_1v_1^T||_F^2 = T^{2L}(||Q||_F^2-2q_1+1) <= 2T^{2L}(1-q_1) <= 2d^2 max(4delta/d,(8delta/d)^{1/2}) .

For `t<=t_n`, `||P||_F` and `t^L` are at most `(eps_n(1+x_0))^L->0`. If `t<=d^{1/L}` but `T^L>d`, then `t>d^{1/L}-eps_n`, and `P` and `t^L` differ by `O(eps_n)` from their values at time `d^{1/L}-eps_n`, because the speed is bounded. Finally `T^L-t^L->0` uniformly on `[0,d^{1/L}]`. So the limsup of the suprema along the subsequence is at most `(2d^2max(4delta/d,(8delta/d)^{1/2}))^{1/2}`, which is `<eta` for small `delta`: contradiction. Since `P=(s_1-s_2)u_1v_1^T+o(1)` at `t=d^{1/L}`, there `M-P=s_2UV^T+o(1)`. ∎

---

## 10. What the program checks

The external script tests numerically: the duality map; the critical tuples (1.2), the order of their values and the eigenvalues of Lemma 5.3 (finite-difference Jacobians, also for targets of rank 3); the `O(e theta)` estimate of Lemma 7.2 including its two exact cases; the angle equations (7.2) (in both tests the program computes `theta` as defined in §7.1 from the top singular vectors of the sampled `W_l`, and it reports the error in Lemma 7.2 divided by `e theta` and the remainder in (7.2) divided by `theta`); the formulas for `S`, `S'`, `F'` and (7.6); (7.5); the product inequality and the constant in (7.8); the density exponent in §7.4; the inequality after (9.3); the exponent bookkeeping in exact rationals; and simulations of Theorems 1-4. The null-set statements (§§4, 5, 7.4) rest on the proof, not on the program.
