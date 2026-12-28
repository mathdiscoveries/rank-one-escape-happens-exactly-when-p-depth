# The Lean proof

This file compares [the written proof](sources/proof.md) with the Lean 4 library. All names are in
the namespace `SchattenSteepestFlowDeepLinearNetworksEscapes`, and all proof files are in
`SchattenSteepestFlowDeepLinearNetworksEscapes/`. The 11 compared theorems are proved in
`Main.lean` and exported by `Solution.lean`.

## Where the Lean proof takes another route

1. **No reduction to `h_0 = h_L = 2` (Section 3).** Rather than projecting `(W_1, ..., W_L)` onto
   the `2 × 2` subspace of `U, V` and bounding the discarded orthogonal complement via (3.1), the
   Lean library works directly in the original dimensions `h_0, ..., h_L` throughout `UniqueAE`,
   `Regular`, `LevelRepel`, and `TrapStatic`–`TrapVolume`.
2. **Discrete measure-preserving sweeps and integrable minors (Section 4).** Rather than stratifying
   `R^D \ K` into smooth/singular pieces, mollifying `J`, and invoking the Łojasiewicz gradient
   inequality, Lean builds measure-preserving discrete coordinate sweeps (`Sweep.lean`,
   `GoodSolution.lean`), proves pullback measure bounds (`pullback_null`, `pullback_measure_le`),
   proves integrability of inverse powers of entry-affine polynomials (`AffineIntegrable.lean`),
   and deduces almost-everywhere uniqueness, nonvanishing gradients, and eventual positive
   alignment directly (`Minor.lean`, `EarlyUnique.lean`, `UniqueAE.lean`, `Regular.lean`,
   `AlignmentPositive.lean`).
3. **Direct level repulsion (Section 5).** Instead of constructing integral Lyapunov norms along a
   nearest-point projection onto one orbit `Kc`, `Repel.lean`, `RepelForm.lean`, and
   `LevelRepel.lean` work directly on a compact critical level `levelSet p M c` using a local
   quadratic form on the tangent/unstable directions and `pullback_null`.
4. **Propagated unit vectors, `e2` determinant replacement, and anisotropic box covering (Section 7).**
   Instead of local SVD frames `(a_l, p_l, r_l, E_l)`, Egorov's theorem, and a Jacobian density on
   `(a_l, p_l, r_l, E_l)`, Lean tracks forward/backward propagated unit vectors `uh` and `bh`
   (`TrapStatic.lean`, `TrapAngles.lean`, `TrapOde.lean`), uses the second elementary symmetric
   invariant `e2 M P = (⟨M, P⟩^2 - ⟨M P^T M, P⟩) / 2` in place of `s_1 s_2 det P` (`TrapDet.lean`,
   `TrapCrit.lean`), proves `dsize = O(t^η)` for `p < L` (`TrapSize.lean`) and `dsize = O(1)` for
   `p = L` (`TrapCrit.lean`), and covers the trapped set at time `t` by rotated anisotropic
   coordinate boxes over a `δ`-net of the hidden spheres (`TrapVolume.lean`).

## Each step of the written proof

"Proved" means the named Lean theorems establish the step as written (in the library's notation).
"Replaced" means Lean proves an alternative statement that plays the same role in the proof, and
the row describes what Lean proves. The first column names each step briefly. Its full statement, with
all conditions, is in [the written proof](sources/proof.md).

### Preliminaries

| Step | Status | Lean |
|---|---|---|
| (0.1) Direction, uniqueness, orthogonal equivariance and invariance under positive scaling for nonzero `G` and finite `p > 1` | proved | `sdir_spec`, `frob_le_dnorm_and`, `eq_sdir` (`Duality.lean`), `steepest_direction_unique` (`SpeedLimit.lean`), and `sdir_conj` (`OrbitPair.lean`). Positive rescaling preserves maximizers; `dirL_smul` (`Smooth.lean`) and `sdir_scaled` (`TrapOde.lean`) record the layerwise and scaled-tuple forms. |
| (0.2) `dF/dt = ∑_l N(G_l) ≥ 0` a.e. along early-flow solutions | proved | `GFlow.ae_hasDerivAt_pot`, `GFlow.mono_pot` (`Energy.lean`, `Certificate.lean`), applied at `c = 0` where `pot M 0 W = frob M (net W)` |
| Schatten Hölder product inequality `‖W_L ... W_1‖_{p/L} ≤ ∏_l ‖W_l‖_p` | proved | `horn` (`Horn.lean`), `schatten_net_le` (`Products.lean`) |
| Loss derivative, existence, non-uniqueness, and early flow as small-start limit | proved | `hasDerivAt_loss`, `gflow_zero`, `exists_second_solution` (`Flows.lean`), `exists_flows`, `rescaled_flow_limit` (`SpeedLimit.lean`), exported as `loss_derivative`, `solutions_exist`, `solutions_not_unique`, `early_flow_is_limit` (`Main.lean`) |

### Section 1

| Step | Status | Lean |
|---|---|---|
| (1.1) Monotonicity of `F(W(t)/(1+t))` and Lemma 1.1 (if `c > 0`, every limit point satisfies `Z_l = J(G_l(Z))` and `N(G_l(Z)) = F(Z) = c`) | replaced | `GFlow.align_le`, `GFlow.exists_align_limit`, `GFlow.direction_limit`, `GFlow.approaches`, `early_alignment_monotone` (`EarlyMonotone.lean`): once `frob M (net (W t₁)) > 0`, `align p M (W t)` is nondecreasing with a limit `c > 0`, and `scaled W t = t⁻¹ • W t` approaches `levelSet p M c = {Z ∈ criticalSet p M : align p M Z = c}` |
| Lemma 1.2, structure and rank consequences | replaced | `critical_diag` (`CriticalSet.lean`) gives the normalized frame, `level_form` (`LevelRepel.lean`) identifies the selected singular values with distinct indices, and `net_diag` (`Frames.lean`) gives the product. These identities imply the rank consequences. `level_cases` (`Escape.lean`) gives the rank-one product for `p < L` with `c ≥ s₁` or `p = L` with `c = s₁` simple. |

### Section 2

| Step | Status | Lean |
|---|---|---|
| Positive measure of `{Wbar : UnitStart p Wbar ∧ ⟨M, P(Wbar)⟩ > s_1}` (and nonempty open subset) for `p > L`, `s_1 ≥ s_2 > 0` | proved | `positive_starts` (`Escape.lean`) |
| For `p > L` and `s_1 ≥ s_2 > 0`, limit of `P(W(t))/t^L` for every early-flow solution from `{Wbar : UnitStart p Wbar ∧ ⟨M, P(Wbar)⟩ > s_1}` and rank 2 of the limit | proved | `level_net_two`, `rank_rankTwoLimit`, `rank_two_limit` (`Escape.lean`), `rank_two_escape` (`Main.lean`) |
| Corollary (sharp threshold) | proved | `sharp_threshold` (`Main.lean`) |

### Section 3

| Step | Status | Lean |
|---|---|---|
| Projection `W → W'` to `h_0 = h_L = 2`, `M = diag(s_1, s_2)`, and (3.1) | replaced | Omitted; all subsequent theorems (`regular_ae`, `level_null`, `second_level_null`, `rank_one_escape`, `rank_one_escape_equal`) are proved directly for arbitrary `h_0, h_L` with `Uᵀ U = 1`, `Vᵀ V = 1` (which imply `2 ≤ h_0, h_L` by `pair_widths` in `Escape.lean`) |

### Section 4

| Step | Status | Lean |
|---|---|---|
| §4.1 Regularity of `J` and the early velocity | replaced | `exists_strict_smap` (`SpectralDeriv.lean`) uses odd-polynomial approximation for `f` vanishing at zero with a derivative continuous on `[0, ∞)`. For finite `p > 1`, `strict_dirL` (`DirDeriv.lean`) gives a strict derivative at nonvanishing gradients if `p ≤ 2` or if every layer gradient there has the same rank `r` bounding its rank at all weights. Uniqueness uses `sdir_sens` (`Sensitivity.lean`) and, for `p ≤ 2`, `sdir_shallow` (`Regular.lean`). |
| §4.2 Lemma 4.1 (non-compression `|φ_T(A)| ≥ |A|` for compact `A ⊂ U_T` and pullback bound `|{x ∈ U_T : φ_T(x) ∈ Q}| ≤ |Q|` for closed `Q`) | replaced | `sweep_limit`, `pullback_null` (`GoodSolution.lean`) and `pullback_measure_le` (`TrapVolume.lean`): using measure-preserving coordinate-sweep approximations (`Sweep.lean`) instead of smooth mollifications of `J`, for any measurable set `A` the set of starts having a unique early-flow solution landing in `A` at time `t` has measure at most `volume A` |
| §4.2 Proposition 4.2 (a.e. uniqueness and nonvanishing gradients in the situations (S1) and (S2) of that section) | replaced | For `L ≥ 2` and finite `p > 1`, `regular_ae` (`Regular.lean`) assumes all widths `≥ rank M ≥ 2`; for `1 < p ≤ 2`, `regular_ae_shallow` assumes `rank M ≥ 2` and all widths `≥ 2`. Almost every start then has uniqueness on `[0, ∞)` and nonvanishing gradients throughout (via integrability of inverse powers of entry-affine minors in `AffineIntegrable.lean` and `Minor.lean`). `early_unique_ae` (`UniqueAE.lean`) treats uniqueness under the first width bound (for `L ≥ 1`), and `good_nonvanishing` constructs solutions avoiding zero gradients on each prescribed natural time interval `[0, N]` under the auxiliary entry-affine function hypotheses. |
| §4.2 Lemma 4.3 (for a regular start, `F(W(t)) > 0` for large `t`) | replaced | `early_alignment_positive` (`AlignmentPositive.lean`), using `double_zero` and `EarlyNegative.lean` / `GradientIneq.lean` instead of the Łojasiewicz gradient inequality: for `L ≥ 2`, `1 < p < ∞`, nonzero `M`, and all widths `≥ rank M`, almost every start has `frob M (net (W t)) > 0` for large `t` along every early-flow solution |

### Section 5

| Step | Status | Lean |
|---|---|---|
| Equivariance under `H` and Lemma 5.1 (for `c > 0` and `p < L`, the critical tuples (1.2) with this `c` form finitely many orbits) | replaced | `exists_orbit`, `dirL_act`, `eigen_act` (`OrbitPair.lean`) prove `H`-equivariance (for finite `p > 1`) and transitivity on singular frames with the same ordered nonzero singular data at positive depth `L > 0`. `levels_finite` (`EarlyAE.lean`) proves finiteness of the set of attainable levels `c > 0` for `L > 0` and `1 < p ≤ L`, which is what Sections 6 and 8 need |
| Lemma 5.2 (if `V` is `C¹` near a critical orbit and `DV` has an eigenvalue with real part `> 1` there, the regular starts whose solution approaches this orbit form a null set) | replaced | Using `no_trapped_pair` (`Repel.lean`) and `exists_repelling` (`RepelForm.lean`), `level_null` (`LevelRepel.lean`) proves that for `L ≥ 2`, `1 < p < L`, `c < sval M 0`, and `RankCond`, there is `e > 0` making every `shadow p M c e n` null for `n ≥ 1`. `RankCond` requires `p ≤ 2` or a common rank `r ≥ 2` attained by all level gradients and bounding their respective ranks globally. Combined with a.e. uniqueness, `ae_not_level` (`Shadow.lean`) excludes approach of `W(t)/t` to `levelSet p M c` from almost every start. |
| Lemma 5.3 part 1 (eigenvalue `Λ = (L - 1)/(p - 1) > 1` when `r ≥ 2`, `p < L` and `V` is `C¹` near the tuple) | proved | `eigen_multi` (`EigenMulti.lean`), applied in `level_direction` (`LevelRepel.lean`) |
| Lemma 5.3 part 2 (eigenvalue `s_1 / t_1 > 1` when `r = 1`, `1 < p ≤ 2`, `p < L`, `t_1 < s_1` and `V` is `C¹` near the tuple) | proved | `eigen_single` (`EigenSingle.lean`), applied in `level_direction` (`LevelRepel.lean`) |

### Section 6

| Step | Status | Lean |
|---|---|---|
| Theorem 4 (`1 < p ≤ 2`, `p < L`, arbitrary nonzero `M`, including simple `s_1`) | proved | `approaches_top`, `topProducts_simple` (`EarlyAE.lean`) and `rank_one_escape_any_rank` (`Main.lean`); the case `svdK M = 1` is handled directly via `early_alignment_positive` and `approaches_top` since no level `c < sval M 0` is nonempty |
| Lemma 6.1 (rank-two critical points in Theorem 1 for `p < L` are approached from a null set) | proved | `level_null` (`LevelRepel.lean`) applied to levels `c < sval M 0` with `r = 2` inside `rank_one_escape` and `rank_one_escape_equal` (`Main.lean`) |

### Section 7

Here `1 < p ≤ L` and `s_1 > s_2 > 0`. The estimates of Lemmas 7.2 to 7.4 and Proposition 7.5 are for
large `t` and solutions from the compact set `B` of the written proof, where `W(t)/t` approaches the
critical tuples of level `s_2` uniformly.

| Step | Status | Lean |
|---|---|---|
| Proposition 7.1 (regular starts with `c = s_2` form a null set for `1 < p ≤ L`, `s_1 > s_2 > 0`) | proved | `second_level_null` (`TrapVolume.lean`) |
| §7.1 Coordinates and Lemma 7.2 (`O(e θ)` singular-vector approximation) | replaced | `TrapStatic.lean` and `TrapAngles.lean` define propagated unit vectors `uh v₂ Z j t`, `bh u₂ Z j t`, angle measure `ang u₁ u₂ v₁ v₂ Z t`, and use the residual `resid` defined in `Perturb.lean`; `resid_bo`, `sdir_uh`, `sdir_bh`, `sdir_outer` (`TrapAngles.lean`) replace Lemma 7.2 |
| §7.2 Lemma 7.3 (angle equations (7.2) and `a_l, E_l` bounds (7.3)) | replaced | `uh_deriv`, `bh_deriv`, `dev_deriv` (`TrapOde.lean`) and `dsize_deriv` (`TrapSize.lean`) establish the corresponding derivative estimates for `uh`, `bh`, `dev u₂ v₂ W l`, and `dsize u₂ v₂ W` |
| §7.2 Lemma 7.4 (`θ ≤ C t^{-2 + 2η}` for `η ∈ (0, 1/4)`) | replaced | `ang_decay` (`TrapOde.lean`): for every `η > 0`, `ang u₁ u₂ v₁ v₂ (scaled W) =O[atTop] fun t => t ^ (-2 + η)` |
| §7.3 (7.5) and Proposition 7.5 for `p < L` (`|E_l|, |a_l - t| ≤ C`) | replaced | `top2_lay`, `ratio_le_size` (`TrapSize.lean`) prove `ratio ≤ C (dsize / t)^{L - 1}`; `dsize_shallow` (`TrapSize.lean`) proves `dsize u₂ v₂ W =O[atTop] fun t => t ^ η` for every `η > 0` (weaker than `O(1)`, sufficient for the volume bound in `TrapVolume.lean`) |
| §7.3 Proposition 7.5 for `p = L` (`S, κ, k`, (7.6)–(7.9), and `|E_l|, |a_l - t| ≤ C`) | replaced | `TrapDet.lean` and `TrapCrit.lean` define `e2 M P = (⟨M, P⟩^2 - ⟨M P^T M, P⟩)/2` and `kfun M W t = e2 M (net (scaled W t)) / ⟨M, net (scaled W t)⟩`. `layer_formula`, `corner_small`, `hasDerivAt_kfun`, `layer_corner_bound`, `layer_kfun_lower`, `sum_ratio_lower`, and `kfun_ode` establish `t k' ≥ -L k + L(1 + c₀)|k| + R - C t^{-7L/4}` (using `|β| = O(ang)`, giving `t^{-7L/4}` in place of `θ^{2L}`); with `R = η₀ s₂ ∑_l ratio_l^q ≥ 0` and `k → 0`, `scalar_kfun_decay` proves `|k(t)| = O(t^{-7L/4})` and `∫_t^{2t} (R u / u) du = O(t^{-7L/4})` whenever `R` is continuous on `[t, 2t]`; `rpow_inv_le_young`, `exists_dyadic`, and `dsize_critical` deduce `dsize u₂ v₂ W =O[atTop] One` |
| §7.4 Volume count and Egorov reduction | replaced | `TrapVolume.lean` (`exists_sphere_net`, `exists_orth_col`, `exists_orth_pair`, `volume_preimage_act`, `volume_box`, `volume_trapSet_tendsto_zero`, `second_level_null`): restricts to the full-measure set of `Regular` starts and covers the exceptional starts there by a countable union of `Bad C N` (natural `C ≥ 1`, `N`), requiring `Y(t) ∈ trapSet` for all `t ≥ N` with the same `C` for both bounds; covers the hidden spheres by a `δ`-net (`δ = t^{-2 + 2η}`), encloses each slice in a rotated anisotropic coordinate box with `2 N_h + 2` small directions of width `O(t δ)` and remaining directions of width `O(t^η)`, shows `volume (trapSet ...) → 0` for the fixed dimension-dependent `η`, and concludes measure zero via `pullback_measure_le` |

### Section 8

| Step | Status | Lean |
|---|---|---|
| Theorem 1(a) (`1 < p ≤ L`, `s_1 > s_2 > 0`) | proved | `rank_one_escape` (`Main.lean`) |
| Theorem 1(b) (`1 < p < L`, `s_1 = s_2 > 0`) | proved | `rank_one_escape_equal` (`Main.lean`) |

### Section 9

Here `1 < p ≤ L` and `s_1 > s_2 > 0`, and the start is one for which Theorem 1(a) holds.

| Step | Status | Lean |
|---|---|---|
| Norm bound `‖P‖_F ≤ ‖P‖_1 ≤ ‖P‖_{p/L} ≤ T^L` | proved | `schatten_le_schatten_of_le` (`FullFlow.lean`), `schatten_net_le` (`Products.lean`), inside `full_flow_monotone` and `small_start_tracks_top` (`FullFlow.lean`) |
| Early phase compactness and limit `Y` | proved | `rescaled_flow_limit` (`SpeedLimit.lean`), inside `small_start_tracks_top` (`FullFlow.lean`) |
| (9.1)–(9.2) Monotonicity of `f T^{-L} + T^L / 2` and lower bound | proved | `full_flow_monotone` (`FullFlow.lean`) proves the monotonicity (9.1); `small_start_tracks_top` combines it with `hpot_x0` to obtain `hge`, the lower bound (9.2) |
| (9.3) and algebraic bound on `‖Q - u_1 v_1^T‖_F^2` | proved | `halign` inside `small_start_tracks_top` derives (9.3); `full_flow_algebra` assumes it and uses `abs_frob_pair_le_schatten_one` to bound `‖Q - u_1 v_1^T‖_F^2` (`FullFlow.lean`) |
| Theorem 3 (uniform tracking on `[0, (s_1 - s_2)^{1/L}]` and singular values of `s_2 U V^T`) | proved | `net_lip_on_ball`, `small_start_tracks_top`, `sval_residual_end` (`FullFlow.lean`), `small_starts_learn_top` (`Main.lean`) |

### Section 10

The numerical checks in reported external computations (not included in this standalone package) are illustrations and are not claims to be formalized.
