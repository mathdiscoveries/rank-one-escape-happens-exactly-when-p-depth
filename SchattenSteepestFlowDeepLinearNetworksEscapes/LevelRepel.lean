/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import SchattenSteepestFlowDeepLinearNetworksEscapes.RepelForm
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Shadow
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Young
public import SchattenSteepestFlowDeepLinearNetworksEscapes.EigenMulti
public import SchattenSteepestFlowDeepLinearNetworksEscapes.EigenSingle
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Minor

/-!
# Critical weights below the top are repelling

For `L ≥ 2`, `1 < p < L` and a level `c` below the largest singular value of `M`: the critical weights with
alignment `c` satisfy the hypotheses of the general repelling theorem, provided that `p ≤ 2` or that all
gradients there have the largest possible rank, which is at least two. The parts are Lemmas 5.1 and 5.3 of the
written proof and a uniform lower bound from the strong form of Hölder's inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem exists_lower {k : ℕ} {f : Fin k → ℝ} (hf : ∀ i, 0 < f i) : ∃ m > (0 : ℝ), ∀ i, m ≤ f i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- The two one-sided losses in Hölder's inequality, added. -/
theorem pair_lower {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {G G' : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) (hG' : G' ≠ 0) {κ m₀ : ℝ}
    (hκ0 : 0 < κ) (hm : 0 < m₀) (hκ : ∀ t ∈ Icc m₀ 1, κ ≤ ((p : ℝ) - 1) * t ^ ((p : ℝ) - 2)) (h1 : ∀ i, m₀ ≤ dirS p G i)
    (h2 : ∀ i, m₀ ≤ dirS p G' i) :
    dnorm p G * (cYoung p κ * nF (sdir p G' - sdir p G) ^ 2) ≤ frob (G' - G) (sdir p G' - sdir p G) := by
  have h3 := holder_strong hp hG hG' hκ0 hm hκ h1 h2
  rw [nF_sub_comm] at h3
  have h4 := frob_le_dnorm (coe_gt hp) G' (sdir_spec (coe_gt hp) G).1
  rw [frob_sub_right, frob_sub_left, frob_sub_left, (sdir_spec (coe_gt hp) G').2, (sdir_spec (coe_gt hp) G).2]
  linarith

theorem lowS_le {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hr : svdK G ≤ r) (i : Fin (svdK G)) : lowS p G r ≤ dirS p G i := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h1 : sval G (r - 1) ≤ sval G i := sval_antitone G (by omega)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sval_nonneg _ _) h1 ?_) (inv_nonneg.2 (Real.rpow_nonneg (dnorm_nonneg _ _) _))
  exact (one_div_pos.2 (by linarith)).le

theorem continuousAt_lowS {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {y : Layers h} {l : Fin L}
    (hG : grad M y l ≠ 0) : ContinuousAt (fun W : Layers h => lowS p (grad M W l) r) y := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have he : 0 ≤ 1 / ((p : ℝ) - 1) := (one_div_pos.2 (by linarith)).le
  have h1 : ContinuousAt (fun W : Layers h => dnorm p (grad M W l)) y := (continuous_dnorm_grad (coe_gt hp) M l).continuousAt
  have h2 : ContinuousAt (fun W : Layers h => sval (grad M W l) (r - 1)) y :=
    ((continuous_sval (r - 1)).comp (continuous_grad_right M l)).continuousAt
  have h3 := dnorm_pos (coe_gt hp) hG
  exact ((h1.rpow_const (Or.inl h3.ne')).inv₀ (Real.rpow_pos_of_pos h3 _).ne').mul (h2.rpow_const (Or.inr he))

/-- At critical weights of level `c` all dual norms are `c`. -/
theorem level_dnorm (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {y : Layers h}
    (hy : y ∈ levelSet p M c) (l : Fin L) : dnorm p (grad M y l) = c := by
  have h1 : lay y l = sdir p (grad M y l) := (dirL_critical hp hy.1 l).2.symm
  rw [← (sdir_spec (coe_gt hp) (grad M y l)).2, ← h1, frob_grad_lay, ← criticalSet_align hL (coe_gt hp) hy.1, hy.2]

theorem level_pos (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {y : Layers h}
    (hy : y ∈ levelSet p M c) : 0 < c := by
  rw [← level_dnorm hL hp hy ⟨0, hL⟩]
  exact dnorm_pos (coe_gt hp) (dirL_critical hp hy.1 _).1

theorem ipL_layers (X Y : Layers h) : ipL h X Y = ∑ l, frob (lay X l) (lay Y l) := ipL_apply X Y

/-- The hypothesis on the ranks under which the velocity is differentiable and the lower bound holds. -/
def RankCond (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (r : ℕ) : Prop :=
  p ≤ 2 ∨ 2 ≤ r ∧ ∀ y ∈ levelSet p M c, ∀ l, svdK (grad M y l) = r ∧ ∀ W : Layers h, svdK (grad M W l) ≤ r

theorem level_coercive (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    (hr : RankCond (h := h) p M c r) (hc : 0 < c) :
    ∃ c' > (0 : ℝ), ∀ y ∈ levelSet p M c, ∀ᶠ W in 𝓝 y, c' * ipL h (dirL p M W - dirL p M y) (dirL p M W - dirL p M y) ≤
      ipL h (gradL M W - gradL M y) (dirL p M W - dirL p M y) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  -- it suffices to treat the layers one by one
  have key : ∀ κ : ℝ, 0 < κ → (∀ y ∈ levelSet (h := h) p M c, ∀ᶠ W in 𝓝 y, ∀ l, ∃ m₀ > (0 : ℝ),
      (∀ t ∈ Icc m₀ 1, κ ≤ ((p : ℝ) - 1) * t ^ ((p : ℝ) - 2)) ∧ (∀ i, m₀ ≤ dirS p (grad M y l) i) ∧ ∀ i, m₀ ≤ dirS p (grad M W l) i) →
      ∃ c' > (0 : ℝ), ∀ y ∈ levelSet p M c, ∀ᶠ W in 𝓝 y, c' * ipL h (dirL p M W - dirL p M y) (dirL p M W - dirL p M y) ≤
        ipL h (gradL M W - gradL M y) (dirL p M W - dirL p M y) := by
    intro κ hκ H
    refine ⟨c * cYoung p κ, mul_pos hc (cYoung_pos hp' hκ), fun y hy => ?_⟩
    have hG : ∀ l, grad M y l ≠ 0 := fun l => (dirL_critical hp hy.1 l).1
    filter_upwards [H y hy, eventually_grad_ne hG] with W hW hGW
    rw [ipL_self, ipL_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    obtain ⟨m₀, hm₀, a1, a2, a3⟩ := hW l
    have h1 := pair_lower hp (hG l) (hGW l) hκ hm₀ a1 a2 a3
    rw [level_dnorm hL hp hy] at h1
    calc _ = c * (cYoung p κ * nF (lay (dirL p M W - dirL p M y) l) ^ 2) := by ring
      _ ≤ _ := h1
  by_cases hp2 : p ≤ 2
  · refine key ((p : ℝ) - 1) hp1 fun y hy => ?_
    have hG : ∀ l, grad M y l ≠ 0 := fun l => (dirL_critical hp hy.1 l).1
    filter_upwards [eventually_grad_ne hG] with W hGW l
    obtain ⟨m₁, hm₁, b1⟩ := exists_lower fun i => dirS_pos hp (hG l) i
    obtain ⟨m₂, hm₂, b2⟩ := exists_lower fun i => dirS_pos hp (hGW l) i
    have hp2' : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
    refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun t ht => ?_, fun i => (min_le_left _ _).trans (b1 i), fun i => (min_le_right _ _).trans (b2 i)⟩
    have ht0 : 0 < t := (lt_min hm₁ hm₂).trans_le ht.1
    exact le_mul_of_one_le_right hp1.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 (by linarith))
  · obtain ⟨hr2, hrk⟩ := hr.resolve_left hp2
    have hp2' : (2 : ℝ) < p := by exact_mod_cast not_le.1 hp2
    -- a uniform lower bound on the compact level
    obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ y ∈ levelSet (h := h) p M c, ∀ l, m ≤ lowS p (grad M y l) r := by
      have h1 : ∀ l : Fin L, ∃ m > (0 : ℝ), ∀ y ∈ levelSet (h := h) p M c, m ≤ lowS p (grad M y l) r := fun l => by
        rcases (levelSet (h := h) p M c).eq_empty_or_nonempty with h0 | h0
        · exact ⟨1, one_pos, fun y hy => by rw [h0] at hy; exact absurd hy (notMem_empty _)⟩
        · obtain ⟨y₀, hy₀, h2⟩ := (isCompact_levelSet (h := h) hL hp M c).exists_isMinOn h0 (f := fun W => lowS p (grad M W l) r)
            fun y hy => (continuousAt_lowS hp (dirL_critical hp hy.1 l).1).continuousWithinAt
          refine ⟨_, ?_, fun y hy => h2 hy⟩
          have h3 := dnorm_pos (coe_gt hp) (dirL_critical hp hy₀.1 l).1
          refine mul_pos (inv_pos.2 (Real.rpow_pos_of_pos h3 _)) (Real.rpow_pos_of_pos (svdK_pos _ ?_) _)
          rw [(hrk y₀ hy₀ l).1]; omega
      choose f hf hf' using h1
      obtain ⟨m, hm, h2⟩ := exists_lower hf
      exact ⟨m, hm, fun y hy l => (h2 l).trans (hf' l y hy)⟩
    refine key (((p : ℝ) - 1) * (m / 2) ^ ((p : ℝ) - 2)) (by positivity) fun y hy => ?_
    have hG : ∀ l, grad M y l ≠ 0 := fun l => (dirL_critical hp hy.1 l).1
    have hev : ∀ᶠ W : Layers h in 𝓝 y, ∀ l, m / 2 < lowS p (grad M W l) r := eventually_all.2 fun l =>
      (continuousAt_lowS hp (hG l)).eventually (lt_mem_nhds (by linarith [hmin y hy l]))
    filter_upwards [hev] with W hW l
    refine ⟨m / 2, by positivity, fun t ht => ?_, fun i => ?_, fun i => ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht.1 (by linarith)) hp1.le
    · exact (by linarith [hmin y hy l] : m / 2 ≤ lowS p (grad M y l) r).trans (lowS_le hp (hrk y hy l).1.le i)
    · exact (hW l).le.trans (lowS_le hp ((hrk y hy l).2 W) i)

/-- The form of critical weights at a level, for `p < L`. The numbers `d i` are singular values of `M`. -/
theorem level_form (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {y : Layers h}
    (hy : y ∈ levelSet p M c) : ∃ (k : ℕ) (σ : Fin k → ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (e : Fin k ↪ Fin (svdK M)),
      0 < k ∧ (∀ i, 0 < σ i) ∧ ∑ i, σ i ^ (p : ℝ) = 1 ∧ y = diagLayers Q (fun _ => σ) ∧
      IsSingularFrame M (fun i => c * σ i ^ ((p : ℝ) - L)) Q ∧ ∀ i, sval M (e i) = c * σ i ^ ((p : ℝ) - L) := by
  obtain ⟨k, σ, Q, hk, hσ, hs, hyQ, hQ⟩ := critical_diag hL hp hy.1
  rw [← criticalSet_align hL (coe_gt hp) hy.1, hy.2] at hQ
  have hc := level_pos hL hp hy
  obtain ⟨e, he⟩ := frame_index (isCompactSVD_svd M) (fun i => mul_pos hc (Real.rpow_pos_of_pos (hσ i) _)) hQ
  exact ⟨k, σ, Q, e, hk, hσ, hs, hyQ, hQ, he⟩

theorem sigma_of_value {p : ℝ≥0} (hpL : p < L) {c : ℝ} (hc : 0 < c) {x d : ℝ} (hx : 0 < x) (hd : d = c * x ^ ((p : ℝ) - L)) :
    x = (d / c) ^ (1 / ((p : ℝ) - L)) := by
  have hpL' : (p : ℝ) - L ≠ 0 := by
    have : (p : ℝ) < L := by exact_mod_cast hpL
    linarith
  rw [hd, mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hpL', Real.rpow_one]

/-- **Finitely many eigenvalues.** They depend only on the orbit, and there are finitely many orbits. -/
theorem level_eigen_finite (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {T : Layers h → Layers h →L[ℝ] Layers h} (hT : ∀ y ∈ levelSet p M c, HasFDerivAt (fun W => dirL p M W) (T y) y) :
    {μ : ℝ | ∃ y ∈ levelSet p M c, ∃ a : Layers h, a ≠ 0 ∧ T y a = μ • a}.Finite := by
  -- the weights with given singular values
  set P : (k : Fin (svdK M + 1)) → (Fin k → Fin (svdK M)) → Set (Layers h) := fun k e =>
    {y | y ∈ levelSet p M c ∧ ∃ (σ : Fin k → ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ), (∀ i, 0 < σ i) ∧
      y = diagLayers Q (fun _ => σ) ∧ IsSingularFrame M (fun i => c * σ i ^ ((p : ℝ) - L)) Q ∧ ∀ i, sval M (e i) = c * σ i ^ ((p : ℝ) - L)} with hP
  have hsub : {μ : ℝ | ∃ y ∈ levelSet p M c, ∃ a : Layers h, a ≠ 0 ∧ T y a = μ • a} ⊆
      ⋃ k, ⋃ e, {μ : ℝ | ∃ y ∈ P k e, ∃ a : Layers h, a ≠ 0 ∧ T y a = μ • a} := by
    rintro μ ⟨y, hy, a, ha⟩
    obtain ⟨k, σ, Q, e, -, hσ, -, hyQ, hQ, he⟩ := level_form hL hp hy
    have hk : k < svdK M + 1 := by
      have := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin] at this; omega
    exact mem_iUnion₂.2 ⟨⟨k, hk⟩, e, y, ⟨hy, σ, Q, hσ, hyQ, hQ, he⟩, a, ha⟩
  refine (finite_iUnion fun k => finite_iUnion fun e => ?_).subset hsub
  rcases (P k e).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀, σ₀, Q₀, hσ₀, hyQ₀, hQ₀, he₀⟩
  · simp [h0]
  have hc := level_pos hL hp hy₀
  have hfin : {μ : ℝ | Module.End.HasEigenvalue (T y₀ : Layers h →ₗ[ℝ] Layers h) μ}.Finite :=
    Module.End.finite_hasEigenvalue (T y₀ : Layers h →ₗ[ℝ] Layers h)
  refine hfin.subset ?_
  rintro μ ⟨y, ⟨hy, σ, Q, hσ, hyQ, hQ, he⟩, a, ha0, ha⟩
  have hσe : σ = σ₀ := funext fun i => by
    rw [sigma_of_value hpL hc (hσ i) rfl, sigma_of_value hpL hc (hσ₀ i) rfl, ← he i, ← he₀ i]
  subst hσe
  obtain ⟨g, hg, hgQ, hgM⟩ := exists_orbit hL (fun i => (mul_pos hc (Real.rpow_pos_of_pos (hσ i) _)).ne') hQ₀ hQ
  have hyg : y = act g y₀ := by rw [hyQ, hyQ₀, act_diagLayers hgQ]
  have h1 := hT y hy
  have h2 := hT y₀ hy₀
  have h3 : HasFDerivAt (fun W => dirL p M W) (T y) (act g y₀) := by rw [← hyg]; exact h1
  obtain ⟨b, hb0, hb⟩ := eigen_act hp hg hgM h2 h3 ha ha0
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := b) ⟨Module.End.mem_eigenspace_iff.2 hb, hb0⟩

/-- **Lemma 5.3 at every point of a level**, with uniform constants. -/
theorem level_direction (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    (hc : 0 < c) (hcs : c < sval M 0) (hr : RankCond (h := h) p M c r)
    {T : Layers h → Layers h →L[ℝ] Layers h} (hT : ∀ y ∈ levelSet p M c, HasFDerivAt (fun W => dirL p M W) (T y) y) :
    ∃ μ' > (1 : ℝ), ∃ β > (0 : ℝ), ∀ y ∈ levelSet p M c, ∃ (X : Layers h) (l : ℝ), X ≠ 0 ∧ μ' ≤ l ∧ T y X = l • X ∧
      β * ipL h X X ≤ ipL h (hessL M y X) X := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpL' : (p : ℝ) < L := by exact_mod_cast hpL
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hs := hc.trans hcs
  have hx0 : 0 < c / sval M 0 := by positivity
  set m : ℝ := (c / sval M 0) ^ (1 / ((L : ℝ) - p)) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hx0 _
  have hΛ : 1 < ((L : ℝ) - 1) / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  refine ⟨min (((L : ℝ) - 1) / (p - 1)) (sval M 0 / c), lt_min hΛ (by rwa [lt_div_iff₀ hc, one_mul]),
    min (((L : ℝ) - 1) * c * m ^ (p : ℝ)) (sval M 0), lt_min (by positivity) hs, fun y hy => ?_⟩
  obtain ⟨k, σ, Q, e, hk, hσ, hsum, hyQ, hQ, he⟩ := level_form (by omega) hp hy
  by_cases hk2 : 2 ≤ k
  · have hσ1 : ∀ i, σ i ≤ 1 := fun i => by
      have h1 : σ i ^ (p : ℝ) ≤ 1 := by
        rw [← hsum]; exact Finset.single_le_sum (f := fun i => σ i ^ (p : ℝ)) (fun i _ => Real.rpow_nonneg (hσ i).le _) (Finset.mem_univ i)
      by_contra h2
      exact absurd h1 (not_le.2 (Real.one_lt_rpow (not_le.1 h2) (by linarith)))
    have hσm : ∀ i, m ≤ σ i := fun i => by
      have h1 : c * σ i ^ ((p : ℝ) - L) ≤ sval M 0 := by rw [← he i]; exact sval_antitone M (Nat.zero_le _)
      have h2 : c / sval M 0 ≤ σ i ^ ((L : ℝ) - p) := by
        have h3 : σ i ^ ((p : ℝ) - L) = (σ i ^ ((L : ℝ) - p))⁻¹ := by rw [← Real.rpow_neg (hσ i).le]; congr 1; ring
        have h4 : 0 < σ i ^ ((L : ℝ) - p) := Real.rpow_pos_of_pos (hσ i) _
        rw [h3, ← div_eq_mul_inv, div_le_iff₀ h4] at h1
        rw [div_le_iff₀ hs]; linarith
      have h5 := Real.rpow_le_rpow hx0.le h2 (show 0 ≤ 1 / ((L : ℝ) - p) from (one_div_pos.2 (by linarith)).le)
      rwa [← Real.rpow_mul (hσ i).le, mul_one_div_cancel (by linarith : (L : ℝ) - p ≠ 0), Real.rpow_one] at h5
    have hT' := hT y hy
    rw [hyQ] at hT' ⊢
    obtain ⟨X, hX0, hX1, hX2⟩ := eigen_multi hL hp hc hσ hsum hk2 hQ hT' (β := min (((L : ℝ) - 1) * c * m ^ (p : ℝ)) (sval M 0)) fun i => by
      have h1 : m ^ (p : ℝ) ≤ σ i ^ (p : ℝ) := Real.rpow_le_rpow hm0.le (hσm i) (by linarith)
      have h2 : σ i ^ 2 ≤ 1 := pow_le_one₀ (hσ i).le (hσ1 i)
      have h3 : 0 < ((L : ℝ) - 1) * c * m ^ (p : ℝ) := by positivity
      calc _ ≤ ((L : ℝ) - 1) * c * m ^ (p : ℝ) * 1 := mul_le_mul (min_le_left _ _) h2 (sq_nonneg _) h3.le
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact ⟨X, _, hX0, min_le_left _ _, hX1, hX2⟩
  · obtain rfl : k = 1 := by omega
    have hσ1 : σ 0 = 1 := by
      have h1 : σ 0 ^ (p : ℝ) = 1 := by simpa using hsum
      have h2 := congrArg (fun x : ℝ => x ^ (1 / (p : ℝ))) h1
      rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel (by linarith : (p : ℝ) ≠ 0), Real.rpow_one, Real.one_rpow] at h2
    set w : (j : Fin (L + 1)) → Fin (h j) → ℝ := fun j i => Q j i 0 with hw
    have hy1 : y = chainW w w := by
      rw [hyQ]
      have h1 : ∀ l, lay (diagLayers Q fun _ => σ) l = lay (chainW w w) l := fun l => by
        rw [lay_diagLayers]
        ext i j
        simp only [dec, Matrix.mul_apply, Matrix.diagonal_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.transpose_apply, Fin.default_eq_zero, hσ1, ite_true, mul_one]
        rfl
      exact funext h1
    have hw1 : ∀ j, w j ⬝ᵥ w j = 1 := fun j => by
      have h1 := congrFun (congrFun (hQ.1 j) 0) 0
      rw [Matrix.one_apply_eq] at h1; rw [← h1]; rfl
    have hd : c * σ 0 ^ ((p : ℝ) - L) = c := by rw [hσ1, Real.one_rpow, mul_one]
    have hM1 : M *ᵥ w 0 = c • w (Fin.last L) := funext fun i => by
      have h1 := congrFun (congrFun hQ.2.1 i) 0
      rw [Matrix.mul_diagonal, hd] at h1
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← h1]; rfl
    have hM2 : Mᵀ *ᵥ w (Fin.last L) = c • w 0 := funext fun i => by
      have h1 := congrFun (congrFun hQ.2.2 i) 0
      rw [Matrix.mul_diagonal, hd] at h1
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← h1]; rfl
    have hM0 : M ≠ 0 := fun h0 => by rw [h0, sval_zero_matrix] at hs; exact lt_irrefl _ hs
    obtain ⟨u, v, hu, hv, h3, h4⟩ := exists_top_pair hM0
    have hT' := hT y hy
    rw [hy1] at hT' ⊢
    obtain ⟨X, hX0, hX1, hX2⟩ := eigen_single hL hp hc hcs hw1 hM1 hM2 hu hv h3 h4 hT'
    refine ⟨X, _, hX0, min_le_right _ _, hX1, le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ?_) hX2⟩
    have := norm_sq_le_ipL X
    exact (by positivity : (0 : ℝ) ≤ 1 * ‖X‖ ^ 2).trans this

/-- **Levels below the top are repelling**, for `p < L`. -/
theorem level_null (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    (hcs : c < sval M 0) (hr : RankCond (h := h) p M c r) :
    ∃ e > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → volume (shadow (h := h) p M c e n) = 0 := by
  have hL0 : 0 < L := by omega
  refine shadow_null hL0 hp ?_
  rcases (levelSet (h := h) p M c).eq_empty_or_nonempty with h0 | ⟨y₁, hy₁⟩
  · exact ⟨1, one_pos, fun y hy => by rw [h0] at hy; exact absurd hy (notMem_empty _)⟩
  have hc := level_pos hL0 hp hy₁
  set T : Layers h → Layers h →L[ℝ] Layers h := fun y => fderiv ℝ (fun W => dirL p M W) y with hTdef
  have hT : ∀ y ∈ levelSet (h := h) p M c, HasStrictFDerivAt (fun W => dirL p M W) (T y) y := fun y hy => by
    obtain ⟨T', hT'⟩ := strict_dirL (r := r) hp M (fun l => (dirL_critical hp hy.1 l).1) (hr.imp id fun h1 => h1.2 y hy)
    rw [hTdef]; simp only; rw [hT'.hasFDerivAt.fderiv]; exact hT'
  have hT1 : ∀ y ∈ levelSet (h := h) p M c, HasFDerivAt (fun W => dirL p M W) (T y) y := fun y hy => (hT y hy).hasFDerivAt
  obtain ⟨c', hc', hco⟩ := level_coercive hL0 hp hr hc
  obtain ⟨μ', hμ', β, hβ, hX⟩ := level_direction hL hp hpL hc hcs hr hT1
  obtain ⟨μ, hμ, hμn⟩ := ((Ioo_infinite (show (1 : ℝ) < μ' from hμ')).sdiff (level_eigen_finite hL0 hp hpL hT1)).nonempty
  refine exists_repelling (isCompact_levelSet hL0 hp M c) hT (fun y hy => funext fun l => (dirL_critical hp hy.1 l).2)
    (S := hessL M) (contDiff_hessL M).continuous.continuousOn (I := ipL h) ipL_symm one_pos norm_sq_le_ipL
    (fun y _ a b => hessL_symm M y a b) (fun y hy a b => hess_dir_symm hp (fun l => (dirL_critical hp hy.1 l).1) (hT1 y hy) a b)
    hc' (fun y hy a => hess_dir_coercive (hT1 y hy) (hco y hy) a) hμ.1 hμ.2 hβ (fun y hy a ha => ?_) hX
  by_contra ha0
  exact hμn ⟨y, hy, a, ha0, ha⟩

end SchattenSteepestFlowDeepLinearNetworksEscapes
