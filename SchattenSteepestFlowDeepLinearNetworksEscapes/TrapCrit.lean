/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapDet

/-!
# The size of the remaining parts at the critical exponent `p = L`

For `p = L ≥ 2` and the stated rank-two SVD with `s₁ > s₂ > 0`, assume an early-flow solution with nonzero
gradients on `[0, ∞)` whose rescaled curve `W(t) / t` approaches the critical weights of the second singular
value `s₂`. The normalised second symmetric function `k(t) = e2 M (net (scaled W t)) / frob M (net (scaled W t))`
satisfies a version of the differential inequality (7.9) with error `-C t ^ (-7 L / 4)`. Dyadic estimates
then yield `|k(t)| = O(t ^ (-7 L / 4))` and boundedness of `dsize u₂ v₂ W`, replacing Proposition 7.5 for
`p = L`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ}
  {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)} {p : ℝ≥0} {W : ℝ → Layers h}

/-- The normalised second symmetric function `k(t)` of Section 7.3. -/
def kfun (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) (t : ℝ) : ℝ :=
  e2 M (net (scaled W t)) / frob M (net (scaled W t))

theorem svdK_grad_le_svdK (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Z : Layers h) (l : Fin L) :
    svdK (grad M Z l) ≤ svdK M := by
  rw [← svdK_eq_rank, ← svdK_eq_rank, grad]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem hasDerivAt_frob_net {W : ℝ → Layers h} {J : Layers h} {t : ℝ}
    (hW : ∀ l, MD (fun τ => lay (W τ) l) (lay J l) t) :
    HasDerivAt (fun τ => frob M (net (W τ))) (∑ l, frob (grad M (W t) l) (lay J l)) t := by
  have h1 : MD (fun τ => net (W τ)) (dpre (W t) J (Fin.last L)) t := hasDerivAt_pre (fun l i j => hW l i j) (Fin.last L)
  have h2 := (md_const M t).frob h1
  refine h2.congr_deriv ?_
  rw [frob_zero_left, zero_add, frob_dpre]

theorem kfun_eq {t : ℝ} (ht : 0 < t) :
    kfun M W t = t ^ (-((L : ℝ))) * (e2 M (net (W t)) / frob M (net (W t))) := by
  have hL : (t⁻¹) ^ L = (t ^ L)⁻¹ := inv_pow t L
  rw [kfun, scaled, net_smul, e2_smul, frob_smul_right, hL, ← Real.rpow_natCast t L, Real.rpow_neg ht.le]
  have h1 : (t ^ (L : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos ht _).ne'
  field_simp

/-- The derivative of `k(t)` along a solution of the early flow with nonzero gradients. -/
theorem hasDerivAt_kfun (hL : 0 < L) (hp : 1 < p) (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0)
    {t : ℝ} (ht : 0 < t) (hF : frob M (net (scaled W t)) ≠ 0) :
    HasDerivAt (kfun M W)
      (t⁻¹ * (-(L : ℝ) * kfun M W t +
        ∑ l, (e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l)) / frob M (net (scaled W t)) -
          kfun M W t * dnorm p (grad M (scaled W t) l) / frob M (net (scaled W t))))) t := by
  have hFt : frob M (net (W t)) ≠ 0 := by
    intro h0
    apply hF
    rw [scaled, net_smul, frob_smul_right, h0, mul_zero]
  set J : Layers h := fun l => sdir p (grad M (scaled W t) l) with hJ
  have hmd : ∀ l, MD (fun τ => lay (W τ) l) (lay J l) t := fun l => hW.md_lay hp hG ht l
  have hS := hasDerivAt_e2 (M := M) hmd
  have hF' := hasDerivAt_frob_net (M := M) hmd
  have hQ := hS.div hF' hFt
  have hpow : HasDerivAt (fun τ : ℝ => τ ^ (-((L : ℝ)))) (-(L : ℝ) * t ^ (-((L : ℝ)) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hprod := hpow.mul hQ
  have hcongr : ∀ᶠ τ in 𝓝 t, kfun M W τ = τ ^ (-((L : ℝ))) * (e2 M (net (W τ)) / frob M (net (W τ))) :=
    (lt_mem_nhds ht).mono fun τ hτ => kfun_eq hτ
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hpow1 : t ^ (-((L : ℝ)) - 1) = t⁻¹ * t ^ (-((L : ℝ))) := by
    rw [Real.rpow_sub_one ht.ne', div_eq_inv_mul]
  have hZ : W t = t • scaled W t := by
    funext l i j; simp [scaled, mul_inv_cancel_left₀ ht.ne']
  have hFn : frob M (net (W t)) = t ^ L * frob M (net (scaled W t)) := by
    conv_lhs => rw [hZ]
    rw [net_smul, frob_smul_right]
  have hSn : e2 M (net (W t)) = t ^ (2 * L) * e2 M (net (scaled W t)) := by
    conv_lhs => rw [hZ]
    rw [net_smul, e2_smul]; ring
  have hFd : ∑ l, frob (grad M (W t) l) (lay J l) = t ^ (L - 1) * ∑ l, dnorm p (grad M (scaled W t) l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hZ]
    rw [grad_smul, frob_smul_left]
    congr 1
    exact (sdir_spec (coe_gt hp) (grad M (scaled W t) l)).2
  have hSd : ∑ l, e2T (grad M (W t) l) (lay (W t) l) (lay J l) =
      t ^ (2 * L - 1) * ∑ l, e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hZ]
    have h1 : lay (t • scaled W t) l = t • lay (scaled W t) l := rfl
    rw [grad_smul, h1, e2T_smul]
    have h2 : (t ^ (L - 1)) ^ 2 * t = t ^ (2 * L - 1) := by
      rw [← pow_mul, ← pow_succ]; congr 1; omega
    rw [h2]; rfl
  have htL : t ^ (-((L : ℝ))) = (t ^ L)⁻¹ := by rw [← Real.rpow_natCast, Real.rpow_neg ht.le]
  have hsum : ∑ l, (e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l)) / frob M (net (scaled W t)) -
        kfun M W t * dnorm p (grad M (scaled W t) l) / frob M (net (scaled W t))) =
      (∑ l, e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l))) / frob M (net (scaled W t)) -
        kfun M W t * (∑ l, dnorm p (grad M (scaled W t) l)) / frob M (net (scaled W t)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  have hp1 : t * t ^ (L - 1) = t ^ L := by rw [← pow_succ', Nat.sub_add_cancel hL]
  have hp2 : t * t ^ (2 * L - 1) = t ^ (2 * L) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp3 : t ^ (2 * L) = (t ^ L) ^ 2 := by rw [← pow_mul]; congr 1; ring
  have h1 : t ^ (-((L : ℝ))) * (((∑ l, e2T (grad M (W t) l) (lay (W t) l) (lay J l)) * frob M (net (W t)) -
        e2 M (net (W t)) * ∑ l, frob (grad M (W t) l) (lay J l)) / frob M (net (W t)) ^ 2) =
      t⁻¹ * ((∑ l, e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l))) / frob M (net (scaled W t)) -
        kfun M W t * (∑ l, dnorm p (grad M (scaled W t) l)) / frob M (net (scaled W t))) := by
    rw [htL, hSd, hFd, hFn, hSn, kfun]
    have ht0 : t ≠ 0 := ht.ne'
    have htL0 : t ^ L ≠ 0 := pow_ne_zero L ht0
    have h1a : t ^ (2 * L - 1) * t ^ L = t⁻¹ * (t ^ L) ^ 3 := by
      have : t * (t ^ (2 * L - 1) * t ^ L) = (t ^ L) ^ 3 := by
        calc t * (t ^ (2 * L - 1) * t ^ L) = (t * t ^ (2 * L - 1)) * t ^ L := by ring
          _ = t ^ (2 * L) * t ^ L := by rw [hp2]
          _ = (t ^ L) ^ 2 * t ^ L := by rw [hp3]
          _ = (t ^ L) ^ 3 := by ring
      exact mul_left_cancel₀ ht0 (by rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht0, one_mul]; exact this)
    have h1b : t ^ (2 * L) * t ^ (L - 1) = t⁻¹ * (t ^ L) ^ 3 := by
      have : t * (t ^ (2 * L) * t ^ (L - 1)) = (t ^ L) ^ 3 := by
        calc t * (t ^ (2 * L) * t ^ (L - 1)) = t ^ (2 * L) * (t * t ^ (L - 1)) := by ring
          _ = (t ^ L) ^ 2 * t ^ L := by rw [hp3, hp1]
          _ = (t ^ L) ^ 3 := by ring
      exact mul_left_cancel₀ ht0 (by rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht0, one_mul]; exact this)
    set A := ∑ l, e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l))
    set B := ∑ l, dnorm p (grad M (scaled W t) l)
    set F := frob M (net (scaled W t))
    set S := e2 M (net (scaled W t))
    have eL : (t ^ L)⁻¹ * ((t ^ (2 * L - 1) * A * (t ^ L * F) - t ^ (2 * L) * S * (t ^ (L - 1) * B)) / (t ^ L * F) ^ 2) =
        (t ^ L)⁻¹ * (((t ^ (2 * L - 1) * t ^ L) * (A * F) - (t ^ (2 * L) * t ^ (L - 1)) * (S * B)) / ((t ^ L) ^ 2 * F ^ 2)) := by ring
    rw [eL, h1a, h1b]
    field_simp [ht0, htL0, hF]
  have h2 : -(L : ℝ) * t ^ (-((L : ℝ)) - 1) * (e2 M (net (W t)) / frob M (net (W t))) = t⁻¹ * (-(L : ℝ) * kfun M W t) := by
    rw [hpow1, kfun_eq ht]; ring
  dsimp only [Pi.div_apply]
  rw [hsum, mul_add, ← h2, ← h1]

/-- Young's inequality for conjugate exponents `p` and `q = p / (p - 1)`. -/
theorem young_pq {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ (p / (p - 1)) / (p / (p - 1)) + b ^ p / p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 0 < p / (p - 1) := div_pos hp0 hp1
  have hw : (p - 1) / p + 1 / p = 1 := by field_simp; ring
  have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ (p - 1) / p by positivity) (show 0 ≤ 1 / p by positivity)
    (Real.rpow_nonneg ha (p / (p - 1))) (Real.rpow_nonneg hb p) hw
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, div_mul_div_cancel₀ hp1.ne', div_self hp0.ne', Real.rpow_one,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  convert h1 using 1
  field_simp

section Critical
variable (hL : 2 ≤ L) (hp : 1 < p) (hpL : (p : ℝ) = L) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂)
  (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0)
  (hApp : Approaches (scaled W) (levelSet p M s₂))
  (hkM : svdK M = 2) (hs1 : sval M 0 = s₁) (hs2 : sval M 1 = s₂)

include hL hp hT hApp hkM hs1 hs2

theorem trapped_of_approaches (hpLe : p ≤ L) : Trapped p M s₂ u₁ u₂ v₁ v₂ (scaled W) :=
  fun _ hε => approaches_near hL hp hpLe hT hkM hs1 hs2 hApp hε

theorem tendsto_frob_s2 (hpLe : p ≤ L) : Tendsto (fun t => frob M (net (scaled W t))) atTop (𝓝 s₂) := by
  refine tendsto_of_approaches hApp fun y hy => ⟨(continuous_f M).continuousAt, ?_⟩
  exact (criticalSet_align (by omega) (coe_gt hp) hy.1).symm.trans hy.2

theorem tendsto_e2_zero (hpLe : p ≤ L) : Tendsto (fun t => e2 M (net (scaled W t))) atTop (𝓝 0) := by
  have hcont : Continuous fun Z : Layers h => e2 M (net Z) := by
    unfold e2
    exact ((((continuous_f M).pow 2).sub
      (((continuous_const.matrix_mul continuous_net.matrix_transpose).matrix_mul continuous_const).frob continuous_net))).div_const 2
  refine tendsto_of_approaches hApp fun y hy => ⟨hcont.continuousAt, ?_⟩
  obtain ⟨w, hw⟩ := level_line (by omega) hp hpLe hT hkM hs1 hs2 hy
  have h1 := e2_grad M y ⟨0, by omega⟩
  rw [← h1, line_grad' hL hT hw, outer_dec, e2_dec_one]

theorem tendsto_kfun_zero (hpLe : p ≤ L) : Tendsto (kfun M W) atTop (𝓝 0) := by
  have := (tendsto_e2_zero hL hp hT hApp hkM hs1 hs2 hpLe).div (tendsto_frob_s2 hL hp hT hApp hkM hs1 hs2 hpLe) hT.pos.ne'
  rwa [zero_div] at this

theorem tendsto_sval_zero (hpLe : p ≤ L) (l : Fin L) : Tendsto (fun t => sval (grad M (scaled W t) l) 0) atTop (𝓝 s₂) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT'⟩ := eventually_atTop.1 (trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe (ε / 2) (by positivity))
  exact ⟨T, fun t ht => by rw [Real.dist_eq]; linarith [(hT' t ht).top l]⟩

theorem tendsto_dval_zero (hpLe : p ≤ L) (l : Fin L) : Tendsto (fun t => dval p (grad M (scaled W t) l) 0) atTop (𝓝 1) := by
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  have h1 : Tendsto (fun t => gain p (grad M (scaled W t) l) * s₂) atTop (𝓝 1) := by
    simpa using ((isLittleO_one_iff ℝ).1 (trap_gn hZ l)).add_const 1
  have h2 : Tendsto (fun t => sval (grad M (scaled W t) l) 0 / s₂) atTop (𝓝 1) := by
    simpa [div_self hT.pos.ne'] using (tendsto_sval_zero hL hp hT hApp hkM hs1 hs2 hpLe l).div_const s₂
  have h12 : Tendsto (fun t => gain p (grad M (scaled W t) l) * s₂ * (sval (grad M (scaled W t) l) 0 / s₂)) atTop (𝓝 1) := by
    simpa only [mul_one] using h1.mul h2
  refine h12.congr' ?_
  filter_upwards [hZ 1 one_pos] with t ht
  rw [dval_zero (ht.ne l)]
  have := hT.pos.ne'
  field_simp

theorem tendsto_dnorm_s2 (hpLe : p ≤ L) (l : Fin L) : Tendsto (fun t => dnorm p (grad M (scaled W t) l)) atTop (𝓝 s₂) := by
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  have hp' : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  have h1 := tendsto_dval_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  have h2 := tendsto_sval_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  have h3 : Tendsto (fun t => sval (grad M (scaled W t) l) 0 / dval p (grad M (scaled W t) l) 0 ^ ((p : ℝ) - 1)) atTop (𝓝 s₂) := by
    have hpow : Tendsto (fun t => dval p (grad M (scaled W t) l) 0 ^ ((p : ℝ) - 1)) atTop (𝓝 ((1 : ℝ) ^ ((p : ℝ) - 1))) :=
      h1.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hpow
    have hdiv : Tendsto (fun t => sval (grad M (scaled W t) l) 0 / dval p (grad M (scaled W t) l) 0 ^ ((p : ℝ) - 1)) atTop (𝓝 (s₂ / 1)) :=
      h2.div hpow one_ne_zero
    rwa [div_one] at hdiv
  refine h3.congr' ?_
  filter_upwards [hZ 1 one_pos] with t ht
  have hGne := ht.ne l
  have hN := dnorm_pos (coe_gt hp) hGne
  have hs0 := sval_zero_pos hGne
  rw [dval, Real.mul_rpow (inv_nonneg.2 (Real.rpow_nonneg hN.le _)) (Real.rpow_nonneg hs0.le _),
    Real.inv_rpow (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le, ← Real.rpow_mul hs0.le,
    one_div_mul_cancel hp'.ne', Real.rpow_one, Real.rpow_one]
  field_simp

theorem tendsto_ratio_zero (hpLe : p ≤ L) (l : Fin L) : Tendsto (fun t => ratio (grad M (scaled W t) l)) atTop (𝓝 0) := by
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  have h1 := (isLittleO_one_iff ℝ).1 (trap_dfc hZ l)
  refine squeeze_zero (fun t => ratio_nonneg _) (fun t => le_max_right _ _) h1

/-- The off-diagonal bound `β` from `corner_small` for each layer `l`. -/
theorem layer_corner_bound (hpLe : p ≤ L) (l : Fin L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      let G := grad M (scaled W t) l
      let P := lay (scaled W t) l
      nF ((svdU G)ᵀ * P * svdV G) ≤ 8 ∧
      ∀ i j : Fin (svdK G), (i : ℕ) = 0 → (j : ℕ) = 1 →
        |((svdU G)ᵀ * P * svdV G) i j| ≤ C * ang u₁ u₂ v₁ v₂ (scaled W) t ∨
        |((svdU G)ᵀ * P * svdV G) j i| ≤ C * ang u₁ u₂ v₁ v₂ (scaled W) t := by
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  obtain ⟨Cr, hCr, hrb⟩ := (resid_bo hT hZ l).exists_pos
  set m := h l.succ
  set n := h l.castSucc
  set K₀ : ℝ := max (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr) + 2 * (2 * (max m n : ℝ) * Cr + 2) + 1 with hK0
  have hK0p : 0 < K₀ := by positivity
  refine ⟨26 * K₀, by positivity, ?_⟩
  have hP2 : ∀ᶠ t in atTop, nF (lay (scaled W t) l) ≤ 2 := by
    filter_upwards [hZ 1 one_pos, bh_unit hZ l.succ, uh_unit hZ l.castSucc] with t ht hb hu
    have h1 := nF_add (lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ)
      (bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ)
    rw [sub_add_cancel, nF_outer, hb, hu, mul_one] at h1
    have h2 : nF (lay (scaled W t) l - bh u₂ (scaled W) l.succ t * (uh v₂ (scaled W) l.castSucc t)ᵀ) ≤ 1 := ht.lay l
    linarith
  have hK0ang : ∀ᶠ t in atTop, K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t ≤ 1 / 4 := by
    have h1 := ((isLittleO_one_iff ℝ).1 (ang_lo hT hZ)).const_mul K₀
    rw [mul_zero] at h1
    filter_upwards [(tendsto_order.1 h1).2 (1 / 4) (by norm_num)] with t ht using ht.le
  by_cases hl : l.succ ≠ Fin.last L
  · filter_upwards [hZ (1 / 2) (by norm_num), hP2, hK0ang, lead_pos hT hZ l, sval_one_small hT hZ l (show 0 < s₂ / 4 by linarith [hT.pos]),
      hrb.bound, uh_unit hZ l.castSucc, bh_unit hZ l.succ, trap_fw_ne hZ l.castSucc] with t ht hP hKr hlead hs1s hres hu hb hfw
    set G := grad M (scaled W t) l
    set P := lay (scaled W t) l
    set A := svdU G
    set B := svdV G
    have hA : Aᵀ * A = 1 := svdU_orth G
    have hB : Bᵀ * B = 1 := svdV_orth G
    have hk2 : svdK G ≤ 2 := (svdK_grad_le_svdK M _ l).trans hkM.le
    have hAn : nF Aᵀ ≤ 2 := by rw [nF_transpose]; exact (nF_orth_le hA).trans (by exact_mod_cast hk2)
    have hBn : nF B ≤ 2 := (nF_orth_le hB).trans (by exact_mod_cast hk2)
    have hX : nF (Aᵀ * P * B) ≤ 8 := ((nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul hAn hP (nF_nonneg _) (by norm_num)))
      hBn (nF_nonneg _) (by norm_num))).trans_eq (by norm_num)
    refine ⟨hX, fun i j hi hj => Or.inr ?_⟩
    have hs := hT.pos
    have hlead0 : 0 < lead s₂ u₂ v₂ (scaled W) l t := by linarith
    have hang0 : 0 ≤ ang u₁ u₂ v₁ v₂ (scaled W) t := ang_nonneg t
    rw [Real.norm_of_nonneg (resid_nonneg hlead0), Real.norm_of_nonneg hang0] at hres
    have hmn1 : (n : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_right _ _
    have hsm := small_coordinates' (a := bh u₂ (scaled W) l.succ t) (b := uh v₂ (scaled W) l.castSucc t) hlead0 (by linarith) j (by rw [hj]; norm_num)
    have hpr := (perp_resid (a := bh u₂ (scaled W) l.succ t) (b := uh v₂ (scaled W) l.castSucc t) hA hB (svdK_le G) (s := fun i : Fin (svdK G) => sval G i) hlead0).2
    rw [svd_eq] at hpr
    have h1 : |(Bᵀ * uh v₂ (scaled W) l.castSucc t) j 0| ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have e1 : 2 * (n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) ≤
          2 * (max m n : ℝ) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t := by
        calc _ ≤ 2 * (max m n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
              mul_le_mul_of_nonneg_right (by linarith) (resid_nonneg hlead0)
          _ ≤ 2 * (max m n : ℝ) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
          _ = _ := by ring
      have e2 : 2 * (max m n : ℝ) * Cr ≤ K₀ := by
        have := le_max_left (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        linarith [show 0 ≤ 2 * (2 * (max m n : ℝ) * Cr + 2) + 1 by positivity]
      exact hsm.2.trans (e1.trans (mul_le_mul_of_nonneg_right e2 hang0))
    have h2 : nF (uh v₂ (scaled W) l.castSucc t - B * (Bᵀ * uh v₂ (scaled W) l.castSucc t)) ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have e1 : (1 + (n : ℝ) ^ 2) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) ≤
          (1 + (max m n : ℝ) ^ 2) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t := by
        calc _ ≤ (1 + (max m n : ℝ) ^ 2) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
              mul_le_mul_of_nonneg_right (by gcongr) (resid_nonneg hlead0)
          _ ≤ (1 + (max m n : ℝ) ^ 2) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
          _ = _ := by ring
      have e2 : (1 + (max m n : ℝ) ^ 2) * Cr ≤ K₀ := by
        have := le_max_right (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        linarith [show 0 ≤ 2 * (2 * (max m n : ℝ) * Cr + 2) + 1 by positivity]
      exact hpr.trans (e1.trans (mul_le_mul_of_nonneg_right e2 hang0))
    have h3 : |(Aᵀ * (P * uh v₂ (scaled W) l.castSucc t)) j 0| ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have hsc := uh_succ hfw
      have hPx : P * uh v₂ (scaled W) l.castSucc t = nF (P * uh v₂ (scaled W) l.castSucc t) • uh v₂ (scaled W) l.succ t := by
        rw [hsc.1, smul_nrm]
        intro h0
        have := hsc.2; rw [h0, nF_zero] at this
        have f1 : 0 < nF (fw v₂ (scaled W t) l.castSucc) := by have := (abs_le.1 (ht.fw2 l.castSucc)).1; linarith
        have f2 : 0 < nF (fw v₂ (scaled W t) l.succ) := by have := (abs_le.1 (ht.fw2 l.succ)).1; linarith
        have hpos1 : 0 < (nF (fw v₂ (scaled W t) l.castSucc))⁻¹ * nF (fw v₂ (scaled W t) l.succ) := by positivity
        linarith
      have hPx' : Aᵀ * (P * uh v₂ (scaled W) l.castSucc t) = nF (P * uh v₂ (scaled W) l.castSucc t) • (Aᵀ * bh u₂ (scaled W) l.succ t +
          Aᵀ * (uh v₂ (scaled W) l.succ t - bh u₂ (scaled W) l.succ t)) := by
        rw [hPx, Matrix.mul_smul, ← Matrix.mul_add]; congr 2; abel
      rw [hPx', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (nF_nonneg _), Matrix.add_apply]
      have hth : nF (uh v₂ (scaled W) l.succ t - bh u₂ (scaled W) l.succ t) ≤ ang u₁ u₂ v₁ v₂ (scaled W) t := by
        rw [← nF_neg, neg_sub]
        have hth1 := Finset.single_le_sum (f := fun k : Fin (L + 1) => if k ≠ 0 ∧ k ≠ Fin.last L then nF (bh u₂ (scaled W) k t - uh v₂ (scaled W) k t) else 0)
          (fun k _ => by split_ifs; exacts [nF_nonneg _, le_rfl]) (Finset.mem_univ l.succ)
        rw [ite_eq_left ⟨Fin.succ_ne_zero l, hl⟩] at hth1
        rw [ang]
        linarith [abs_nonneg (frob u₁ (uh v₂ (scaled W) (Fin.last L) t)), abs_nonneg (frob v₁ (bh u₂ (scaled W) 0 t))]
      have hd1 : |(Aᵀ * bh u₂ (scaled W) l.succ t) j 0| ≤ 2 * (max m n : ℝ) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        hsm.1.trans (by
          calc _ ≤ 2 * (max m n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
                mul_le_mul_of_nonneg_right (by linarith) (resid_nonneg hlead0)
            _ ≤ 2 * (max m n : ℝ) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
            _ = _ := by ring)
      have hd2 : |(Aᵀ * (uh v₂ (scaled W) l.succ t - bh u₂ (scaled W) l.succ t)) j 0| ≤ 2 * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        (abs_entry_le_nF _ _ _).trans ((nF_mul _ _).trans (mul_le_mul hAn hth (nF_nonneg _) (by norm_num)))
      have hd3 : |(Aᵀ * bh u₂ (scaled W) l.succ t) j 0 + (Aᵀ * (uh v₂ (scaled W) l.succ t - bh u₂ (scaled W) l.succ t)) j 0| ≤
          (2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        (abs_add_le _ _).trans (by linarith)
      have hν2 : nF (P * uh v₂ (scaled W) l.castSucc t) ≤ 2 := by
        refine (nF_mul _ _).trans ?_
        rw [hu, mul_one]; exact hP
      have e2 : 2 * (2 * (max m n : ℝ) * Cr + 2) ≤ K₀ := by
        have := le_max_left (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        have hpos0 : 0 ≤ max (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr) := le_trans (by positivity) this
        linarith
      calc _ ≤ 2 * ((2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t) :=
            mul_le_mul hν2 hd3 (abs_nonneg _) (by norm_num)
        _ = 2 * (2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 hang0
    exact (corner_small hA hB hk2 hP hu hKr hi hj h1 h2 h3).trans_eq (by ring)
  · have hl0 : l.castSucc ≠ 0 := by
      intro h0
      push Not at hl
      have h1 : (l : ℕ) = 0 := by simpa using congrArg Fin.val h0
      have h2 : (l : ℕ) + 1 = L := by simpa using congrArg Fin.val hl
      omega
    filter_upwards [hZ (1 / 2) (by norm_num), hP2, hK0ang, lead_pos hT hZ l, sval_one_small hT hZ l (show 0 < s₂ / 4 by linarith [hT.pos]),
      hrb.bound, uh_unit hZ l.castSucc, bh_unit hZ l.succ, trap_bw_ne hZ l.succ] with t ht hP hKr hlead hs1s hres hu hb hbw
    set G := grad M (scaled W t) l
    set P := lay (scaled W t) l
    set A := svdU G
    set B := svdV G
    have hA : Aᵀ * A = 1 := svdU_orth G
    have hB : Bᵀ * B = 1 := svdV_orth G
    have hk2 : svdK G ≤ 2 := (svdK_grad_le_svdK M _ l).trans hkM.le
    have hAn : nF Aᵀ ≤ 2 := by rw [nF_transpose]; exact (nF_orth_le hA).trans (by exact_mod_cast hk2)
    have hBn : nF B ≤ 2 := (nF_orth_le hB).trans (by exact_mod_cast hk2)
    have hX : nF (Aᵀ * P * B) ≤ 8 := ((nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul hAn hP (nF_nonneg _) (by norm_num)))
      hBn (nF_nonneg _) (by norm_num))).trans_eq (by norm_num)
    refine ⟨hX, fun i j hi hj => Or.inl ?_⟩
    have hs := hT.pos
    have hlead0 : 0 < lead s₂ u₂ v₂ (scaled W) l t := by linarith
    have hang0 : 0 ≤ ang u₁ u₂ v₁ v₂ (scaled W) t := ang_nonneg t
    rw [Real.norm_of_nonneg (resid_nonneg hlead0), Real.norm_of_nonneg hang0] at hres
    have hmn1 : (n : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_right _ _
    have hsm := small_coordinates' (a := bh u₂ (scaled W) l.succ t) (b := uh v₂ (scaled W) l.castSucc t) hlead0 (by linarith) j (by rw [hj]; norm_num)
    have hpr := (perp_resid (a := bh u₂ (scaled W) l.succ t) (b := uh v₂ (scaled W) l.castSucc t) hA hB (svdK_le G) (s := fun i : Fin (svdK G) => sval G i) hlead0).1
    rw [svd_eq] at hpr
    have h1 : |(Aᵀ * bh u₂ (scaled W) l.succ t) j 0| ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have e1 : 2 * (n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) ≤
          2 * (max m n : ℝ) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t := by
        calc _ ≤ 2 * (max m n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
              mul_le_mul_of_nonneg_right (by linarith) (resid_nonneg hlead0)
          _ ≤ 2 * (max m n : ℝ) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
          _ = _ := by ring
      have e2 : 2 * (max m n : ℝ) * Cr ≤ K₀ := by
        have := le_max_left (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        linarith [show 0 ≤ 2 * (2 * (max m n : ℝ) * Cr + 2) + 1 by positivity]
      exact hsm.1.trans (e1.trans (mul_le_mul_of_nonneg_right e2 hang0))
    have h2 : nF (bh u₂ (scaled W) l.succ t - A * (Aᵀ * bh u₂ (scaled W) l.succ t)) ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have e1 : (1 + (n : ℝ) ^ 2) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) ≤
          (1 + (max m n : ℝ) ^ 2) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t := by
        calc _ ≤ (1 + (max m n : ℝ) ^ 2) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
              mul_le_mul_of_nonneg_right (by gcongr) (resid_nonneg hlead0)
          _ ≤ (1 + (max m n : ℝ) ^ 2) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
          _ = _ := by ring
      have e2 : (1 + (max m n : ℝ) ^ 2) * Cr ≤ K₀ := by
        have := le_max_right (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        linarith [show 0 ≤ 2 * (2 * (max m n : ℝ) * Cr + 2) + 1 by positivity]
      exact hpr.trans (e1.trans (mul_le_mul_of_nonneg_right e2 hang0))
    have h3 : |(Bᵀ * (Pᵀ * bh u₂ (scaled W) l.succ t)) j 0| ≤ K₀ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      have hsc := bh_castSucc hbw
      have hPx : Pᵀ * bh u₂ (scaled W) l.succ t = nF (Pᵀ * bh u₂ (scaled W) l.succ t) • bh u₂ (scaled W) l.castSucc t := by
        rw [hsc.1, smul_nrm]
        intro h0
        have := hsc.2; rw [h0, nF_zero] at this
        have f1 : 0 < nF (bw u₂ (scaled W t) l.succ) := by have := (abs_le.1 (ht.bw2 l.succ)).1; linarith
        have f2 : 0 < nF (bw u₂ (scaled W t) l.castSucc) := by have := (abs_le.1 (ht.bw2 l.castSucc)).1; linarith
        have hpos1 : 0 < (nF (bw u₂ (scaled W t) l.succ))⁻¹ * nF (bw u₂ (scaled W t) l.castSucc) := by positivity
        linarith
      have hPx' : Bᵀ * (Pᵀ * bh u₂ (scaled W) l.succ t) = nF (Pᵀ * bh u₂ (scaled W) l.succ t) • (Bᵀ * uh v₂ (scaled W) l.castSucc t +
          Bᵀ * (bh u₂ (scaled W) l.castSucc t - uh v₂ (scaled W) l.castSucc t)) := by
        rw [hPx, Matrix.mul_smul, ← Matrix.mul_add]; congr 2; abel
      rw [hPx', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (nF_nonneg _), Matrix.add_apply]
      have hth : nF (bh u₂ (scaled W) l.castSucc t - uh v₂ (scaled W) l.castSucc t) ≤ ang u₁ u₂ v₁ v₂ (scaled W) t := by
        have hth1 := Finset.single_le_sum (f := fun k : Fin (L + 1) => if k ≠ 0 ∧ k ≠ Fin.last L then nF (bh u₂ (scaled W) k t - uh v₂ (scaled W) k t) else 0)
          (fun k _ => by split_ifs; exacts [nF_nonneg _, le_rfl]) (Finset.mem_univ l.castSucc)
        rw [ite_eq_left ⟨hl0, Fin.castSucc_ne_last l⟩] at hth1
        rw [ang]
        linarith [abs_nonneg (frob u₁ (uh v₂ (scaled W) (Fin.last L) t)), abs_nonneg (frob v₁ (bh u₂ (scaled W) 0 t))]
      have hd1 : |(Bᵀ * uh v₂ (scaled W) l.castSucc t) j 0| ≤ 2 * (max m n : ℝ) * Cr * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        hsm.2.trans (by
          calc _ ≤ 2 * (max m n : ℝ) * resid G (bh u₂ (scaled W) l.succ t) (uh v₂ (scaled W) l.castSucc t) (lead s₂ u₂ v₂ (scaled W) l t) :=
                mul_le_mul_of_nonneg_right (by linarith) (resid_nonneg hlead0)
            _ ≤ 2 * (max m n : ℝ) * (Cr * ang u₁ u₂ v₁ v₂ (scaled W) t) := mul_le_mul_of_nonneg_left hres (by positivity)
            _ = _ := by ring)
      have hBnt : nF Bᵀ ≤ 2 := by rw [nF_transpose]; exact hBn
      have hd2 : |(Bᵀ * (bh u₂ (scaled W) l.castSucc t - uh v₂ (scaled W) l.castSucc t)) j 0| ≤ 2 * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        (abs_entry_le_nF _ _ _).trans ((nF_mul _ _).trans (mul_le_mul hBnt hth (nF_nonneg _) (by norm_num)))
      have hd3 : |(Bᵀ * uh v₂ (scaled W) l.castSucc t) j 0 + (Bᵀ * (bh u₂ (scaled W) l.castSucc t - uh v₂ (scaled W) l.castSucc t)) j 0| ≤
          (2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t :=
        (abs_add_le _ _).trans (by linarith)
      have hν2 : nF (Pᵀ * bh u₂ (scaled W) l.succ t) ≤ 2 := by
        refine (nF_mul _ _).trans ?_
        rw [nF_transpose, hb, mul_one]; exact hP
      have e2 : 2 * (2 * (max m n : ℝ) * Cr + 2) ≤ K₀ := by
        have := le_max_left (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr)
        have hpos0 : 0 ≤ max (2 * (max m n : ℝ) * Cr) ((1 + (max m n : ℝ) ^ 2) * Cr) := le_trans (by positivity) this
        linarith
      calc _ ≤ 2 * ((2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t) :=
            mul_le_mul hν2 hd3 (abs_nonneg _) (by norm_num)
        _ = 2 * (2 * (max m n : ℝ) * Cr + 2) * ang u₁ u₂ v₁ v₂ (scaled W) t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 hang0
    have hPt : nF Pᵀ ≤ 2 := by rw [nF_transpose]; exact hP
    have htr := corner_small hB hA hk2 hPt hb hKr hi hj h1 h2 h3
    have heq : (Bᵀ * Pᵀ * A) j i = (Aᵀ * P * B) i j := by
      have : (Aᵀ * P * B)ᵀ = Bᵀ * Pᵀ * A := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← this, Matrix.transpose_apply]
    rw [← heq]
    exact htr.trans_eq (by ring)

/-- Lower bound for one layer contribution, with errors `-ε |k| - C ang ^ p`, used in place of (7.7). -/
theorem layer_kfun_lower (hpLe : p ≤ L) (l : Fin L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      let G := grad M (scaled W t) l
      let P := lay (scaled W t) l
      (1 - ε) * s₂ * ratio G ^ ((p : ℝ) / (p - 1)) - ε * |kfun M W t| - C * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) ≤
        e2T G P (sdir p G) / frob M (net (scaled W t)) - kfun M W t * dnorm p G / frob M (net (scaled W t)) := by
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hq : (0 : ℝ) < (p : ℝ) / (p - 1) := div_pos (by linarith) hp1
  obtain ⟨Cb, hCb, hcorn⟩ := layer_corner_bound hL hp hT hApp hkM hs1 hs2 hpLe l
  set δ := min (ε / 4) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
  have hFlim := tendsto_frob_s2 hL hp hT hApp hkM hs1 hs2 hpLe
  have hslim := tendsto_sval_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  have hdlim := tendsto_dval_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  have hNlim := tendsto_dnorm_s2 hL hp hT hApp hkM hs1 hs2 hpLe l
  have hrlim := tendsto_ratio_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  set Kβ : ℝ := 32 * s₂ * (8 * Cb) with hKβ
  have hKβp : 0 < Kβ := by have := hT.pos; positivity
  set αs : ℝ := (δ * s₂) ^ (((p : ℝ) - 1) / p) with hαs
  have hαsp : 0 < αs := Real.rpow_pos_of_pos (mul_pos hδ hT.pos) _
  set C : ℝ := (Kβ / αs) ^ (p : ℝ) / p + 1 with hCdef
  refine ⟨C, by positivity, ?_⟩
  -- `a` approaches 1 uniformly via `F = s 0 * a + s 1 * w`
  have hF_ev := Metric.tendsto_atTop.1 hFlim (min (s₂ / 2) (s₂ * δ / 8)) (lt_min (by linarith [hT.pos]) (by have := hT.pos; positivity))
  have hs_ev := Metric.tendsto_atTop.1 hslim (min (s₂ / 2) (s₂ * δ / 8)) (lt_min (by linarith [hT.pos]) (by have := hT.pos; positivity))
  have hd_ev := Metric.tendsto_atTop.1 hdlim (δ / 8) (by positivity)
  have hN_ev := Metric.tendsto_atTop.1 hNlim (s₂ * δ / 8) (by have := hT.pos; positivity)
  have hr_ev := Metric.tendsto_atTop.1 hrlim (δ / 128) (by positivity)
  obtain ⟨T1, hT1⟩ := hF_ev
  obtain ⟨T2, hT2⟩ := hs_ev
  obtain ⟨T3, hT3⟩ := hd_ev
  obtain ⟨T4, hT4⟩ := hN_ev
  obtain ⟨T5, hT5⟩ := hr_ev
  filter_upwards [hZ 1 one_pos, hcorn, eventually_ge_atTop (max (max (max T1 T2) (max T3 T4)) T5)] with t ht ⟨hX, hβc⟩ hge
  have ht1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hge))
  have ht2 : T2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hge))
  have ht3 : T3 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hge))
  have ht4 : T4 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hge))
  have ht5 : T5 ≤ t := (le_max_right _ _).trans hge
  set G := grad M (scaled W t) l
  set P := lay (scaled W t) l
  have hGne : G ≠ 0 := ht.ne l
  have hk0 : 0 < svdK G := svdK_pos_of_ne hGne
  have hk2 : svdK G ≤ 2 := (svdK_grad_le_svdK M _ l).trans hkM.le
  have hs1zero : svdK G ≤ 1 → sval G 1 = 0 := fun h1 => svdK_zero G h1
  have hang0 : 0 ≤ ang u₁ u₂ v₁ v₂ (scaled W) t := ang_nonneg t
  obtain ⟨a, w, β, hFw, hw8, hβb, hlf⟩ := layer_formula hk0 hk2 (svdU_orth G) (svdV_orth G)
    (s := fun i => sval G i) (d := fun i => dval p G i) hs1zero P hX (by norm_num) (mul_nonneg hCb.le hang0) hβc
  rw [svd_eq G, frob_grad_lay] at hFw
  rw [svd_eq G, ← sdir_dval hp G, e2_grad] at hlf
  set F := frob M (net (scaled W t))
  set s0 := sval G 0
  set s1 := sval G 1
  set d0 := dval p G 0
  set d1 := dval p G 1
  set N := dnorm p G
  set ρ := ratio G
  have hs := hT.pos
  have hFd := hT1 t ht1; rw [Real.dist_eq] at hFd
  have hsd := hT2 t ht2; rw [Real.dist_eq] at hsd
  have hdd := hT3 t ht3; rw [Real.dist_eq] at hdd
  have hNd := hT4 t ht4; rw [Real.dist_eq] at hNd
  have hrd := hT5 t ht5; rw [Real.dist_eq, sub_zero, abs_of_nonneg (ratio_nonneg G)] at hrd
  have hF_lo : s₂ / 2 ≤ F := by have := (abs_le.1 (hFd.le.trans (min_le_left _ _))).1; linarith
  have hF_hi : F ≤ 3 * s₂ / 2 := by have := (abs_le.1 (hFd.le.trans (min_le_left _ _))).2; linarith
  have hF_close : |F - s₂| ≤ s₂ * δ / 8 := hFd.le.trans (min_le_right _ _)
  have hs0_lo : s₂ / 2 ≤ s0 := by have := (abs_le.1 (hsd.le.trans (min_le_left _ _))).1; linarith
  have hs0_hi : s0 ≤ 3 * s₂ / 2 := by have := (abs_le.1 (hsd.le.trans (min_le_left _ _))).2; linarith
  have hs0_close : |s0 - s₂| ≤ s₂ * δ / 8 := hsd.le.trans (min_le_right _ _)
  have hs1_eq : s1 = s0 * ρ := by
    dsimp only [s0, s1, ρ, ratio]; field_simp [show sval G 0 ≠ 0 by linarith]
  have ha_close : |a - 1| ≤ 3 * δ / 4 := by
    have e1 : s0 * (a - 1) = (F - s₂) - (s0 - s₂) - s1 * w := by linarith
    have e2 : |s1 * w| ≤ (3 * s₂ / 2) * (δ / 128) * 8 := by
      rw [abs_mul, hs1_eq, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (ratio_nonneg G)]
      exact mul_le_mul (mul_le_mul hs0_hi hrd.le (ratio_nonneg G) (by linarith)) hw8 (abs_nonneg _) (by positivity)
    have e3 : s0 * |a - 1| ≤ |F - s₂| + |s0 - s₂| + |s1 * w| := by
      calc s0 * |a - 1| = |s0 * (a - 1)| := by rw [abs_mul, abs_of_pos (show 0 < s0 by linarith)]
        _ = |(F - s₂) - (s0 - s₂) - s1 * w| := by rw [e1]
        _ ≤ |(F - s₂) - (s0 - s₂)| + |s1 * w| := abs_sub _ _
        _ ≤ |F - s₂| + |s0 - s₂| + |s1 * w| := add_le_add (abs_sub _ _) le_rfl
    have e4 : s0 * |a - 1| ≤ (s₂ / 2) * (3 * δ / 4) := by
      have h_e2 : (3 * s₂ / 2) * (δ / 128) * 8 = 3 * (s₂ * δ) / 32 := by ring
      have h_rhs : (s₂ / 2) * (3 * δ / 4) = 3 * (s₂ * δ) / 8 := by ring
      have h_pos : 0 < s₂ * δ := mul_pos hs hδ
      linarith only [hF_close, hs0_close, e2, e3, h_e2, h_rhs, h_pos]
    nlinarith only [e4, hs0_lo, hs, abs_nonneg (a - 1)]
  have ha_lo : 1 / 2 ≤ a := by have := (abs_le.1 ha_close).1; linarith
  have ha_hi : a ≤ 3 / 2 := by have := (abs_le.1 ha_close).2; linarith
  have hF0 : F ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  -- Rewrite the LHS identity using `hlf`
  have hsplit : e2T G P (sdir p G) / F - kfun M W t * N / F =
      s0 * s1 * d1 * a / F + d0 * s0 * s1 * β / (a * F) + kfun M W t * (d0 / a - N / F) := by
    have e1 : e2T G P (sdir p G) = (s0 * s1 * d1 * a ^ 2 + d0 * (e2 M (net (scaled W t)) + s0 * s1 * β)) / a := by
      field_simp [ha0]; linarith
    have hk_eq : kfun M W t = e2 M (net (scaled W t)) / F := rfl
    rw [e1, hk_eq]
    field_simp [ha0, hF0]
    ring
  change (1 - ε) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) - ε * |kfun M W t| - C * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) ≤
    e2T G P (sdir p G) / F - kfun M W t * N / F
  rw [hsplit]
  -- Term 1: `s0 * s1 * d1 * a / F ≥ (1 - 3 * δ) * s₂ * ρ ^ q`
  have hd1_eq : d1 = d0 * ρ ^ (1 / ((p : ℝ) - 1)) := by
    dsimp only [d1, d0, ρ]
    rw [dval_eq hp hGne 1, dval_zero hGne]; rfl
  have hρq : ρ * ρ ^ (1 / ((p : ℝ) - 1)) = ρ ^ ((p : ℝ) / (p - 1)) := by
    rcases (ratio_nonneg G).eq_or_lt with h0 | h0
    · change ratio G * ratio G ^ (1 / ((p : ℝ) - 1)) = ratio G ^ ((p : ℝ) / (p - 1))
      rw [← h0, zero_mul, Real.zero_rpow hq.ne']
    · have h0' : 0 < ρ := h0
      rw [show (p : ℝ) / (p - 1) = 1 + 1 / ((p : ℝ) - 1) by field_simp [hp1.ne']; ring,
        Real.rpow_add h0', Real.rpow_one]
  have hterm1 : (1 - 3 * δ) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) ≤ s0 * s1 * d1 * a / F := by
    have e1 : s0 * s1 * d1 * a / F = (s0 ^ 2 * d0 * a / F) * ρ ^ ((p : ℝ) / (p - 1)) := by
      rw [hs1_eq, hd1_eq, ← hρq]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (ratio_nonneg G) _)
    rw [le_div_iff₀ (show 0 < F by linarith)]
    have h1 : s₂ * (1 - δ / 8) ≤ s0 := by have := (abs_le.1 hs0_close).1; linarith
    have h2 : 1 - δ / 8 ≤ d0 := by have := (abs_le.1 hdd.le).1; linarith
    have h3 : 1 - 3 * δ / 4 ≤ a := by have := (abs_le.1 ha_close).1; linarith
    have h4 : F ≤ s₂ * (1 + δ / 8) := by have := (abs_le.1 hF_close).2; linarith
    have h5a : 1 - δ / 4 ≤ (1 - δ / 8) ^ 2 := by nlinarith only [hδ, hδ2]
    have h5b : 1 - 3 * δ / 8 ≤ (1 - δ / 8) ^ 2 * (1 - δ / 8) := by nlinarith only [h5a, hδ, hδ2]
    have h5c : (1 - 3 * δ / 8) * (1 - 3 * δ / 4) ≤ (1 - δ / 8) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4) :=
      mul_le_mul_of_nonneg_right h5b (by linarith only [hδ2])
    have h5d : (1 - 3 * δ) * (1 + δ / 8) ≤ (1 - 3 * δ / 8) * (1 - 3 * δ / 4) := by nlinarith only [hδ, hδ2]
    have h5 : (1 - 3 * δ) * (1 + δ / 8) ≤ (1 - δ / 8) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4) := h5d.trans h5c
    have h6 : (s₂ * (1 - δ / 8)) ^ 2 ≤ s0 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs.le (by linarith only [hδ2])) h1 2
    have h7 : (s₂ * (1 - δ / 8)) ^ 2 * (1 - δ / 8) ≤ s0 ^ 2 * d0 :=
      mul_le_mul h6 h2 (by linarith only [hδ2]) (sq_nonneg _)
    have h8 : (s₂ * (1 - δ / 8)) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4) ≤ s0 ^ 2 * d0 * a :=
      mul_le_mul h7 h3 (by linarith only [hδ2]) (mul_nonneg (sq_nonneg _) (dval_nonneg hp G 0))
    have h9 : (1 - 3 * δ) * s₂ * F ≤ (1 - 3 * δ) * s₂ * (s₂ * (1 + δ / 8)) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith only [hδ2]) hs.le)
    have h10 : (1 - 3 * δ) * s₂ * (s₂ * (1 + δ / 8)) ≤ (s₂ * (1 - δ / 8)) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4) := by
      have ha' : (s₂ * (1 - δ / 8)) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4) = s₂ ^ 2 * ((1 - δ / 8) ^ 2 * (1 - δ / 8) * (1 - 3 * δ / 4)) := by ring
      have hb' : (1 - 3 * δ) * s₂ * (s₂ * (1 + δ / 8)) = s₂ ^ 2 * ((1 - 3 * δ) * (1 + δ / 8)) := by ring
      rw [ha', hb']
      exact mul_le_mul_of_nonneg_left h5 (sq_nonneg s₂)
    linarith only [h8, h9, h10]
  -- Term 2: `|d0 * s0 * s1 * β / (a * F)| ≤ δ * s₂ * ρ ^ q + C * ang ^ p`
  have hterm2 : -(δ * s₂ * ρ ^ ((p : ℝ) / (p - 1)) + C * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ)) ≤ d0 * s0 * s1 * β / (a * F) := by
    have hd0_hi : d0 ≤ 2 := by have := (abs_le.1 hdd.le).2; linarith only [this, hδ2]
    have hd0_lo : 0 ≤ d0 := dval_nonneg hp G 0
    have hβa : |β| ≤ 8 * Cb * ang u₁ u₂ v₁ v₂ (scaled W) t := hβb.trans_eq (by ring)
    have haF_pos : 0 < a * F := mul_pos (by linarith only [ha_lo]) (by linarith only [hF_lo, hs])
    have habs : |d0 * s0 * s1 * β / (a * F)| ≤ Kβ * ρ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      rw [abs_div, abs_of_pos haF_pos, hs1_eq, div_le_iff₀ haF_pos]
      have h1 : |d0 * s0 * (s0 * ρ) * β| = d0 * s0 ^ 2 * ρ * |β| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0_lo,
          abs_of_pos (show 0 < s0 by linarith only [hs0_lo, hs]), abs_of_nonneg (ratio_nonneg G)]; ring
      rw [h1]
      have h2 : d0 * s0 ^ 2 ≤ 2 * (3 * s₂ / 2) ^ 2 :=
        mul_le_mul hd0_hi (by nlinarith only [hs0_hi, hs0_lo, hs]) (sq_nonneg _) (by norm_num)
      have h3 : 1 / 2 * (s₂ / 2) ≤ a * F := mul_le_mul ha_lo hF_lo (by linarith only [hs]) (by linarith only [ha_lo])
      have h4 : d0 * s0 ^ 2 * ρ * |β| ≤ (2 * (3 * s₂ / 2) ^ 2) * ρ * (8 * Cb * ang u₁ u₂ v₁ v₂ (scaled W) t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 (ratio_nonneg G)) hβa (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (ratio_nonneg G))
      have h5 : 2 * (3 * s₂ / 2) ^ 2 * (8 * Cb) ≤ Kβ * (1 / 2 * (s₂ / 2)) := by
        rw [hKβ]
        have h_lhs : 2 * (3 * s₂ / 2) ^ 2 * (8 * Cb) = 36 * (s₂ ^ 2 * Cb) := by ring
        have h_rhs : 32 * s₂ * (8 * Cb) * (1 / 2 * (s₂ / 2)) = 64 * (s₂ ^ 2 * Cb) := by ring
        have h_nn : 0 ≤ s₂ ^ 2 * Cb := mul_nonneg (sq_nonneg s₂) hCb.le
        linarith only [h_lhs, h_rhs, h_nn]
      calc d0 * s0 ^ 2 * ρ * |β| ≤ 2 * (3 * s₂ / 2) ^ 2 * (8 * Cb) * (ρ * ang u₁ u₂ v₁ v₂ (scaled W) t) := by
            linarith only [h4, show (2 * (3 * s₂ / 2) ^ 2) * ρ * (8 * Cb * ang u₁ u₂ v₁ v₂ (scaled W) t) =
              2 * (3 * s₂ / 2) ^ 2 * (8 * Cb) * (ρ * ang u₁ u₂ v₁ v₂ (scaled W) t) by ring]
        _ ≤ Kβ * (1 / 2 * (s₂ / 2)) * (ρ * ang u₁ u₂ v₁ v₂ (scaled W) t) :=
            mul_le_mul_of_nonneg_right h5 (mul_nonneg (ratio_nonneg G) hang0)
        _ ≤ Kβ * (a * F) * (ρ * ang u₁ u₂ v₁ v₂ (scaled W) t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hKβp.le) (mul_nonneg (ratio_nonneg G) hang0)
        _ = _ := by ring
    have hy := young_pq hp' (a := αs * ρ) (b := (Kβ / αs) * ang u₁ u₂ v₁ v₂ (scaled W) t)
      (mul_nonneg hαsp.le (ratio_nonneg G)) (mul_nonneg (div_nonneg hKβp.le hαsp.le) hang0)
    have hmul : (αs * ρ) * ((Kβ / αs) * ang u₁ u₂ v₁ v₂ (scaled W) t) = Kβ * ρ * ang u₁ u₂ v₁ v₂ (scaled W) t := by
      field_simp [hαsp.ne']
    rw [hmul, Real.mul_rpow hαsp.le (ratio_nonneg G), Real.mul_rpow (div_nonneg hKβp.le hαsp.le) hang0] at hy
    have hαq : αs ^ ((p : ℝ) / (p - 1)) = δ * s₂ := by
      rw [hαs, ← Real.rpow_mul (mul_nonneg hδ.le hs.le), div_mul_div_cancel₀ (show (p : ℝ) ≠ 0 by linarith only [hp']),
        div_self hp1.ne', Real.rpow_one]
    rw [hαq] at hy
    have hq1 : 1 ≤ (p : ℝ) / (p - 1) := (one_le_div hp1).2 (by linarith only [hp'])
    have hy1 : δ * s₂ * ρ ^ ((p : ℝ) / (p - 1)) / ((p : ℝ) / (p - 1)) ≤ δ * s₂ * ρ ^ ((p : ℝ) / (p - 1)) :=
      div_le_self (mul_nonneg (mul_nonneg hδ.le hs.le) (Real.rpow_nonneg (ratio_nonneg G) _)) hq1
    have hy2 : (Kβ / αs) ^ (p : ℝ) * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) / p ≤ C * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) := by
      rw [hCdef, add_mul, one_mul, mul_div_right_comm]
      linarith [Real.rpow_nonneg hang0 (p : ℝ)]
    have hbound : |d0 * s0 * s1 * β / (a * F)| ≤ δ * s₂ * ρ ^ ((p : ℝ) / (p - 1)) + C * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) :=
      habs.trans (hy.trans (add_le_add hy1 hy2))
    exact (abs_le.1 hbound).1
  -- Term 3: `|k * (d0 / a - N / F)| ≤ ε * |k|`
  have hterm3 : -(ε * |kfun M W t|) ≤ kfun M W t * (d0 / a - N / F) := by
    have h1 : |d0 / a - 1| ≤ 2 * δ := by
      have : d0 / a - 1 = (d0 - 1 - (a - 1)) / a := by field_simp [ha0]; ring
      rw [this, abs_div, abs_of_pos (show 0 < a by linarith only [ha_lo]), div_le_iff₀ (show 0 < a by linarith only [ha_lo])]
      have e1 : |d0 - 1 - (a - 1)| ≤ |d0 - 1| + |a - 1| := abs_sub _ _
      have e2 : δ ≤ 2 * δ * a := by nlinarith only [ha_lo, hδ]
      linarith only [e1, e2, hdd.le, ha_close, hδ]
    have h2 : |N / F - 1| ≤ 2 * δ := by
      have : N / F - 1 = (N - s₂ - (F - s₂)) / F := by field_simp [hF0]; ring
      rw [this, abs_div, abs_of_pos (show 0 < F by linarith only [hF_lo, hs]), div_le_iff₀ (show 0 < F by linarith only [hF_lo, hs])]
      have e1 : |N - s₂ - (F - s₂)| ≤ |N - s₂| + |F - s₂| := abs_sub _ _
      have e2 : s₂ * δ ≤ 2 * δ * F := by nlinarith only [hF_lo, hδ, hs]
      linarith only [e1, e2, hNd.le, hF_close, mul_pos hs hδ]
    have h3 : |d0 / a - N / F| ≤ ε := by
      have : d0 / a - N / F = (d0 / a - 1) - (N / F - 1) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith only [h1, h2, hδ1])
    have h4 : |kfun M W t * (d0 / a - N / F)| ≤ ε * |kfun M W t| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    exact (abs_le.1 h4).1
  have h4δ : (1 - ε) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) ≤ (1 - 4 * δ) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) := by
    have hnn : 0 ≤ s₂ * ρ ^ ((p : ℝ) / (p - 1)) := mul_nonneg hs.le (Real.rpow_nonneg (ratio_nonneg G) _)
    have : (1 - ε) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) = (1 - ε) * (s₂ * ρ ^ ((p : ℝ) / (p - 1))) := by ring
    have : (1 - 4 * δ) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) = (1 - 4 * δ) * (s₂ * ρ ^ ((p : ℝ) / (p - 1))) := by ring
    nlinarith only [hδ1, hnn, ‹(1 - ε) * s₂ * _ = _›, ‹(1 - 4 * δ) * s₂ * _ = _›]
  have hcomb : (1 - 3 * δ) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) - δ * s₂ * ρ ^ ((p : ℝ) / (p - 1)) =
      (1 - 4 * δ) * s₂ * ρ ^ ((p : ℝ) / (p - 1)) := by ring
  linarith only [hterm1, hterm2, hterm3, h4δ, hcomb]

/-- The lower bound (7.8) for `∑ l, ratio l ^ q` in terms of `|k(t)|`, when `p = L`. -/
theorem sum_ratio_lower (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hSVD : IsCompactSVD M U ![s₁, s₂] V) (hpLe : p ≤ L) (hpEq : (p : ℝ) = L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, (1 - ε) * L * (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) * |kfun M W t| ≤
      s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hq : (p : ℝ) / (p - 1) = (L : ℝ) / (L - 1) := by rw [hpEq]
  have hs := hT.pos
  have hs1p : 0 < s₁ := hs.trans hT.lt
  have hFlim := tendsto_frob_s2 hL hp hT hApp hkM hs1 hs2 hpLe
  have hslim := fun l => tendsto_sval_zero hL hp hT hApp hkM hs1 hs2 hpLe l
  -- The scaling factor `((F ^ (L - 1) * (s₁ * s₂)) / ∏ l, (sval l 0) ^ 2) ^ (1 / (L - 1))` tends to `(s₁ / s₂) ^ (1 / (L - 1)) / s₂`
  set g : ℝ → ℝ := fun t => (frob M (net (scaled W t)) ^ (L - 1) * (s₁ * s₂) / ∏ l, sval (grad M (scaled W t) l) 0 ^ 2) ^ (1 / ((L : ℝ) - 1))
  have hglim : Tendsto g atTop (𝓝 ((s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂)) := by
    have hnum : Tendsto (fun t => frob M (net (scaled W t)) ^ (L - 1) * (s₁ * s₂)) atTop (𝓝 (s₂ ^ (L - 1) * (s₁ * s₂))) :=
      (hFlim.pow (L - 1)).mul_const _
    have hden : Tendsto (fun t => ∏ l : Fin L, sval (grad M (scaled W t) l) 0 ^ 2) atTop (𝓝 (∏ _l : Fin L, s₂ ^ 2)) :=
      tendsto_finsetProd _ fun l _ => (hslim l).pow 2
    have hden_val : (∏ _l : Fin L, s₂ ^ 2) = s₂ ^ (2 * L) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hden_val] at hden
    have hrat := hnum.div hden (pow_ne_zero _ hs.ne')
    have hval : s₂ ^ (L - 1) * (s₁ * s₂) / s₂ ^ (2 * L) = (s₁ / s₂) / s₂ ^ (L - 1) := by
      have e1 : s₂ ^ (2 * L) = s₂ ^ (L - 1) * s₂ ^ (L - 1) * s₂ ^ 2 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e1]; field_simp [hs.ne']
    rw [hval] at hrat
    have hpos : 0 < (s₁ / s₂) / s₂ ^ (L - 1) := by positivity
    have hpow := hrat.rpow_const (p := 1 / ((L : ℝ) - 1)) (Or.inl hpos.ne')
    have hval2 : ((s₁ / s₂) / s₂ ^ (L - 1)) ^ (1 / ((L : ℝ) - 1)) = (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂ := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, mul_one_div_cancel hL1.ne', Real.rpow_one]
    rwa [hval2] at hpow
  have hgtarg : (1 - ε) * ((s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂) < (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂ := by
    have : 0 < (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂ := by positivity
    nlinarith
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  filter_upwards [(tendsto_order.1 hglim).1 _ hgtarg, (tendsto_order.1 hFlim).1 (s₂ / 2) (by linarith), hZ 1 one_pos] with t hg hF ht
  have hF0 : 0 < frob M (net (scaled W t)) := by linarith
  have hs0p : ∀ l, 0 < sval (grad M (scaled W t) l) 0 := fun l => sval_zero_pos (ht.ne l)
  have he2 := e2_pow_le hSVD hL0 (scaled W t)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he2
  have htop : ∏ l, top2 (grad M (scaled W t) l) = (∏ l, sval (grad M (scaled W t) l) 0 ^ 2) * ∏ l, ratio (grad M (scaled W t) l) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [top2, ratio]; field_simp [(hs0p l).ne']
  rw [htop] at he2
  have he2k : |e2 M (net (scaled W t))| = |kfun M W t| * frob M (net (scaled W t)) := by
    rw [kfun, abs_div, abs_of_pos hF0, div_mul_cancel₀ _ hF0.ne']
  rw [he2k, mul_pow, mul_assoc] at he2
  have hprod_pos : 0 < ∏ l, sval (grad M (scaled W t) l) 0 ^ 2 := Finset.prod_pos fun l _ => sq_pos_of_pos (hs0p l)
  have hdiv : |kfun M W t| ^ (L - 1) * (frob M (net (scaled W t)) ^ (L - 1) * (s₁ * s₂) / ∏ l, sval (grad M (scaled W t) l) 0 ^ 2) ≤
      ∏ l, ratio (grad M (scaled W t) l) := by
    rw [← mul_div_assoc, div_le_iff₀ hprod_pos, mul_comm _ (∏ l, _)]
    exact he2
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (show 0 ≤ 1 / ((L : ℝ) - 1) by positivity)
  rw [Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, mul_one_div_cancel hL1.ne', Real.rpow_one] at hrpow
  have hamgm : (∏ l, ratio (grad M (scaled W t) l)) ^ (1 / ((L : ℝ) - 1)) ≤
      (1 / (L : ℝ)) * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) := by
    have h1 := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin L)) (fun _ => 1 / (L : ℝ))
      (fun l => ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1))) (fun _ _ => by positivity) (by simp [hL'.ne'])
      fun l _ => Real.rpow_nonneg (ratio_nonneg _) _
    rw [← Finset.mul_sum] at h1
    refine (le_of_eq ?_).trans h1
    rw [← Real.finsetProd_rpow _ _ fun l _ => ratio_nonneg _]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Real.rpow_mul (ratio_nonneg _), hq]
    congr 1; field_simp
  have hstep : (1 - ε) * ((s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂) * |kfun M W t| ≤
      (1 / (L : ℝ)) * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) := by
    calc _ ≤ g t * |kfun M W t| := mul_le_mul_of_nonneg_right hg.le (abs_nonneg _)
      _ = |kfun M W t| * g t := mul_comm _ _
      _ ≤ (∏ l, ratio (grad M (scaled W t) l)) ^ (1 / ((L : ℝ) - 1)) := hrpow
      _ ≤ _ := hamgm
  have hfinal := mul_le_mul_of_nonneg_left hstep (show 0 ≤ s₂ * L by positivity)
  have eL : s₂ * L * ((1 - ε) * ((s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) / s₂) * |kfun M W t|) =
      (1 - ε) * L * (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) * |kfun M W t| := by field_simp [hs.ne']
  have eR : s₂ * L * (1 / (L : ℝ) * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1))) =
      s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) := by field_simp [hL'.ne']
  rw [eL, eR] at hfinal
  exact hfinal

/-- Version of the differential inequality (7.9) for `k(t)` when `p = L`, with final error `-C t ^ (-7 L / 4)`. -/
theorem kfun_ode (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hSVD : IsCompactSVD M U ![s₁, s₂] V) (hpLe : p ≤ L) (hpEq : (p : ℝ) = L)
    (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0) :
    ∃ (c₀ η₀ C : ℝ) (kd : ℝ → ℝ), 0 < c₀ ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ᶠ t in atTop, 0 < t ∧ HasDerivAt (kfun M W) (t⁻¹ * kd t) t ∧
        -(L : ℝ) * kfun M W t + L * (1 + c₀) * |kfun M W t| +
          η₀ * s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) - C * t ^ (-(7 : ℝ) * L / 4) ≤ kd t := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  set r := (s₁ / s₂) ^ (1 / ((L : ℝ) - 1)) with hr
  have hr1 : 1 < r := Real.one_lt_rpow ((one_lt_div hT.pos).2 hT.lt) (by positivity)
  set c₀ := (r - 1) / 4 with hc0
  have hc0p : 0 < c₀ := by linarith
  -- Choose `ε > 0` small enough that `(1 - 2 ε) * (1 - ε) * r - ε ≥ 1 + c₀`
  set ε := min ((r - 1) / (8 * r + 4)) (1 / 8) with hεdef
  have hεp : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hε1 : ε ≤ 1 / 8 := min_le_right _ _
  have hε2 : ε * (8 * r + 4) ≤ r - 1 := (le_div_iff₀ (show 0 < 8 * r + 4 by linarith)).1 (min_le_left _ _)
  have hcoef : 1 + c₀ ≤ (1 - 2 * ε) * (1 - ε) * r - ε := by
    have h1 : (1 - 2 * ε) * (1 - ε) * r = r - 3 * ε * r + 2 * ε ^ 2 * r := by ring
    rw [h1]
    nlinarith [sq_nonneg ε]
  choose Cl hCl hlay using fun l => layer_kfun_lower hL hp hT hApp hkM hs1 hs2 hpLe l hεp
  have hsum_lo := sum_ratio_lower hL hp hT hApp hkM hs1 hs2 U V hSVD hpLe hpEq hεp
  obtain ⟨Ca, hCa, hang⟩ := (ang_decay hL hp hT hW hG hZ (η := 1 / 4) (by norm_num)).exists_pos
  have hFlim := tendsto_frob_s2 hL hp hT hApp hkM hs1 hs2 hpLe
  set K : ℝ := (∑ l, Cl l) * Ca ^ (p : ℝ) + 1 with hKdef
  have hKp : 0 < K := by
    have : 0 ≤ ∑ l, Cl l := Finset.sum_nonneg fun l _ => (hCl l).le
    positivity
  refine ⟨c₀, ε, K, fun t => -(L : ℝ) * kfun M W t +
      ∑ l, (e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l)) / frob M (net (scaled W t)) -
        kfun M W t * dnorm p (grad M (scaled W t) l) / frob M (net (scaled W t))), hc0p, hεp, hKp, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.1 hFlim).1 (s₂ / 2) (by linarith [hT.pos]),
    eventually_all.2 hlay, hsum_lo, hang.bound] with t ht hF hl hsr ha
  have hFne : frob M (net (scaled W t)) ≠ 0 := by linarith [hT.pos]
  refine ⟨ht, hasDerivAt_kfun hL0 hp hW hG ht hFne, ?_⟩
  have h1 : ∑ l, ((1 - ε) * s₂ * ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) - ε * |kfun M W t| -
      Cl l * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ)) ≤
      ∑ l, (e2T (grad M (scaled W t) l) (lay (scaled W t) l) (sdir p (grad M (scaled W t) l)) / frob M (net (scaled W t)) -
        kfun M W t * dnorm p (grad M (scaled W t) l) / frob M (net (scaled W t))) :=
    Finset.sum_le_sum fun l _ => hl l
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at h1
  have hsum_nn : 0 ≤ s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) :=
    mul_nonneg hT.pos.le (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (ratio_nonneg _) _)
  have h2 : (1 - 2 * ε) * (1 - ε) * L * r * |kfun M W t| ≤ (1 - 2 * ε) * (s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1))) := by
    have := mul_le_mul_of_nonneg_left hsr (show 0 ≤ 1 - 2 * ε by linarith)
    linarith
  have h3 : ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) ≤ Ca ^ (p : ℝ) * t ^ (-(7 : ℝ) * L / 4) := by
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (ang_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at ha
    have h4 := Real.rpow_le_rpow (ang_nonneg t) ha (show 0 ≤ (p : ℝ) by linarith [show (1 : ℝ) < p by exact_mod_cast hp])
    rw [Real.mul_rpow hCa.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le] at h4
    refine h4.trans_eq ?_
    rw [hpEq]; congr 2; ring
  have h4 : (∑ l, Cl l) * ang u₁ u₂ v₁ v₂ (scaled W) t ^ (p : ℝ) ≤ K * t ^ (-(7 : ℝ) * L / 4) := by
    have hCs : 0 ≤ ∑ l, Cl l := Finset.sum_nonneg fun l _ => (hCl l).le
    have h5 := mul_le_mul_of_nonneg_left h3 hCs
    have h6 : 0 ≤ t ^ (-(7 : ℝ) * L / 4) := Real.rpow_nonneg ht.le _
    rw [hKdef]; nlinarith
  have h5 : L * (1 + c₀) * |kfun M W t| ≤ ((1 - 2 * ε) * (1 - ε) * L * r - L * ε) * |kfun M W t| := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hL'.le) (abs_nonneg (kfun M W t))
    linarith
  have h6 : (1 - ε) * s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) =
      (1 - 2 * ε) * (s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1))) +
        ε * s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) := by ring
  linarith

end Critical

section ScalarDecay

/-- From the scalar differential inequality with time error, bound `|k(t)|` and the dyadic integral of
`R(u) / u` on intervals `[t, 2 t]` where `R` is continuous. -/
theorem scalar_kfun_decay {k kd R : ℝ → ℝ} {L c₀ C : ℝ} (hL : 2 ≤ L) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hk0 : Tendsto k atTop (𝓝 0)) (hR : ∀ t, 0 ≤ R t)
    (hode : ∀ᶠ t in atTop, 0 < t ∧ HasDerivAt k (t⁻¹ * kd t) t ∧
      -L * k t + L * (1 + c₀) * |k t| + R t - C * t ^ (-7 * L / 4) ≤ kd t) :
    ∃ (T K : ℝ), 1 ≤ T ∧ 0 < K ∧ (∀ t, T ≤ t → |k t| ≤ K * t ^ (-7 * L / 4)) ∧
      ∀ t, T ≤ t → ContinuousOn R (Icc t (2 * t)) → ∫ u in t..(2 * t), R u / u ≤ K * t ^ (-7 * L / 4) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hode
  set T := max T₀ 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have key : ∀ t, T ≤ t → 0 < t ∧ HasDerivAt k (t⁻¹ * kd t) t ∧
      -L * k t + L * (1 + c₀) * |k t| + R t - C * t ^ (-7 * L / 4) ≤ kd t := fun t ht =>
    hT₀ t ((le_max_left _ _).trans ht)
  set B : ℝ := 7 * L / 4 with hBdef
  have hBp : 0 < B := by positivity
  have hBneg : -7 * L / 4 = -B := by rw [hBdef]; ring
  -- Upper bound: `k t ≤ (C / (L * c₀)) * t ^ (-B)`
  set A₁ : ℝ := C / (L * c₀) with hA1
  have hA1p : 0 < A₁ := by positivity
  have hupper : ∀ t, T ≤ t → k t ≤ A₁ * t ^ (-B) := by
    set g : ℝ → ℝ := fun t => t ^ (-(L * c₀)) * (k t - A₁ * t ^ (-B))
    have hgd : ∀ t, T ≤ t → HasDerivAt g (t ^ (-(L * c₀) - 1) * (-(L * c₀) * (k t - A₁ * t ^ (-B)) + kd t + B * A₁ * t ^ (-B))) t := fun t ht => by
      have ht0 := (key t ht).1
      have hd1 : HasDerivAt (fun τ : ℝ => τ ^ (-(L * c₀))) (-(L * c₀) * t ^ (-(L * c₀) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd2 : HasDerivAt (fun τ : ℝ => τ ^ (-B)) ((-B) * t ^ (-B - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd3 := hd1.mul ((key t ht).2.1.sub (hd2.const_mul A₁))
      refine hd3.congr_deriv ?_
      rw [Real.rpow_sub_one ht0.ne', Real.rpow_sub_one ht0.ne']
      dsimp only [Pi.sub_apply]
      field_simp [ht0.ne']
      ring
    have hgmono : MonotoneOn g (Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ici] at ht; exact (hgd t (le_of_lt ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      have ht' : T ≤ t := le_of_lt ht
      rw [(hgd t ht').deriv]
      obtain ⟨ht0, -, hkd⟩ := key t ht'
      rw [hBneg] at hkd
      refine mul_nonneg (Real.rpow_nonneg ht0.le _) ?_
      have h1 : L * c₀ * k t ≤ -L * k t + L * (1 + c₀) * |k t| := by
        rcases le_total 0 (k t) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]
          have hnk : 0 ≤ -k t := by linarith
          have hLc : 0 ≤ L * (2 + 2 * c₀) := by positivity
          have := mul_nonneg hLc hnk
          linarith
      have h2 : L * c₀ * A₁ = C := by rw [hA1]; field_simp [show L * c₀ ≠ 0 by positivity]
      have h2' : L * c₀ * (A₁ * t ^ (-B)) = C * t ^ (-B) := by rw [← mul_assoc, h2]
      have h3 : 0 ≤ B * A₁ * t ^ (-B) := by positivity
      have h4 : 0 ≤ R t := hR t
      linarith
    intro t ht
    by_contra hlt
    push Not at hlt
    have hgt : 0 < g t := mul_pos (Real.rpow_pos_of_pos (key t ht).1 _) (sub_pos.2 hlt)
    have hlim : Tendsto (fun u => k u - A₁ * u ^ (-B)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_neg_atTop hBp
      simpa using hk0.sub (h1.const_mul A₁)
    have hcontra : Tendsto (fun u => k u - A₁ * u ^ (-B)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (show 0 < L * c₀ by positivity)).const_mul_atTop hgt)
      filter_upwards [eventually_ge_atTop t] with u hu
      have h1 := hgmono ht (ht.trans hu) hu
      have hu0 : 0 < u := (key u (ht.trans hu)).1
      have h2 : g t * u ^ (L * c₀) ≤ g u * u ^ (L * c₀) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)
      have h3 : g u * u ^ (L * c₀) = k u - A₁ * u ^ (-B) := by
        simp only [g]; rw [mul_comm _ (u ^ (L * c₀)), ← mul_assoc, ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero, one_mul]
      linarith
    exact not_tendsto_atTop_of_tendsto_nhds hlim hcontra
  -- Lower bound: `k t ≥ -(A₂ + M₀) * t ^ (-B)`
  set A₂ : ℝ := C / (L * (2 + c₀) - B) with hA2
  have hden2 : 0 < L * (2 + c₀) - B := by rw [hBdef]; nlinarith
  have hA2p : 0 < A₂ := div_pos hC hden2
  set M₀ : ℝ := max 0 (-(T ^ (L * (2 + c₀)) * (k T + A₂ * T ^ (-B)))) with hM0
  have hM0n : 0 ≤ M₀ := le_max_left _ _
  have hlower : ∀ t, T ≤ t → -(A₂ + M₀) * t ^ (-B) ≤ k t := by
    set h : ℝ → ℝ := fun t => t ^ (L * (2 + c₀)) * (k t + A₂ * t ^ (-B))
    have hhd : ∀ t, T ≤ t → HasDerivAt h (t ^ (L * (2 + c₀) - 1) * (L * (2 + c₀) * (k t + A₂ * t ^ (-B)) + kd t - B * A₂ * t ^ (-B))) t := fun t ht => by
      have ht0 := (key t ht).1
      have hd1 : HasDerivAt (fun τ : ℝ => τ ^ (L * (2 + c₀))) (L * (2 + c₀) * t ^ (L * (2 + c₀) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd2 : HasDerivAt (fun τ : ℝ => τ ^ (-B)) ((-B) * t ^ (-B - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd3 := hd1.mul ((key t ht).2.1.add (hd2.const_mul A₂))
      refine hd3.congr_deriv ?_
      rw [Real.rpow_sub_one ht0.ne', Real.rpow_sub_one ht0.ne']
      dsimp only [Pi.add_apply]
      field_simp [ht0.ne']
      ring
    have hhmono : MonotoneOn h (Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ici] at ht; exact (hhd t (le_of_lt ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      have ht' : T ≤ t := le_of_lt ht
      rw [(hhd t ht').deriv]
      obtain ⟨ht0, -, hkd⟩ := key t ht'
      rw [hBneg] at hkd
      refine mul_nonneg (Real.rpow_nonneg ht0.le _) ?_
      have h1 : -(L * (2 + c₀)) * k t ≤ -L * k t + L * (1 + c₀) * |k t| := by
        rcases le_total 0 (k t) with h | h
        · rw [abs_of_nonneg h]
          have := mul_nonneg (show 0 ≤ L * (2 + 2 * c₀) by positivity) h
          linarith
        · rw [abs_of_nonpos h]; linarith
      have h2 : (L * (2 + c₀) - B) * A₂ = C := by rw [hA2]; field_simp [hden2.ne']
      have h2' : L * (2 + c₀) * (A₂ * t ^ (-B)) - B * A₂ * t ^ (-B) = C * t ^ (-B) := by
        calc _ = ((L * (2 + c₀) - B) * A₂) * t ^ (-B) := by ring
          _ = C * t ^ (-B) := by rw [h2]
      have h3 : 0 ≤ R t := hR t
      linarith
    intro t ht
    have ht0 := (key t ht).1
    have h1 : -M₀ ≤ h t := (neg_le.2 (le_max_right _ _)).trans (hhmono self_mem_Ici ht ht)
    have h2 : -M₀ * t ^ (-(L * (2 + c₀))) ≤ k t + A₂ * t ^ (-B) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (-(L * (2 + c₀))))
      have h4 : h t * t ^ (-(L * (2 + c₀))) = k t + A₂ * t ^ (-B) := by
        simp only [h]; rw [mul_comm _ (t ^ (-(L * (2 + c₀)))), ← mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, one_mul]
      linarith
    have h3 : t ^ (-(L * (2 + c₀))) ≤ t ^ (-B) := Real.rpow_le_rpow_of_exponent_le (hT1.trans ht) (by linarith)
    nlinarith
  set K₀ := max A₁ (A₂ + M₀) with hK0def
  have hK0p : 0 < K₀ := lt_of_lt_of_le hA1p (le_max_left _ _)
  have habs : ∀ t, T ≤ t → |k t| ≤ K₀ * t ^ (-B) := fun t ht => abs_le.2 ⟨by
    have h1 : -(K₀ * t ^ (-B)) ≤ -(A₂ + M₀) * t ^ (-B) := by
      nlinarith [le_max_right A₁ (A₂ + M₀), Real.rpow_nonneg (key t ht).1.le (-B)]
    exact h1.trans (hlower t ht),
    (hupper t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (key t ht).1.le (-B)))⟩
  set K := K₀ + (2 * K₀ + (L * K₀ + C) * 2) with hKdef
  refine ⟨T, K, hT1, by positivity, fun t ht => ?_, fun t ht hRc => ?_⟩
  · rw [hBneg]
    have hKge : K₀ ≤ K := by rw [hKdef]; nlinarith [hK0p, hC, hL]
    exact (habs t ht).trans (mul_le_mul_of_nonneg_right hKge (Real.rpow_nonneg (key t ht).1.le (-B)))
  · rw [hBneg]
    have ht0 : 0 < t := (key t ht).1
    have hle : t ≤ 2 * t := by linarith
    have h1 : ∀ u ∈ Icc t (2 * t), R u / u ≤ u⁻¹ * kd u + (L * K₀ + C) * t ^ (-B) / t := fun u hu => by
      have huT : T ≤ u := ht.trans hu.1
      obtain ⟨hu0, -, hkd⟩ := key u huT
      rw [hBneg] at hkd
      have h2 : R u ≤ kd u + L * |k u| + C * u ^ (-B) := by
        have h3 : L * k u ≤ L * |k u| := mul_le_mul_of_nonneg_left (le_abs_self (k u)) (show 0 ≤ L by linarith)
        have h4 : 0 ≤ L * (1 + c₀) * |k u| := by positivity
        linarith
      have h3 : u ^ (-B) ≤ t ^ (-B) := Real.rpow_le_rpow_of_nonpos ht0 hu.1 (by linarith)
      have h4 : R u ≤ kd u + (L * K₀ + C) * t ^ (-B) := by
        have h5 := mul_le_mul_of_nonneg_left (habs u huT) (show 0 ≤ L by linarith)
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ L * K₀ + C by positivity)
        linarith
      have h5 : R u / u ≤ u⁻¹ * kd u + (L * K₀ + C) * t ^ (-B) / u := by
        rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hu0.le)
      have h6 : (L * K₀ + C) * t ^ (-B) / u ≤ (L * K₀ + C) * t ^ (-B) / t :=
        div_le_div_of_nonneg_left (by positivity) ht0 hu.1
      linarith
    have hRc_div : ContinuousOn (fun u => R u / u) (Icc t (2 * t)) :=
      hRc.div continuousOn_id fun u hu => (ht0.trans_le hu.1).ne'
    have hint : ∀ x ∈ Icc t (2 * t), IntervalIntegrable (fun u => R u / u) volume t x := fun x hx =>
      (hRc_div.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    set c_lin : ℝ := (L * K₀ + C) * t ^ (-B) / t
    set f : ℝ → ℝ := fun x => k x + c_lin * x - ∫ u in t..x, R u / u
    have hfc : ContinuousOn f (Icc t (2 * t)) := by
      have hc1 : ContinuousOn k (Icc t (2 * t)) := fun x hx => (key x (ht.trans hx.1)).2.1.continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun x => c_lin * x) (Icc t (2 * t)) := (continuous_const.mul continuous_id).continuousOn
      have hc3 : ContinuousOn (fun x => ∫ u in t..x, R u / u) (Icc t (2 * t)) := fun x hx => by
        have hI := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t) (b := 2 * t)
          (by rw [uIcc_of_le hle]; exact hRc_div.integrableOn_Icc)
        exact (hI x (by rw [uIcc_of_le hle]; exact hx)).mono (by rw [uIcc_of_le hle])
      exact (hc1.add hc2).sub hc3
    have hfd : ∀ x ∈ Ioo t (2 * t), HasDerivAt f (x⁻¹ * kd x + c_lin - R x / x) x := fun x hx => by
      have hd1 := (key x (ht.trans hx.1.le)).2.1
      have hd2 : HasDerivAt (fun τ => c_lin * τ) c_lin x := by simpa using (hasDerivAt_id x).const_mul c_lin
      have hd3 : HasDerivAt (fun τ => ∫ u in t..τ, R u / u) (R x / x) x :=
        intervalIntegral.integral_hasDerivAt_right (hint x (Ioo_subset_Icc_self hx))
          ((hRc_div.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hRc_div.continuousAt (Icc_mem_nhds hx.1 hx.2))
      exact (hd1.add hd2).sub hd3
    have hfmono : MonotoneOn f (Icc t (2 * t)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t (2 * t)) hfc
        (fun x hx => by rw [interior_Icc] at hx; exact (hfd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hfd x hx).deriv]
      linarith [h1 x (Ioo_subset_Icc_self hx)]
    have hft := hfmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [f, intervalIntegral.integral_same, sub_zero] at hft
    have h2t_pow : (2 * t) ^ (-B) ≤ t ^ (-B) := Real.rpow_le_rpow_of_nonpos ht0 hle (by linarith)
    have hk1 := (abs_le.1 (habs t ht)).1
    have hk2 := (abs_le.1 (habs (2 * t) (ht.trans hle))).2
    have hc_lin_mul : c_lin * (2 * t) - c_lin * t = (L * K₀ + C) * t ^ (-B) := by
      simp only [c_lin]; field_simp [ht0.ne']; ring
    have hbound : ∫ u in t..(2 * t), R u / u ≤ (2 * K₀ + (L * K₀ + C)) * t ^ (-B) := by
      have : k (2 * t) ≤ K₀ * t ^ (-B) := hk2.trans (mul_le_mul_of_nonneg_left h2t_pow hK0p.le)
      linarith
    refine hbound.trans ?_
    have : 2 * K₀ + (L * K₀ + C) ≤ K := by rw [hKdef]; nlinarith [hL, hK0p, hC]
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht0.le _)

/-- Weighted Young inequality used to pass from the dyadic integral bound to a bound on `dsize`. -/
theorem rpow_inv_le_young {L : ℕ} (hL : 2 ≤ L) {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    x ^ (1 / (L : ℝ)) ≤ (1 / (L : ℝ)) * R ^ (L - 1) * x + R⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hw : 1 / (L : ℝ) + ((L : ℝ) - 1) / L = 1 := by field_simp [hL0.ne']; ring
  have h1 := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / (L : ℝ) by positivity) (show 0 ≤ ((L : ℝ) - 1) / L by positivity)
    (show 0 ≤ R ^ (L - 1) * x by positivity) (inv_nonneg.2 hR.le) hw
  have h2 : (R ^ (L - 1) * x) ^ (1 / (L : ℝ)) * (R⁻¹) ^ (((L : ℝ) - 1) / L) = x ^ (1 / (L : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hR.le _) hx, ← Real.rpow_natCast R (L - 1), ← Real.rpow_mul hR.le,
      Real.inv_rpow hR.le, mul_right_comm, ← Real.rpow_neg hR.le, ← Real.rpow_add hR,
      Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have e1 : ((L : ℝ) - 1) * (1 / (L : ℝ)) + -(((L : ℝ) - 1) / L) = 0 := by ring
    rw [e1, Real.rpow_zero, one_mul]
  rw [h2] at h1
  have h3 : ((L : ℝ) - 1) / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have h4 : ((L : ℝ) - 1) / L * R⁻¹ ≤ R⁻¹ := mul_le_of_le_one_left (inv_nonneg.2 hR.le) h3
  linarith

/-- Dyadic decomposition helper for `dsize_critical`. -/
theorem exists_dyadic {T s : ℝ} (hT : 0 < T) (hs : T ≤ s) :
    ∃ n : ℕ, 2 ^ n * T ≤ s ∧ s ≤ 2 ^ (n + 1) * T := by
  have hsub : ∃ m : ℕ, s < 2 ^ m * T := by
    obtain ⟨m, hm⟩ := exists_nat_gt (s / T)
    refine ⟨m, ?_⟩
    have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    rw [div_lt_iff₀ hT] at hm
    nlinarith
  classical
  set m := Nat.find hsub
  have hm : s < 2 ^ m * T := Nat.find_spec hsub
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, pow_zero, one_mul] at hm; linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have := Nat.find_min hsub (show m - 1 < m by omega)
    exact not_lt.1 this
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hm.le

end ScalarDecay

section CriticalEnd
variable (hL : 2 ≤ L) (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂)
  (hApp : Approaches (scaled W) (levelSet p M s₂))
  (hkM : svdK M = 2) (hs1 : sval M 0 = s₁) (hs2 : sval M 1 = s₂)

include hL hp hT hApp hkM hs1 hs2

/-- **Proposition 7.5 at `p = L`**: Section 7.3 bound on `dsize`, used in `TrapVolume.second_level_null`. -/
theorem dsize_critical (U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ) (V : Matrix (Fin (h 0)) (Fin 2) ℝ)
    (hSVD : IsCompactSVD M U ![s₁, s₂] V) (hpLe : p ≤ L) (hpEq : (p : ℝ) = L)
    (hW : GFlow p M 0 W) (hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0) :
    dsize u₂ v₂ W =O[atTop] One := by
  have hL0 : 0 < L := by omega
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hZ := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpLe
  obtain ⟨c₀, η₀, Ck, kd, hc₀, hη₀, hCk, hode⟩ := kfun_ode hL hp hT hApp hkM hs1 hs2 U V hSVD hpLe hpEq hW hG
  set R : ℝ → ℝ := fun t => η₀ * s₂ * ∑ l, ratio (grad M (scaled W t) l) ^ ((p : ℝ) / (p - 1)) with hRdef
  have hRnn : ∀ t, 0 ≤ R t := fun t => mul_nonneg (mul_nonneg hη₀.le hT.pos.le)
    (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (ratio_nonneg _) _)
  obtain ⟨T₁, K₁, hT₁, hK₁, _, hintR⟩ := scalar_kfun_decay hL' hc₀ hCk
    (tendsto_kfun_zero hL hp hT hApp hkM hs1 hs2 hpLe) hRnn hode
  obtain ⟨d, Cd, hCd, hd⟩ := dsize_deriv hL hp hT hW hG hZ
  obtain ⟨Ca, hCa, hang⟩ := (ang_decay hL hp hT hW hG hZ (η := 1 / 4) (by norm_num)).exists_pos
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hd.and (hang.bound.and (hZ 1 one_pos)))
  set T := max T₁ (max T₂ 1) with hTdef
  have hT_ge1 : 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := by linarith
  have hT_geT1 : T₁ ≤ T := le_max_left _ _
  have hT_geT2 : T₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  -- Continuity of `ratio (grad M (scaled W u) l)` on `[T, ∞)`
  have hWcont : ContinuousOn W (Ici 0) := (hW.speed (coe_gt hp)).continuousOn (zero_lt_one.trans (coe_gt hp)).ne'
  have hZcont : ContinuousOn (scaled W) (Ici T) := by
    refine ContinuousOn.smul (continuousOn_inv₀.mono fun t ht => (hT_pos.trans_le ht).ne')
      (hWcont.mono fun t ht => (hT_pos.trans_le ht).le)
  have hrc : ∀ l, ContinuousOn (fun u => ratio (grad M (scaled W u) l)) (Ici T) := fun l => by
    have hc1 : ContinuousOn (fun u => sval (grad M (scaled W u) l) 1) (Ici T) :=
      (continuous_sval 1).comp_continuousOn ((continuous_grad_right M l).comp_continuousOn hZcont)
    have hc0 : ContinuousOn (fun u => sval (grad M (scaled W u) l) 0) (Ici T) :=
      (continuous_sval 0).comp_continuousOn ((continuous_grad_right M l).comp_continuousOn hZcont)
    exact hc1.div hc0 fun u hu => (sval_zero_pos ((hT₂ u (hT_geT2.trans hu)).2.2.ne l)).ne'
  have hRc : ContinuousOn R (Ici T) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
    have hqp : (0 : ℝ) < (p : ℝ) / (p - 1) := div_pos (by linarith [show (1 : ℝ) < p by exact_mod_cast hp])
      (sub_pos.2 (by exact_mod_cast hp))
    exact (hrc l).rpow_const fun u _ => Or.inr hqp.le
  -- Dyadic step bound: for `t ≥ T` and `s ∈ [t, 2 * t]`, `dsize s - dsize t ≤ M_step * t ^ (-1 / 2)`
  set M_step : ℝ := Cd * ((2 * K₁ / (L * η₀ * s₂) + L) + Ca) with hMstep
  have hMstep_nn : 0 ≤ M_step := by have := hT.pos; positivity
  have hstep : ∀ t, T ≤ t → ∀ s ∈ Icc t (2 * t), dsize u₂ v₂ W s - dsize u₂ v₂ W t ≤ M_step * t ^ (-(1 / 2 : ℝ)) := by
    intro t ht s hs
    have ht1 : 1 ≤ t := hT_ge1.trans ht
    have ht0 : 0 < t := by linarith
    have h2t : t ≤ 2 * t := by linarith
    have hIsub : Icc t (2 * t) ⊆ Ici T := fun u hu => ht.trans hu.1
    -- Continuous upper bound `g(u)` for `d u` on `[t, 2 * t]`
    set g : ℝ → ℝ := fun u => Cd * (∑ l, ((1 / (L : ℝ)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * ratio (grad M (scaled W u) l) ^ ((p : ℝ) / (p - 1)) +
        (t ^ (3 / 2 : ℝ))⁻¹) + Ca * u ^ (-2 + (1 / 4 : ℝ)))
    have hgc : ContinuousOn g (Icc t (2 * t)) := by
      refine continuousOn_const.mul ((continuousOn_finsetSum _ fun l _ => ?_).add ?_)
      · have hqp : (0 : ℝ) < (p : ℝ) / (p - 1) := div_pos (by linarith [show (1 : ℝ) < p by exact_mod_cast hp])
          (sub_pos.2 (by exact_mod_cast hp))
        exact (continuousOn_const.mul (((hrc l).mono hIsub).rpow_const fun _ _ => Or.inr hqp.le)).add continuousOn_const
      · exact continuousOn_const.mul (continuousOn_id.rpow_const fun u hu => Or.inl (ht0.trans_le hu.1).ne')
    have hdg : ∀ u ∈ Icc t (2 * t), d u ≤ g u := fun u hu => by
      have huT2 : T₂ ≤ u := hT_geT2.trans (ht.trans hu.1)
      obtain ⟨⟨-, hdu⟩, ha, -⟩ := hT₂ u huT2
      have hu0 : 0 < u := ht0.trans_le hu.1
      rw [Real.norm_of_nonneg (ang_nonneg u), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at ha
      refine hdu.trans (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun l _ => ?_) ha) hCd.le)
      have h1 : ratio (grad M (scaled W u) l) ^ (1 / ((p : ℝ) - 1)) =
          (ratio (grad M (scaled W u) l) ^ ((p : ℝ) / (p - 1))) ^ (1 / (L : ℝ)) := by
        rw [← Real.rpow_mul (ratio_nonneg _), hpEq]
        congr 1; field_simp [hLpos.ne']
      rw [h1]
      exact rpow_inv_le_young hL (Real.rpow_nonneg (ratio_nonneg _) _) (Real.rpow_pos_of_pos ht0 _)
    -- Apply `AntitoneOn` to `x ↦ dsize x - ∫ u in t..x, g u`
    have hintg : ∀ x ∈ Icc t (2 * t), IntervalIntegrable g volume t x := fun x hx =>
      (hgc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    set F : ℝ → ℝ := fun x => dsize u₂ v₂ W x - ∫ u in t..x, g u
    have hFc : ContinuousOn F (Icc t (2 * t)) := by
      have hc1 : ContinuousOn (dsize u₂ v₂ W) (Icc t (2 * t)) := fun x hx =>
        (hT₂ x (hT_geT2.trans (ht.trans hx.1))).1.1.continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun x => ∫ u in t..x, g u) (Icc t (2 * t)) := fun x hx => by
        have hI := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t) (b := 2 * t)
          (by rw [uIcc_of_le h2t]; exact hgc.integrableOn_Icc)
        exact (hI x (by rw [uIcc_of_le h2t]; exact hx)).mono (by rw [uIcc_of_le h2t])
      exact hc1.sub hc2
    have hFd : ∀ x ∈ Ioo t (2 * t), HasDerivAt F (d x - g x) x := fun x hx =>
      (hT₂ x (hT_geT2.trans (ht.trans hx.1.le))).1.1.sub
        (intervalIntegral.integral_hasDerivAt_right (hintg x (Ioo_subset_Icc_self hx))
          ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hgc.continuousAt (Icc_mem_nhds hx.1 hx.2)))
    have hFanti : AntitoneOn F (Icc t (2 * t)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t (2 * t)) hFc
        (fun x hx => by rw [interior_Icc] at hx; exact (hFd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hFd x hx).deriv]
      linarith [hdg x (Ioo_subset_Icc_self hx)]
    have hFs := hFanti ⟨le_rfl, h2t⟩ hs hs.1
    simp only [F, intervalIntegral.integral_same, sub_zero] at hFs
    have hgnn : ∀ u ∈ Icc t (2 * t), 0 ≤ g u := fun u hu => by
      refine mul_nonneg hCd.le (add_nonneg (Finset.sum_nonneg fun l _ => add_nonneg ?_ (inv_nonneg.2 (Real.rpow_nonneg ht0.le _))) ?_)
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (ratio_nonneg _) _)
      · exact mul_nonneg hCa.le (Real.rpow_nonneg (ht0.trans_le hu.1).le _)
    have hint_le : ∫ u in t..s, g u ≤ ∫ u in t..(2 * t), g u := by
      have hsub_int : (∫ u in t..s, g u) + (∫ u in s..(2 * t), g u) = ∫ u in t..(2 * t), g u :=
        intervalIntegral.integral_add_adjacent_intervals (hintg s hs)
          ((hgc.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable)
      have hnn : 0 ≤ ∫ u in s..(2 * t), g u :=
        intervalIntegral.integral_nonneg hs.2 fun u hu => hgnn u ⟨hs.1.trans hu.1, hu.2⟩
      linarith
    -- Now bound `∫ u in t..(2 * t), g u`
    have hRint := hintR t (hT_geT1.trans ht) (hRc.mono hIsub)
    have hRint_no_u : ∫ u in t..(2 * t), R u ≤ 2 * t * (K₁ * t ^ (-7 * (L : ℝ) / 4)) := by
      have h1 : ∀ u ∈ Icc t (2 * t), R u ≤ 2 * t * (R u / u) := fun u hu => by
        have hu0 : 0 < u := ht0.trans_le hu.1
        rw [mul_div_assoc', le_div_iff₀ hu0, mul_comm (2 * t)]
        exact mul_le_mul_of_nonneg_left hu.2 (hRnn u)
      have h2 : ∫ u in t..(2 * t), R u ≤ ∫ u in t..(2 * t), 2 * t * (R u / u) :=
        intervalIntegral.integral_mono_on h2t ((hRc.mono hIsub).intervalIntegrable_of_Icc h2t)
          ((continuousOn_const.mul ((hRc.mono hIsub).div continuousOn_id fun u hu => (ht0.trans_le hu.1).ne')).intervalIntegrable_of_Icc h2t) h1
      rw [intervalIntegral.integral_const_mul (2 * t)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hRint (mul_nonneg zero_le_two ht0.le))
    -- Express `g u` in terms of `R u` + constants + `u ^ (-7 / 4)`
    have hg_eq : ∀ u ∈ Icc t (2 * t),
        g u ≤ Cd * ((1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * R u + L * (t ^ (3 / 2 : ℝ))⁻¹ + Ca * t ^ (-(7 / 4 : ℝ))) := fun u hu => by
      have hsum : ∑ l : Fin L, ((1 / (L : ℝ)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * ratio (grad M (scaled W u) l) ^ ((p : ℝ) / (p - 1)) +
          (t ^ (3 / 2 : ℝ))⁻¹) =
          (1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * R u + L * (t ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hRdef]
        have hs20 : s₂ ≠ 0 := hT.pos.ne'
        field_simp [hLpos.ne', hη₀.ne', hs20]
      have hu_pow : u ^ (-2 + (1 / 4 : ℝ)) ≤ t ^ (-(7 / 4 : ℝ)) := by
        rw [show (-2 + (1 / 4 : ℝ)) = -(7 / 4 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_nonpos ht0 hu.1 (by norm_num)
      simp only [g, hsum]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hCd.le
    have hbound_g : ∫ u in t..(2 * t), g u ≤
        Cd * ((1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * (2 * t * (K₁ * t ^ (-7 * (L : ℝ) / 4))) +
          t * (L * (t ^ (3 / 2 : ℝ))⁻¹ + Ca * t ^ (-(7 / 4 : ℝ)))) := by
      set c₁ : ℝ := (1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1)
      set c₂ : ℝ := L * (t ^ (3 / 2 : ℝ))⁻¹ + Ca * t ^ (-(7 / 4 : ℝ))
      have hc_rhs : ContinuousOn (fun u => Cd * (c₁ * R u + c₂)) (Icc t (2 * t)) :=
        continuousOn_const.mul ((continuousOn_const.mul (hRc.mono hIsub)).add continuousOn_const)
      have h1 := intervalIntegral.integral_mono_on h2t (hgc.intervalIntegrable_of_Icc (μ := volume) h2t)
        (hc_rhs.intervalIntegrable_of_Icc (μ := volume) h2t) (fun u hu => (hg_eq u hu).trans_eq (by ring))
      have hInt1 : IntervalIntegrable (fun u => c₁ * R u) volume t (2 * t) :=
        (continuousOn_const.mul (hRc.mono hIsub)).intervalIntegrable_of_Icc (μ := volume) h2t
      have hrhs : ∫ u in t..(2 * t), Cd * (c₁ * R u + c₂) =
          Cd * (c₁ * (∫ u in t..(2 * t), R u) + t * c₂) := by
        rw [intervalIntegral.integral_const_mul Cd,
          intervalIntegral.integral_add hInt1 (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_const_mul c₁, intervalIntegral.integral_const]
        simp only [smul_eq_mul, show 2 * t - t = t by ring]
      rw [hrhs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
      have h2 := mul_le_mul_of_nonneg_left hRint_no_u (show 0 ≤ c₁ by have := hT.pos; positivity)
      linarith
    -- Simplify powers of `t` using `1 ≤ t`
    have hp_term1 : (t ^ (3 / 2 : ℝ)) ^ (L - 1) * (t * t ^ (-7 * (L : ℝ) / 4)) ≤ t ^ (-(1 / 2 : ℝ)) := by
      have e1 : t * t ^ (-7 * (L : ℝ) / 4) = t ^ (1 + (-7 * (L : ℝ) / 4)) := by rw [Real.rpow_add ht0, Real.rpow_one]
      rw [← Real.rpow_natCast (t ^ (3 / 2 : ℝ)), ← Real.rpow_mul ht0.le,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, e1, ← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hp_term2 : t * (t ^ (3 / 2 : ℝ))⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg ht0.le, show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add ht0, Real.rpow_one]
    have hp_term3 : t * t ^ (-(7 / 4 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) := by
      have e1 : t * t ^ (-(7 / 4 : ℝ)) = t ^ (1 + (-(7 / 4 : ℝ))) := by rw [Real.rpow_add ht0, Real.rpow_one]
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hfinal_int : ∫ u in t..(2 * t), g u ≤ M_step * t ^ (-(1 / 2 : ℝ)) := by
      refine hbound_g.trans ?_
      rw [hMstep]
      have h1 : (1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * (2 * t * (K₁ * t ^ (-7 * (L : ℝ) / 4))) =
          (2 * K₁ / (L * η₀ * s₂)) * ((t ^ (3 / 2 : ℝ)) ^ (L - 1) * (t * t ^ (-7 * (L : ℝ) / 4))) := by ring
      have h2 : (1 / (L * η₀ * s₂)) * (t ^ (3 / 2 : ℝ)) ^ (L - 1) * (2 * t * (K₁ * t ^ (-7 * (L : ℝ) / 4))) ≤
          (2 * K₁ / (L * η₀ * s₂)) * t ^ (-(1 / 2 : ℝ)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left hp_term1 (by have := hT.pos; positivity)
      have h3 : t * (L * (t ^ (3 / 2 : ℝ))⁻¹ + Ca * t ^ (-(7 / 4 : ℝ))) =
          L * (t * (t ^ (3 / 2 : ℝ))⁻¹) + Ca * (t * t ^ (-(7 / 4 : ℝ))) := by ring
      rw [h3, hp_term2]
      have h4 : L * t ^ (-(1 / 2 : ℝ)) + Ca * (t * t ^ (-(7 / 4 : ℝ))) ≤ (L + Ca) * t ^ (-(1 / 2 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hp_term3 hCa.le
        linarith
      have h5 : (2 * K₁ / (L * η₀ * s₂)) * t ^ (-(1 / 2 : ℝ)) + (L + Ca) * t ^ (-(1 / 2 : ℝ)) =
          ((2 * K₁ / (L * η₀ * s₂) + L) + Ca) * t ^ (-(1 / 2 : ℝ)) := by ring
      calc _ ≤ Cd * ((2 * K₁ / (L * η₀ * s₂)) * t ^ (-(1 / 2 : ℝ)) + (L + Ca) * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hCd.le
        _ = _ := by rw [h5]; ring
    linarith
  -- Sum dyadic steps to get a uniform upper bound on `dsize u₂ v₂ W` for `s ≥ T`
  set r2 : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hr2def
  have hr2_pos : 0 < r2 := Real.rpow_pos_of_pos two_pos _
  have hr2_lt : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hgeom : ∀ n : ℕ, dsize u₂ v₂ W (2 ^ n * T) ≤ dsize u₂ v₂ W T + M_step * T ^ (-(1 / 2 : ℝ)) * ((1 - r2 ^ n) / (1 - r2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2n : T ≤ 2 ^ n * T := le_mul_of_one_le_left hT_pos.le (one_le_pow₀ one_le_two)
      have hnext := hstep (2 ^ n * T) h2n (2 ^ (n + 1) * T) ⟨by rw [pow_succ']; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n, hT_pos],
        by rw [pow_succ']; linarith⟩
      have hpow_eq : (2 ^ n * T) ^ (-(1 / 2 : ℝ)) = r2 ^ n * T ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg zero_le_two n) hT_pos.le, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
          hr2def, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 2; ring
      have hgeom_step : (1 - r2 ^ n) / (1 - r2) + r2 ^ n = (1 - r2 ^ (n + 1)) / (1 - r2) := by
        have : 1 - r2 ≠ 0 := by linarith
        field_simp [this]; ring
      rw [hpow_eq] at hnext
      have hcomb : M_step * T ^ (-(1 / 2 : ℝ)) * ((1 - r2 ^ n) / (1 - r2)) + M_step * (r2 ^ n * T ^ (-(1 / 2 : ℝ))) =
          M_step * T ^ (-(1 / 2 : ℝ)) * ((1 - r2 ^ (n + 1)) / (1 - r2)) := by
        rw [← hgeom_step]; ring
      linarith
  set B_final : ℝ := dsize u₂ v₂ W T + M_step * T ^ (-(1 / 2 : ℝ)) * (1 / (1 - r2) + 1)
  refine IsBigO.of_bound B_final ?_
  filter_upwards [eventually_ge_atTop T] with s hs
  obtain ⟨n, hn1, hn2⟩ := exists_dyadic hT_pos hs
  have h2n : T ≤ 2 ^ n * T := le_mul_of_one_le_left hT_pos.le (one_le_pow₀ one_le_two)
  have h1 := hgeom n
  have h2 := hstep (2 ^ n * T) h2n s ⟨hn1, by rw [pow_succ'] at hn2; linarith⟩
  have h3 : (2 ^ n * T) ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hT_pos h2n (by norm_num)
  have h4 : (1 - r2 ^ n) / (1 - r2) ≤ 1 / (1 - r2) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr2_pos.le n]) (by linarith)
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_dsize s)), norm_one, mul_one]
  have h5 : M_step * (2 ^ n * T) ^ (-(1 / 2 : ℝ)) ≤ M_step * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 hMstep_nn
  have h6 : M_step * T ^ (-(1 / 2 : ℝ)) * ((1 - r2 ^ n) / (1 - r2)) ≤ M_step * T ^ (-(1 / 2 : ℝ)) * (1 / (1 - r2)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

end CriticalEnd

end SchattenSteepestFlowDeepLinearNetworksEscapes
