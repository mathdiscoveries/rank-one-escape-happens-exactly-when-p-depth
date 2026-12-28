/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapO

/-!
# The steepest direction along a solution that aligns with the second singular value

Assume `L ≥ 2`, finite `p > 1`, and `PairTarget` (`M = s₁ u₁ v₁ᵀ + s₂ u₂ v₂ᵀ` with `s₁ > s₂ > 0`
and orthonormal pairs of columns `(u₁, u₂)` and `(v₁, v₂)`). `Z t` is a family of weights that is
`Trapped`, i.e., eventually `Near` to the critical weights of the second singular value for every
tolerance `ε > 0`. The unit columns `uh j` and `bh j` point along `W_j ⋯ W_1 v₂` and
`(W_L ⋯ W_{j+1})ᵀ u₂`. In place of `theta` in the written proof, `ang` sums the absolute endpoint
projections `|⟨u₁, uh L⟩|` and `|⟨v₁, bh 0⟩|` together with the hidden differences `nF (bh j - uh j)`.
The images of `uh` under the steepest direction and of `bh` under its transpose are estimated up to
`o(ang)` (`sdir_uh`, `sdir_bh`); this takes the place of Lemma 7.2 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ} {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)}
  {p : ℝ≥0} {Z : ℝ → Layers h}

/-- The unit column in the direction of `W_j ⋯ W_1 v`. -/
def uh (v : Col (h 0)) (Z : ℝ → Layers h) (j : Fin (L + 1)) (t : ℝ) : Col (h j) := nrm (fw v (Z t) j)

/-- The unit column in the direction of `(W_L ⋯ W_{j+1})ᵀ u`. -/
def bh (u : Col (h (Fin.last L))) (Z : ℝ → Layers h) (j : Fin (L + 1)) (t : ℝ) : Col (h j) := nrm (bw u (Z t) j)

/-- The sum of the angles at the hidden layers and of the two angles at the ends. -/
def ang (u₁ u₂ : Col (h (Fin.last L))) (v₁ v₂ : Col (h 0)) (Z : ℝ → Layers h) (t : ℝ) : ℝ :=
  |frob u₁ (uh v₂ Z (Fin.last L) t)| + |frob v₁ (bh u₂ Z 0 t)| +
    ∑ j, if j ≠ 0 ∧ j ≠ Fin.last L then nF (bh u₂ Z j t - uh v₂ Z j t) else 0

/-- The family is eventually near the critical weights, for every tolerance. -/
def Trapped (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (s₂ : ℝ) (u₁ u₂ : Col (h (Fin.last L))) (v₁ v₂ : Col (h 0)) (Z : ℝ → Layers h) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, Near p M s₂ u₁ u₂ v₁ v₂ ε (Z t)

theorem lo_one_of {f : ℝ → ℝ} (h : ∀ ε > 0, ∀ᶠ t in atTop, |f t| ≤ ε) : f =o[atTop] One :=
  isLittleO_iff.2 fun ε hε => (h ε hε).mono fun t ht => by simpa using ht

theorem sum_part_nonneg (t : ℝ) : 0 ≤ ∑ j : Fin (L + 1), if j ≠ 0 ∧ j ≠ Fin.last L then nF (bh u₂ Z j t - uh v₂ Z j t) else 0 :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [nF_nonneg _, le_rfl]

theorem ang_nonneg (t : ℝ) : 0 ≤ ang u₁ u₂ v₁ v₂ Z t := by
  have := sum_part_nonneg (u₂ := u₂) (v₂ := v₂) (Z := Z) t
  have := abs_nonneg (frob u₁ (uh v₂ Z (Fin.last L) t))
  have := abs_nonneg (frob v₁ (bh u₂ Z 0 t))
  rw [ang]; linarith

theorem phi_bo : (fun t => frob u₁ (uh v₂ Z (Fin.last L) t)) =O[atTop] ang u₁ u₂ v₁ v₂ Z :=
  IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    have := sum_part_nonneg (u₂ := u₂) (v₂ := v₂) (Z := Z) t
    rw [one_mul, Real.norm_of_nonneg (ang_nonneg t), ang, Real.norm_eq_abs]
    linarith [abs_nonneg (frob v₁ (bh u₂ Z 0 t))])

theorem psi_bo : (fun t => frob v₁ (bh u₂ Z 0 t)) =O[atTop] ang u₁ u₂ v₁ v₂ Z :=
  IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    have := sum_part_nonneg (u₂ := u₂) (v₂ := v₂) (Z := Z) t
    rw [one_mul, Real.norm_of_nonneg (ang_nonneg t), ang, Real.norm_eq_abs]
    linarith [abs_nonneg (frob u₁ (uh v₂ Z (Fin.last L) t))])

theorem th_bo {j : Fin (L + 1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last L) : Bo (ang u₁ u₂ v₁ v₂ Z) fun t => bh u₂ Z j t - uh v₂ Z j t :=
  IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [one_mul, Real.norm_of_nonneg (ang_nonneg t), ang, abs_nF]
    have h2 := Finset.single_le_sum (f := fun j : Fin (L + 1) => if j ≠ 0 ∧ j ≠ Fin.last L then nF (bh u₂ Z j t - uh v₂ Z j t) else 0)
      (fun j _ => by split_ifs; exacts [nF_nonneg _, le_rfl]) (Finset.mem_univ j)
    rw [ite_eq_left ⟨h0, h1⟩] at h2
    linarith [abs_nonneg (frob u₁ (uh v₂ Z (Fin.last L) t)), abs_nonneg (frob v₁ (bh u₂ Z 0 t))])

section Limits
variable (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ Z)
include hZ

theorem trap_lay (l : Fin L) : Lo One fun t => lay (Z t) l - bh u₂ Z l.succ t * (uh v₂ Z l.castSucc t)ᵀ :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => by rw [abs_of_nonneg (nF_nonneg _)]; exact ht.lay l

theorem trap_fw2 (j : Fin (L + 1)) : (fun t => nF (fw v₂ (Z t) j) - 1) =o[atTop] One :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => ht.fw2 j

theorem trap_bw2 (j : Fin (L + 1)) : (fun t => nF (bw u₂ (Z t) j) - 1) =o[atTop] One :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => ht.bw2 j

theorem trap_fw1 {j : Fin (L + 1)} (hj : j ≠ 0) : Lo One fun t => fw v₁ (Z t) j :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => by rw [abs_of_nonneg (nF_nonneg _)]; exact ht.fw1 j hj

theorem trap_bw1 {j : Fin (L + 1)} (hj : j ≠ Fin.last L) : Lo One fun t => bw u₁ (Z t) j :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => by rw [abs_of_nonneg (nF_nonneg _)]; exact ht.bw1 j hj

theorem trap_th (j : Fin (L + 1)) : Lo One fun t => bh u₂ Z j t - uh v₂ Z j t :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => by rw [abs_of_nonneg (nF_nonneg _)]; exact ht.ang j

theorem trap_dfc (l : Fin L) : (fun t => defect p (grad M (Z t) l)) =o[atTop] One :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => by rw [abs_of_nonneg (defect_nonneg _ _)]; exact ht.dfc l

theorem trap_gn (l : Fin L) : (fun t => gain p (grad M (Z t) l) * s₂ - 1) =o[atTop] One :=
  lo_one_of fun ε hε => (hZ ε hε).mono fun t ht => ht.gn l

theorem trap_fw_ne (j : Fin (L + 1)) : ∀ᶠ t in atTop, fw v₂ (Z t) j ≠ 0 :=
  (hZ (1 / 2) (by norm_num)).mono fun t ht h0 => by
    have := ht.fw2 j; rw [h0, nF_zero] at this; norm_num at this

theorem trap_bw_ne (j : Fin (L + 1)) : ∀ᶠ t in atTop, bw u₂ (Z t) j ≠ 0 :=
  (hZ (1 / 2) (by norm_num)).mono fun t ht h0 => by
    have := ht.bw2 j; rw [h0, nF_zero] at this; norm_num at this

theorem uh_unit (j : Fin (L + 1)) : ∀ᶠ t in atTop, nF (uh v₂ Z j t) = 1 := (trap_fw_ne hZ j).mono fun t ht => nF_nrm ht
theorem bh_unit (j : Fin (L + 1)) : ∀ᶠ t in atTop, nF (bh u₂ Z j t) = 1 := (trap_bw_ne hZ j).mono fun t ht => nF_nrm ht

theorem frob_abs_le_nF {n : ℕ} {a b : Col n} (ha : nF a = 1) : |frob a b| ≤ nF b := (abs_frob_le a b).trans (by rw [ha, one_mul])

include hT

theorem uh_zero (t : ℝ) : uh v₂ Z 0 t = v₂ := by rw [uh, fw_zero, nrm_of_unit hT.v22]
theorem bh_last (t : ℝ) : bh u₂ Z (Fin.last L) t = u₂ := by rw [bh, bw_last, nrm_of_unit hT.u22]

theorem fw1_uh_zero {j : Fin (L + 1)} (hj : j = 0) (t : ℝ) : frob (fw v₁ (Z t) j) (uh v₂ Z j t) = 0 := by
  subst hj; rw [fw_zero, uh_zero hT hZ, hT.v12]

theorem bw1_bh_last {j : Fin (L + 1)} (hj : j = Fin.last L) (t : ℝ) : frob (bw u₁ (Z t) j) (bh u₂ Z j t) = 0 := by
  subst hj; rw [bw_last, bh_last hT hZ, hT.u12]

theorem ang_lo : ang u₁ u₂ v₁ v₂ Z =o[atTop] One := by
  have h1 : (fun t => frob u₁ (uh v₂ Z (Fin.last L) t)) =o[atTop] One := by
    refine ((bo_const u₁).frob_lo (trap_th hZ (Fin.last L))).neg_left.congr_left fun t => ?_
    rw [bh_last hT hZ, frob_sub_right, hT.u12]; ring
  have h2 : (fun t => frob v₁ (bh u₂ Z 0 t)) =o[atTop] One := by
    refine ((bo_const v₁).frob_lo (trap_th hZ 0)).congr_left fun t => ?_
    rw [uh_zero hT hZ, frob_sub_right, hT.v12]; ring
  refine (h1.abs_left.add h2.abs_left).add (IsLittleO.fun_sum fun j _ => ?_)
  by_cases hj : j ≠ 0 ∧ j ≠ Fin.last L
  · simp only [ite_eq_left hj]; exact trap_th hZ j
  · simp only [ite_eq_right hj]; exact isLittleO_zero _ _

theorem fw1_bo (j : Fin (L + 1)) : Bo One fun t => fw v₁ (Z t) j := by
  by_cases hj : j = 0
  · subst hj; exact (bo_const v₁).congr (Eventually.of_forall fun t => (fw_zero _ _).symm)
  · exact (trap_fw1 hZ hj).bo

theorem bw1_bo (j : Fin (L + 1)) : Bo One fun t => bw u₁ (Z t) j := by
  by_cases hj : j = Fin.last L
  · subst hj; exact (bo_const u₁).congr (Eventually.of_forall fun t => (bw_last _ _).symm)
  · exact (trap_bw1 hZ hj).bo

/-- The coupling with `bh` agrees with its input value up to `o(ang)`. -/
theorem fw1_bh (j : Fin (L + 1)) : (fun t => frob (fw v₁ (Z t) j) (bh u₂ Z j t) - frob v₁ (bh u₂ Z 0 t)) =o[atTop] ang u₁ u₂ v₁ v₂ Z := by
  have h1 := ((near_one_mul (trap_bw2 hZ 0) (near_one_inv (trap_bw2 hZ j))).mul_isBigO (psi_bo (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (Z := Z))).congr_right fun t => one_mul _
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [trap_bw_ne hZ 0, trap_bw_ne hZ j] with t h2 h3
  have h4 : frob (fw v₁ (Z t) j) (bw u₂ (Z t) j) = frob v₁ (bw u₂ (Z t) 0) := by
    rw [frob_comm, frob_bw_fw, ← frob_bw_fw u₂ v₁ (Z t) 0, fw_zero, frob_comm]
  have h5 := (nF_pos h2).ne'
  rw [bh, bh, nrm, nrm, frob_smul_right, frob_smul_right, h4]
  field_simp

theorem bw1_uh (j : Fin (L + 1)) : (fun t => frob (bw u₁ (Z t) j) (uh v₂ Z j t) - frob u₁ (uh v₂ Z (Fin.last L) t)) =o[atTop] ang u₁ u₂ v₁ v₂ Z := by
  have h1 := ((near_one_mul (trap_fw2 hZ (Fin.last L)) (near_one_inv (trap_fw2 hZ j))).mul_isBigO (phi_bo (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (Z := Z))).congr_right fun t => one_mul _
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [trap_fw_ne hZ (Fin.last L), trap_fw_ne hZ j] with t h2 h3
  have h4 : frob (bw u₁ (Z t) j) (fw v₂ (Z t) j) = frob u₁ (fw v₂ (Z t) (Fin.last L)) := by
    rw [frob_bw_fw, ← frob_bw_fw u₁ v₂ (Z t) (Fin.last L), bw_last]
  have h5 := (nF_pos h2).ne'
  rw [uh, uh, nrm, nrm, frob_smul_right, frob_smul_right, h4]
  field_simp

theorem fw1_uh {j : Fin (L + 1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last L) :
    (fun t => frob (fw v₁ (Z t) j) (uh v₂ Z j t) - frob v₁ (bh u₂ Z 0 t)) =o[atTop] ang u₁ u₂ v₁ v₂ Z :=
  ((fw1_bh hT hZ j).sub ((trap_fw1 hZ h0).frob_bo (th_bo h0 h1))).congr_left fun t => by rw [frob_sub_right]; ring

theorem bw1_bh {j : Fin (L + 1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last L) :
    (fun t => frob (bw u₁ (Z t) j) (bh u₂ Z j t) - frob u₁ (uh v₂ Z (Fin.last L) t)) =o[atTop] ang u₁ u₂ v₁ v₂ Z :=
  ((bw1_uh hT hZ j).add ((trap_bw1 hZ h1).frob_bo (th_bo h0 h1))).congr_left fun t => by rw [frob_sub_right]; ring

theorem fw1_uh_bo {j : Fin (L + 1)} (h1 : j ≠ Fin.last L) : (fun t => frob (fw v₁ (Z t) j) (uh v₂ Z j t)) =O[atTop] ang u₁ u₂ v₁ v₂ Z := by
  by_cases h0 : j = 0
  · subst h0
    refine (isBigO_zero _ _).congr_left fun t => ?_
    rw [fw_zero, uh_zero hT hZ, hT.v12]
  · exact ((fw1_uh hT hZ h0 h1).isBigO.add psi_bo).congr_left fun t => by ring

theorem bw1_bh_bo {j : Fin (L + 1)} (h0 : j ≠ 0) : (fun t => frob (bw u₁ (Z t) j) (bh u₂ Z j t)) =O[atTop] ang u₁ u₂ v₁ v₂ Z := by
  by_cases h1 : j = Fin.last L
  · subst h1
    refine (isBigO_zero _ _).congr_left fun t => ?_
    rw [bw_last, bh_last hT hZ, hT.u12]
  · exact ((bw1_bh hT hZ h0 h1).isBigO.add phi_bo).congr_left fun t => by ring

end Limits

/-- The singular value of the leading part of the gradient. -/
def lead (s₂ : ℝ) (u₂ : Col (h (Fin.last L))) (v₂ : Col (h 0)) (Z : ℝ → Layers h) (l : Fin L) (t : ℝ) : ℝ :=
  s₂ * (nF (bw u₂ (Z t) l.succ) * nF (fw v₂ (Z t) l.castSucc))

section Apply
variable (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂) (hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ Z)
include hT hZ

theorem grad_uh (l : Fin L) : ∀ᶠ t in atTop, grad M (Z t) l * uh v₂ Z l.castSucc t =
    lead s₂ u₂ v₂ Z l t • bh u₂ Z l.succ t + (s₁ * frob (fw v₁ (Z t) l.castSucc) (uh v₂ Z l.castSucc t)) • bw u₁ (Z t) l.succ := by
  filter_upwards [trap_fw_ne hZ l.castSucc, trap_bw_ne hZ l.succ] with t h1 h2
  have h3 : frob (fw v₂ (Z t) l.castSucc) (uh v₂ Z l.castSucc t) = nF (fw v₂ (Z t) l.castSucc) := by
    rw [uh, nrm, frob_smul_right, ← nF_sq, sq, ← mul_assoc, inv_mul_cancel₀ (nF_pos h1).ne', one_mul]
  rw [hT.grad_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, outer_mul, outer_mul, h3, lead, smul_smul, smul_smul]
  congr 1
  conv_lhs => rw [← smul_nrm h2]
  rw [smul_smul, bh]; congr 1; ring

theorem grad_bh (l : Fin L) : ∀ᶠ t in atTop, (grad M (Z t) l)ᵀ * bh u₂ Z l.succ t =
    lead s₂ u₂ v₂ Z l t • uh v₂ Z l.castSucc t + (s₁ * frob (bw u₁ (Z t) l.succ) (bh u₂ Z l.succ t)) • fw v₁ (Z t) l.castSucc := by
  filter_upwards [trap_fw_ne hZ l.castSucc, trap_bw_ne hZ l.succ] with t h1 h2
  have h3 : frob (bw u₂ (Z t) l.succ) (bh u₂ Z l.succ t) = nF (bw u₂ (Z t) l.succ) := by
    rw [bh, nrm, frob_smul_right, ← nF_sq, sq, ← mul_assoc, inv_mul_cancel₀ (nF_pos h2).ne', one_mul]
  rw [hT.grad_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, outer_mul, outer_mul, h3, lead,
    smul_smul, smul_smul]
  congr 1
  conv_lhs => rw [← smul_nrm h1]
  rw [smul_smul, uh]; congr 1; ring

theorem lead_near (l : Fin L) : (fun t => s₂⁻¹ * lead s₂ u₂ v₂ Z l t - 1) =o[atTop] One :=
  (near_one_mul (trap_bw2 hZ l.succ) (trap_fw2 hZ l.castSucc)).congr_left fun t => by
    rw [lead, ← mul_assoc s₂⁻¹, inv_mul_cancel₀ hT.pos.ne', one_mul]

theorem lead_pos (l : Fin L) : ∀ᶠ t in atTop, s₂ / 2 ≤ lead s₂ u₂ v₂ Z l t := by
  have h1 := (isLittleO_one_iff ℝ).1 (lead_near hT hZ l)
  filter_upwards [(tendsto_order.1 h1).1 (-(1 / 2)) (by norm_num)] with t ht
  have h2 : 1 / 2 < s₂⁻¹ * lead s₂ u₂ v₂ Z l t := by linarith
  rw [inv_mul_eq_div, lt_div_iff₀ hT.pos] at h2
  linarith

theorem sval_one_small (l : Fin L) {η : ℝ} (hη : 0 < η) : ∀ᶠ t in atTop, sval (grad M (Z t) l) 1 ≤ η := by
  have hs := hT.pos
  filter_upwards [hZ (min (s₂) (η / (2 * s₂))) (lt_min hs (by positivity))] with t ht
  have h1 := (ht.dfc l).trans (min_le_right _ _)
  have h2 := (abs_le.1 ((ht.top l).trans (min_le_left _ _))).2
  have h3 : ratio (grad M (Z t) l) ≤ η / (2 * s₂) := (le_max_right _ _).trans h1
  have h4 := sval_zero_pos (ht.ne l)
  rw [ratio, div_le_div_iff₀ h4 (by positivity)] at h3
  nlinarith [sval_nonneg (grad M (Z t) l) 1]

theorem resid_bo (l : Fin L) : (fun t => resid (grad M (Z t) l) (bh u₂ Z l.succ t) (uh v₂ Z l.castSucc t) (lead s₂ u₂ v₂ Z l t))
    =O[atTop] ang u₁ u₂ v₁ v₂ Z := by
  have h1 : Bo (ang u₁ u₂ v₁ v₂ Z) fun t => (s₁ * frob (fw v₁ (Z t) l.castSucc) (uh v₂ Z l.castSucc t)) • bw u₁ (Z t) l.succ :=
    (bw1_bo hT hZ _).smul_wt ((fw1_uh_bo hT hZ (Fin.castSucc_ne_last l)).const_mul_left s₁)
  have h2 : Bo (ang u₁ u₂ v₁ v₂ Z) fun t => (s₁ * frob (bw u₁ (Z t) l.succ) (bh u₂ Z l.succ t)) • fw v₁ (Z t) l.castSucc :=
    (fw1_bo hT hZ _).smul_wt ((bw1_bh_bo hT hZ (Fin.succ_ne_zero l)).const_mul_left s₁)
  refine IsBigO.trans ?_ ((IsBigO.add h1 h2).const_mul_left (2 / s₂))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [grad_uh hT hZ l, grad_bh hT hZ l, lead_pos hT hZ l] with t h3 h4 h5
  have hs := hT.pos
  have h6 : 0 < lead s₂ u₂ v₂ Z l t := by linarith
  have h7 := add_nonneg (nF_nonneg ((s₁ * frob (fw v₁ (Z t) l.castSucc) (uh v₂ Z l.castSucc t)) • bw u₁ (Z t) l.succ))
    (nF_nonneg ((s₁ * frob (bw u₁ (Z t) l.succ) (bh u₂ Z l.succ t)) • fw v₁ (Z t) l.castSucc))
  rw [one_mul, Real.norm_of_nonneg (resid_nonneg h6), Real.norm_of_nonneg (by positivity), resid, h3, h4, add_sub_cancel_left, add_sub_cancel_left,
    div_le_iff₀ h6]
  calc _ = 2 / s₂ * (nF ((s₁ * frob (fw v₁ (Z t) l.castSucc) (uh v₂ Z l.castSucc t)) • bw u₁ (Z t) l.succ) +
      nF ((s₁ * frob (bw u₁ (Z t) l.succ) (bh u₂ Z l.succ t)) • fw v₁ (Z t) l.castSucc)) * (s₂ / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The factor of the leading part of the steepest direction. -/
theorem gain_lead (l : Fin L) : (fun t => gain p (grad M (Z t) l) * lead s₂ u₂ v₂ Z l t - 1) =o[atTop] One :=
  (near_one_mul (trap_gn hZ l) (lead_near hT hZ l)).congr_left fun t => by
    have := hT.pos.ne'; field_simp

theorem gain_first (l : Fin L) : (fun t => gain p (grad M (Z t) l) * s₁ - s₁ / s₂) =o[atTop] One :=
  ((trap_gn hZ l).const_mul_left (s₁ / s₂)).congr_left fun t => by
    have := hT.pos.ne'; field_simp

include hp

theorem sdir_uh (hL : 2 ≤ L) (l : Fin L) : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => sdir p (grad M (Z t) l) * uh v₂ Z l.castSucc t -
    (gain p (grad M (Z t) l) * lead s₂ u₂ v₂ Z l t) • bh u₂ Z l.succ t - (s₁ / s₂ * frob v₁ (bh u₂ Z 0 t)) • bw u₁ (Z t) l.succ := by
  have h1 : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => sdir p (grad M (Z t) l) * uh v₂ Z l.castSucc t - gain p (grad M (Z t) l) • (grad M (Z t) l * uh v₂ Z l.castSucc t) := by
    have h2 := (((trap_dfc hZ l).mul_isBigO (resid_bo hT hZ l)).const_mul_left (2 * (h l.castSucc : ℝ) ^ 3)).congr_right fun t => one_mul _
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h2
    filter_upwards [hZ 1 one_pos, lead_pos hT hZ l, sval_one_small hT hZ l (show 0 < s₂ / 4 by linarith [hT.pos])] with t h3 h4 h5
    have hs := hT.pos
    have h6 : 0 < lead s₂ u₂ v₂ Z l t := by linarith
    rw [abs_nF, one_mul]
    exact (sdir_apply hp (h3.ne l) h6 (by linarith)).1.trans (le_abs_self _)
  have h2 : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => (gain p (grad M (Z t) l) * s₁ * frob (fw v₁ (Z t) l.castSucc) (uh v₂ Z l.castSucc t) - s₁ / s₂ * frob v₁ (bh u₂ Z 0 t)) •
      bw u₁ (Z t) l.succ := by
    by_cases hl : l.castSucc = 0
    · have h3 : l.succ ≠ Fin.last L := fun h4 => by
        have h5 := congrArg Fin.val hl
        have h6 := congrArg Fin.val h4
        simp at h5 h6; omega
      refine (trap_bw1 hZ h3).smul_wt (IsBigO.sub ?_ (psi_bo.const_mul_left _))
      refine (isBigO_zero _ _).congr_left fun t => ?_
      rw [fw1_uh_zero hT hZ hl, mul_zero]
    · refine (bw1_bo hT hZ _).smul_wt_lo ?_
      have h3 := ((gain_first hT hZ l).mul_isBigO (fw1_uh_bo hT hZ (Fin.castSucc_ne_last l))).congr_right fun t => one_mul _
      have h4 := (fw1_uh hT hZ hl (Fin.castSucc_ne_last l)).const_mul_left (s₁ / s₂)
      exact (h3.add h4).congr_left fun t => by ring
  refine (h1.add h2).congr ?_
  filter_upwards [grad_uh hT hZ l] with t ht
  rw [ht]; module

theorem sdir_bh (hL : 2 ≤ L) (l : Fin L) : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => (sdir p (grad M (Z t) l))ᵀ * bh u₂ Z l.succ t -
    (gain p (grad M (Z t) l) * lead s₂ u₂ v₂ Z l t) • uh v₂ Z l.castSucc t - (s₁ / s₂ * frob u₁ (uh v₂ Z (Fin.last L) t)) • fw v₁ (Z t) l.castSucc := by
  have h1 : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => (sdir p (grad M (Z t) l))ᵀ * bh u₂ Z l.succ t - gain p (grad M (Z t) l) • ((grad M (Z t) l)ᵀ * bh u₂ Z l.succ t) := by
    have h2 := (((trap_dfc hZ l).mul_isBigO (resid_bo hT hZ l)).const_mul_left (2 * (h l.castSucc : ℝ) ^ 3)).congr_right fun t => one_mul _
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h2
    filter_upwards [hZ 1 one_pos, lead_pos hT hZ l, sval_one_small hT hZ l (show 0 < s₂ / 4 by linarith [hT.pos])] with t h3 h4 h5
    have hs := hT.pos
    have h6 : 0 < lead s₂ u₂ v₂ Z l t := by linarith
    rw [abs_nF, one_mul]
    exact (sdir_apply hp (h3.ne l) h6 (by linarith)).2.trans (le_abs_self _)
  have h2 : Lo (ang u₁ u₂ v₁ v₂ Z) fun t => (gain p (grad M (Z t) l) * s₁ * frob (bw u₁ (Z t) l.succ) (bh u₂ Z l.succ t) - s₁ / s₂ * frob u₁ (uh v₂ Z (Fin.last L) t)) •
      fw v₁ (Z t) l.castSucc := by
    by_cases hl : l.succ = Fin.last L
    · have h3 : l.castSucc ≠ 0 := fun h4 => by
        have h5 := congrArg Fin.val hl
        have h6 := congrArg Fin.val h4
        simp at h5 h6; omega
      refine (trap_fw1 hZ h3).smul_wt (IsBigO.sub ?_ (phi_bo.const_mul_left _))
      refine (isBigO_zero _ _).congr_left fun t => ?_
      rw [bw1_bh_last hT hZ hl, mul_zero]
    · refine (fw1_bo hT hZ _).smul_wt_lo ?_
      have h3 := ((gain_first hT hZ l).mul_isBigO (bw1_bh_bo hT hZ (Fin.succ_ne_zero l))).congr_right fun t => one_mul _
      have h4 := (bw1_bh hT hZ (Fin.succ_ne_zero l) hl).const_mul_left (s₁ / s₂)
      exact (h3.add h4).congr_left fun t => by ring
  refine (h1.add h2).congr ?_
  filter_upwards [grad_bh hT hZ l] with t ht
  rw [ht]; module

/-- The steepest direction is close to the product of the two unit columns. -/
theorem sdir_outer (l : Fin L) : (fun t => nF (sdir p (grad M (Z t) l) - bh u₂ Z l.succ t * (uh v₂ Z l.castSucc t)ᵀ)) =O[atTop]
    fun t => ratio (grad M (Z t) l) ^ (1 / ((p : ℝ) - 1)) + ang u₁ u₂ v₁ v₂ Z t := by
  obtain ⟨C, hC, hb⟩ := (resid_bo hT hZ l).exists_nonneg
  refine IsBigO.of_bound (20 * ((h l.castSucc : ℝ) + 1) ^ 7 * (1 + C)) ?_
  filter_upwards [hZ 1 one_pos, lead_pos hT hZ l, sval_one_small hT hZ l (show 0 < s₂ / 4 by linarith [hT.pos]), hb.bound, uh_unit hZ l.castSucc,
    bh_unit hZ l.succ] with t h3 h4 h5 h6 h7 h8
  have hs := hT.pos
  have h9 : 0 < lead s₂ u₂ v₂ Z l t := by linarith
  have h10 := ang_nonneg (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) (Z := Z) t
  have h11 : 0 ≤ ratio (grad M (Z t) l) ^ (1 / ((p : ℝ) - 1)) := Real.rpow_nonneg (ratio_nonneg _) _
  rw [Real.norm_of_nonneg (resid_nonneg h9), Real.norm_of_nonneg h10] at h6
  rw [abs_nF, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine (sdir_near hp (h3.ne l) h9 (by linarith) h8 h7).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [mul_nonneg hC h11]

end Apply

end SchattenSteepestFlowDeepLinearNetworksEscapes
