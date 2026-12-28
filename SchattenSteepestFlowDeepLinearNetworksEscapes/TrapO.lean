/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapStatic

/-!
# Errors that are small compared with a weight, and derivatives of families of matrices

For a family of matrices that depends on the time, `Lo Θ f` says that the Frobenius norm of `f t` is `o(Θ t)`,
and `Bo Θ f` that it is `O(Θ t)`, as `t → ∞`. `MD f f' t` says that every entry of `f` has the matching entry of
`f'` as derivative at `t`. These are the rules of calculation behind the error terms of Lemma 7.3 of the written
proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

section Calculus
variable {m n k : ℕ} {Θ : ℝ → ℝ}

/-- The Frobenius norm of `f t` is `o(Θ t)` as `t → ∞`. -/
def Lo (Θ : ℝ → ℝ) (f : ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop := (fun t => nF (f t)) =o[atTop] Θ

/-- The Frobenius norm of `f t` is `O(Θ t)` as `t → ∞`. -/
def Bo (Θ : ℝ → ℝ) (f : ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop := (fun t => nF (f t)) =O[atTop] Θ

/-- The constant weight. -/
abbrev One : ℝ → ℝ := fun _ => 1

variable {f g : ℝ → Matrix (Fin m) (Fin n) ℝ} {c d : ℝ → ℝ}

theorem abs_nF (A : Matrix (Fin m) (Fin n) ℝ) : ‖nF A‖ = nF A := Real.norm_of_nonneg (nF_nonneg A)

theorem Lo.bo (hf : Lo Θ f) : Bo Θ f := hf.isBigO

theorem lo_of_le (hg : Lo Θ g) (h : ∀ᶠ t in atTop, nF (f t) ≤ nF (g t)) : Lo Θ f :=
  (IsBigO.of_bound 1 (h.mono fun t ht => by rwa [abs_nF, abs_nF, one_mul])).trans_isLittleO hg

theorem bo_of_le (hg : Bo Θ g) (h : ∀ᶠ t in atTop, nF (f t) ≤ nF (g t)) : Bo Θ f :=
  (IsBigO.of_bound 1 (h.mono fun t ht => by rwa [abs_nF, abs_nF, one_mul])).trans hg

theorem Lo.congr (hf : Lo Θ f) (h : ∀ᶠ t in atTop, f t = g t) : Lo Θ g := lo_of_le hf (h.mono fun t ht => by rw [ht])
theorem Bo.congr (hf : Bo Θ f) (h : ∀ᶠ t in atTop, f t = g t) : Bo Θ g := bo_of_le hf (h.mono fun t ht => by rw [ht])

theorem Lo.add (hf : Lo Θ f) (hg : Lo Θ g) : Lo Θ (fun t => f t + g t) :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [abs_nF, one_mul, Real.norm_of_nonneg (add_nonneg (nF_nonneg _) (nF_nonneg _))]; exact nF_add _ _)).trans_isLittleO (IsLittleO.add hf hg)

theorem Lo.sub (hf : Lo Θ f) (hg : Lo Θ g) : Lo Θ (fun t => f t - g t) :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [abs_nF, one_mul, Real.norm_of_nonneg (add_nonneg (nF_nonneg _) (nF_nonneg _))]; exact nF_sub _ _)).trans_isLittleO (IsLittleO.add hf hg)

theorem Bo.add (hf : Bo Θ f) (hg : Bo Θ g) : Bo Θ (fun t => f t + g t) :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [abs_nF, one_mul, Real.norm_of_nonneg (add_nonneg (nF_nonneg _) (nF_nonneg _))]; exact nF_add _ _)).trans (IsBigO.add hf hg)

theorem Bo.sub (hf : Bo Θ f) (hg : Bo Θ g) : Bo Θ (fun t => f t - g t) :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [abs_nF, one_mul, Real.norm_of_nonneg (add_nonneg (nF_nonneg _) (nF_nonneg _))]; exact nF_sub _ _)).trans (IsBigO.add hf hg)

theorem Lo.neg (hf : Lo Θ f) : Lo Θ (fun t => -f t) := lo_of_le hf (Eventually.of_forall fun t => by rw [nF_neg])

theorem Lo.transpose (hf : Lo Θ f) : Lo Θ (fun t => (f t)ᵀ) := by
  have : (fun t => nF (f t)ᵀ) = fun t => nF (f t) := funext fun t => nF_transpose _
  rw [Lo, this]; exact hf
theorem Bo.transpose (hf : Bo Θ f) : Bo Θ (fun t => (f t)ᵀ) := by
  have : (fun t => nF (f t)ᵀ) = fun t => nF (f t) := funext fun t => nF_transpose _
  rw [Bo, this]; exact hf

theorem bo_const (A : Matrix (Fin m) (Fin n) ℝ) : Bo One (fun _ => A) := isBigO_const_const _ one_ne_zero _

theorem bo_unit (h : ∀ᶠ t in atTop, nF (f t) = 1) : Bo One f := IsBigO.of_bound 1 (h.mono fun t ht => by rw [ht]; simp)

/-! Products with a scalar. -/

theorem nF_smul_fun : (fun t => nF (c t • f t)) = fun t => |c t| * nF (f t) := funext fun t => nF_smul _ _

theorem Lo.smul (hf : Lo Θ f) (hc : c =O[atTop] One) : Lo Θ (fun t => c t • f t) := by
  rw [Lo, nF_smul_fun]; exact (hc.abs_left.mul_isLittleO hf).congr_right fun t => one_mul _
theorem Bo.smul (hf : Bo Θ f) (hc : c =O[atTop] One) : Bo Θ (fun t => c t • f t) := by
  rw [Bo, nF_smul_fun]; exact (hc.abs_left.mul hf).congr_right fun t => one_mul _
theorem Bo.smul_lo (hf : Bo Θ f) (hc : c =o[atTop] One) : Lo Θ (fun t => c t • f t) := by
  rw [Lo, nF_smul_fun]; exact (hc.abs_left.mul_isBigO hf).congr_right fun t => one_mul _
theorem Lo.smul_wt (hf : Lo One f) (hc : c =O[atTop] Θ) : Lo Θ (fun t => c t • f t) := by
  rw [Lo, nF_smul_fun]; exact (hc.abs_left.mul_isLittleO hf).congr_right fun t => mul_one _
theorem Bo.smul_wt (hf : Bo One f) (hc : c =O[atTop] Θ) : Bo Θ (fun t => c t • f t) := by
  rw [Bo, nF_smul_fun]; exact (hc.abs_left.mul hf).congr_right fun t => mul_one _
theorem Bo.smul_wt_lo (hf : Bo One f) (hc : c =o[atTop] Θ) : Lo Θ (fun t => c t • f t) := by
  rw [Lo, nF_smul_fun]; exact (hc.abs_left.mul_isBigO hf).congr_right fun t => mul_one _

/-! Products of matrices. -/

variable {F : ℝ → Matrix (Fin k) (Fin m) ℝ}

theorem mul_bound (F : ℝ → Matrix (Fin k) (Fin m) ℝ) (f : ℝ → Matrix (Fin m) (Fin n) ℝ) :
    (fun t => nF (F t * f t)) =O[atTop] fun t => nF (F t) * nF (f t) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [abs_nF, one_mul, Real.norm_of_nonneg (mul_nonneg (nF_nonneg _) (nF_nonneg _))]; exact nF_mul _ _)

theorem Bo.mul_lo (hF : Bo One F) (hf : Lo Θ f) : Lo Θ (fun t => F t * f t) :=
  (mul_bound F f).trans_isLittleO ((IsBigO.mul_isLittleO hF hf).congr_right fun t => one_mul _)
theorem Lo.mul_bo (hF : Lo One F) (hf : Bo Θ f) : Lo Θ (fun t => F t * f t) :=
  (mul_bound F f).trans_isLittleO ((IsLittleO.mul_isBigO hF hf).congr_right fun t => one_mul _)
theorem Bo.mul_bo (hF : Bo One F) (hf : Bo Θ f) : Bo Θ (fun t => F t * f t) :=
  (mul_bound F f).trans ((IsBigO.mul hF hf).congr_right fun t => one_mul _)

/-! Inner products. -/

theorem frob_bound (f g : ℝ → Matrix (Fin m) (Fin n) ℝ) : (fun t => frob (f t) (g t)) =O[atTop] fun t => nF (f t) * nF (g t) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun t => by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (nF_nonneg _) (nF_nonneg _))]; exact abs_frob_le _ _)

theorem Bo.frob_lo (hf : Bo One f) (hg : Lo Θ g) : (fun t => frob (f t) (g t)) =o[atTop] Θ :=
  (frob_bound f g).trans_isLittleO ((IsBigO.mul_isLittleO hf hg).congr_right fun t => one_mul _)
theorem Lo.frob_bo (hf : Lo One f) (hg : Bo Θ g) : (fun t => frob (f t) (g t)) =o[atTop] Θ :=
  (frob_bound f g).trans_isLittleO ((IsLittleO.mul_isBigO hf hg).congr_right fun t => one_mul _)
theorem Bo.frob_bo (hf : Bo One f) (hg : Bo Θ g) : (fun t => frob (f t) (g t)) =O[atTop] Θ :=
  (frob_bound f g).trans ((IsBigO.mul hf hg).congr_right fun t => one_mul _)

theorem near_one_isBigO (hc : (fun t => c t - 1) =o[atTop] One) : c =O[atTop] One := by
  have := hc.isBigO.add (isBigO_refl One atTop)
  exact this.congr_left fun t => by simp

theorem near_one_inv (hc : (fun t => c t - 1) =o[atTop] One) : (fun t => (c t)⁻¹ - 1) =o[atTop] One := by
  rw [isLittleO_one_iff] at hc ⊢
  have h1 : Tendsto c atTop (𝓝 1) := by simpa using hc.add_const 1
  simpa using (h1.inv₀ one_ne_zero).sub_const 1

theorem near_one_mul (hc : (fun t => c t - 1) =o[atTop] One) (hd : (fun t => d t - 1) =o[atTop] One) :
    (fun t => c t * d t - 1) =o[atTop] One := by
  rw [isLittleO_one_iff] at hc hd ⊢
  have h1 : Tendsto c atTop (𝓝 1) := by simpa using hc.add_const 1
  have h2 : Tendsto d atTop (𝓝 1) := by simpa using hd.add_const 1
  simpa using (h1.mul h2).sub_const 1

end Calculus

section Derivatives
variable {m n k : ℕ}

/-- Every entry of `f` has the matching entry of `f'` as derivative at `t`. -/
def MD (f : ℝ → Matrix (Fin m) (Fin n) ℝ) (f' : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun τ => f τ i j) (f' i j) t

variable {f g : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' g' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}

theorem MD.congr (hf : MD f f' t) (h : ∀ᶠ s in 𝓝 t, g s = f s) : MD g f' t := fun i j =>
  (hf i j).congr_of_eventuallyEq (h.mono fun s hs => by simp only [hs])

theorem MD.transpose (hf : MD f f' t) : MD (fun τ => (f τ)ᵀ) f'ᵀ t := fun i j => hf j i

theorem MD.sub (hf : MD f f' t) (hg : MD g g' t) : MD (fun τ => f τ - g τ) (f' - g') t := fun i j => (hf i j).sub (hg i j)

theorem md_const (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) : MD (fun _ => A) 0 t := fun i j => hasDerivAt_const _ _

theorem MD.smul {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' t) (hf : MD f f' t) : MD (fun τ => c τ • f τ) (c' • f t + c t • f') t :=
  fun i j => hc.mul (hf i j)

theorem MD.mul {F : ℝ → Matrix (Fin k) (Fin m) ℝ} {F' : Matrix (Fin k) (Fin m) ℝ} (hF : MD F F' t) (hf : MD f f' t) :
    MD (fun τ => F τ * f τ) (F' * f t + F t * f') t := fun i j => by
  have h1 : HasDerivAt (fun τ => ∑ a, F τ i a * f τ a j) (∑ a, (F' i a * f t a j + F t i a * f' a j)) t :=
    HasDerivAt.fun_sum fun a _ => (hF i a).mul (hf a j)
  rw [Finset.sum_add_distrib] at h1
  exact h1

protected theorem MD.frob (hf : MD f f' t) (hg : MD g g' t) : HasDerivAt (fun τ => frob (f τ) (g τ)) (frob f' (g t) + frob (f t) g') t := by
  have h1 : HasDerivAt (fun τ => ∑ i, ∑ j, f τ i j * g τ i j) (∑ i, ∑ j, (f' i j * g t i j + f t i j * g' i j)) t :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hf a b).mul (hg a b)
  simp only [Finset.sum_add_distrib] at h1
  simp only [frob_eq_sum]
  exact h1

protected theorem MD.nF (hf : MD f f' t) (h0 : f t ≠ 0) : HasDerivAt (fun τ => nF (f τ)) (frob (f t) f' / nF (f t)) t := by
  have h1 := (hf.frob hf).sqrt (by rw [← nF_sq]; exact (pow_pos (nF_pos h0) 2).ne')
  refine h1.congr_deriv ?_
  rw [frob_comm f' (f t), ← two_mul]
  exact mul_div_mul_left _ _ two_ne_zero

protected theorem MD.nrm {f : ℝ → Col n} {f' : Col n} (hf : MD f f' t) (h0 : f t ≠ 0) :
    MD (fun τ => nrm (f τ)) ((nF (f t))⁻¹ • (f' - frob (nrm (f t)) f' • nrm (f t))) t := by
  have h1 := MD.smul ((hf.nF h0).inv (nF_pos h0).ne') hf
  have h2 : (-(frob (f t) f' / nF (f t)) / nF (f t) ^ 2) • f t + (nF (f t))⁻¹ • f' =
      (nF (f t))⁻¹ • (f' - frob (nrm (f t)) f' • nrm (f t)) := by
    rw [nrm, frob_smul_left, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
    congr 2
    have := (nF_pos h0).ne'
    field_simp
  rw [← h2]
  exact h1

end Derivatives

theorem eventually_nhds_of_atTop {P : ℝ → Prop} (hP : ∀ᶠ t in atTop, P t) : ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, P s := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_gt_atTop T] with t ht
  filter_upwards [lt_mem_nhds ht] with s hs using hT s hs.le

/-- One step of the recursion for the unit columns (Lemma 7.3): `N` is the direction of the image of the unit
column `U` under the layer `Wm`, `B` is the column to compare it with, and `E` carries the coupling at the end of
the chain. -/
theorem trap_step {m n : ℕ} {Θ : ℝ → ℝ} (hΘ : Θ =o[atTop] One) {A Wm J : ℝ → Matrix (Fin m) (Fin n) ℝ} {U v : ℝ → Col n} {B E : ℝ → Col m} {μ κ : ℝ → ℝ}
    (hW : ∀ᶠ t in atTop, Wm t = t • A t) (hWd : ∀ᶠ t in atTop, MD Wm (J t) t) (hU : ∀ᶠ t in atTop, nF (U t) = 1)
    (hUd : ∀ᶠ t in atTop, MD U (t⁻¹ • v t) t) (hUv : ∀ᶠ t in atTop, frob (U t) (v t) = 0) (hv : Bo Θ v)
    (hA : Lo One fun t => A t - B t * (U t)ᵀ) (hB : ∀ᶠ t in atTop, nF (B t) = 1) (hμ : (fun t => μ t - 1) =o[atTop] One)
    (hκ : κ =O[atTop] Θ) (hE : Bo One E) (hJ : Lo Θ fun t => J t * U t - μ t • B t - κ t • E t)
    (hν : (fun t => nF (A t * U t) - 1) =o[atTop] One) (hBN : Lo One fun t => B t - nrm (A t * U t)) :
    ∃ w : ℝ → Col m, (∀ᶠ t in atTop, MD (fun τ => nrm (A τ * U τ)) (t⁻¹ • w t) t) ∧ (∀ᶠ t in atTop, frob (nrm (A t * U t)) (w t) = 0) ∧
      ((Lo Θ fun t => κ t • E t) → (Bo Θ fun t => B t - nrm (A t * U t)) → Lo Θ fun t => w t - (B t - nrm (A t * U t))) ∧
      ∀ e : Col m, (∀ᶠ t in atTop, frob e (B t) = 0) → (∀ᶠ t in atTop, frob e (E t) = 1) → (fun t => frob e (nrm (A t * U t))) =O[atTop] Θ →
        (fun t => frob e (w t) - (κ t - frob e (nrm (A t * U t)))) =o[atTop] Θ := by
  set N : ℝ → Col m := fun t => nrm (A t * U t) with hNdef
  set q : ℝ → Col m := fun t => J t * U t + A t * v t with hq
  have hpos : ∀ᶠ t in atTop, 1 / 2 < nF (A t * U t) := by
    have := (isLittleO_one_iff ℝ).1 hν
    filter_upwards [(tendsto_order.1 this).1 (-(1 / 2)) (by norm_num)] with t ht; linarith
  have hne : ∀ᶠ t in atTop, A t * U t ≠ 0 := hpos.mono fun t ht h0 => by rw [h0, nF_zero] at ht; linarith
  have hN1 : ∀ᶠ t in atTop, nF (N t) = 1 := hne.mono fun t ht => nF_nrm ht
  have hNb : Bo One N := bo_unit hN1
  have hBb : Bo One B := bo_unit hB
  have hνi := near_one_inv hν
  have hq1 : Lo Θ fun t => q t - μ t • B t - κ t • E t := by
    have h1 : Lo Θ fun t => (A t - B t * (U t)ᵀ) * v t := hA.mul_bo hv
    refine (hJ.add h1).congr ?_
    filter_upwards [hUv] with t ht
    simp only [hq, Matrix.sub_mul, outer_mul, ht, zero_smul, sub_zero]; module
  refine ⟨fun t => (nF (A t * U t))⁻¹ • (q t - frob (N t) (q t) • N t), ?_, ?_, fun hκE hBNb => ?_, fun e heB heE hNe => ?_⟩
  · filter_upwards [hWd, hUd, eventually_nhds_of_atTop hW, eventually_nhds_of_atTop (eventually_gt_atTop 0), hne, eventually_gt_atTop (0 : ℝ)]
      with t h1 h2 h3 h4 h5 h6
    have h7 := h3.self_of_nhds
    have h8 := MD.mul h1 h2
    have h9 : Wm t * U t ≠ 0 := by rw [h7, Matrix.smul_mul]; exact smul_ne_zero h6.ne' h5
    have h10 := MD.nrm h8 h9
    have h11 : J t * U t + Wm t * t⁻¹ • v t = q t := by
      rw [h7, hq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h6.ne', one_smul]
    rw [h11, h7, Matrix.smul_mul, nrm_smul h6, nF_smul, abs_of_pos h6, mul_inv, mul_smul] at h10
    exact h10.congr (by
      filter_upwards [h3, h4] with s h12 h13
      simp only [hNdef, h12, Matrix.smul_mul, nrm_smul h13])
  · filter_upwards [hN1] with t ht
    rw [frob_smul_right, frob_sub_right, frob_smul_right, frob_self_one ht, mul_one, sub_self, mul_zero]
  · have h1 : Lo Θ fun t => q t - μ t • B t := (hq1.add hκE).congr (Eventually.of_forall fun t => by abel)
    have h2 : Lo Θ fun t => frob (N t) (q t - μ t • B t) • N t := hNb.smul_wt_lo (hNb.frob_lo h1)
    have h3 : (fun t => 1 - frob (N t) (B t)) =o[atTop] Θ := by
      refine ((hBN.frob_bo hBNb).const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
      filter_upwards [hN1, hB] with t h4 h5
      have h4' := frob_self_one h4
      have h5' := frob_self_one h5
      simp only [hNdef] at h4' ⊢
      simp only [frob_sub_left, frob_sub_right, h4', h5', frob_comm (B t) (nrm (A t * U t))]
      ring
    have h4 : Lo Θ fun t => (μ t * (1 - frob (N t) (B t))) • N t := by
      refine hNb.smul_wt_lo ?_
      exact ((near_one_isBigO hμ).mul_isLittleO h3).congr_right fun t => one_mul _
    have h5 : Lo Θ fun t => (nF (A t * U t))⁻¹ • ((q t - μ t • B t) - frob (N t) (q t - μ t • B t) • N t + (μ t * (1 - frob (N t) (B t))) • N t) :=
      ((h1.sub h2).add h4).smul (near_one_isBigO hνi)
    have h6 : Lo Θ fun t => ((nF (A t * U t))⁻¹ * μ t - 1) • (B t - N t) := hBNb.smul_lo (near_one_mul hνi hμ)
    refine (h5.add h6).congr (Eventually.of_forall fun t => ?_)
    simp only [frob_sub_right, frob_smul_right]
    module
  · have h0 : Lo One fun t => q t - μ t • B t - κ t • E t := (hq1 : _ =o[atTop] Θ).trans hΘ
    have hκ1 : κ =o[atTop] One := hκ.trans_isLittleO hΘ
    have h1 : Lo One fun t => q t - B t := by
      refine ((h0.add (hE.smul_lo hκ1)).add (hBb.smul_lo hμ)).congr (Eventually.of_forall fun t => ?_)
      module
    have h2 : (fun t => frob (N t) (q t) - 1) =o[atTop] One := by
      have h3 := (hNb.frob_lo h1).add (hNb.frob_lo hBN)
      refine h3.congr' ?_ EventuallyEq.rfl
      filter_upwards [hN1] with t h4
      have h4' := frob_self_one h4
      simp only [hNdef] at h4' ⊢
      rw [frob_sub_right, frob_sub_right, h4']; ring
    have h3 : (fun t => frob e (q t) - κ t) =o[atTop] Θ := by
      refine ((bo_const e).frob_lo hq1).congr' ?_ EventuallyEq.rfl
      filter_upwards [heB, heE] with t h4 h5
      rw [frob_sub_right, frob_sub_right, frob_smul_right, frob_smul_right, h4, h5]; ring
    have h4 : (fun t => (nF (A t * U t))⁻¹ * (frob e (q t) - κ t)) =o[atTop] Θ :=
      ((near_one_isBigO hνi).mul_isLittleO h3).congr_right fun t => one_mul _
    have h5 : (fun t => ((nF (A t * U t))⁻¹ - 1) * κ t) =o[atTop] Θ := (hνi.mul_isBigO hκ).congr_right fun t => one_mul _
    have h6 : (fun t => ((nF (A t * U t))⁻¹ * frob (N t) (q t) - 1) * frob e (N t)) =o[atTop] Θ :=
      ((near_one_mul hνi h2).mul_isBigO hNe).congr_right fun t => one_mul _
    refine ((h4.add h5).sub h6).congr_left fun t => ?_
    simp only [hNdef, frob_smul_right, frob_sub_right]
    ring

end SchattenSteepestFlowDeepLinearNetworksEscapes
