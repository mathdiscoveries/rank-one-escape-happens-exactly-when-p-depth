/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Repel

/-!
# Repelling critical sets of a field with a symmetric structure

The quadratic form of the module on trapped pairs, built from the linearised velocity `T` and the second
derivative `S` of `⟨M, P⟩`. In a finite-dimensional real normed space equipped with a coercive symmetric
continuous bilinear form `I`, let `V` be strictly differentiable with derivative `T y` at each point `y`
of a compact fixed set `K` of `V`, and let `S` be continuous on `K`. Under the symmetry, coercivity, and
uniform spectral assumptions of `exists_repelling` (with `1 < μ < μ'` and `β > 0`), there is an `e > 0`
such that each `y ∈ K` admits a nonzero direction `X` with the following property: if two curves are
`TrappedFrom K V e t₀` for `t₀ > 0` and both scaled initial points are within `2 e` of `y`, then
`W' t₀ - W t₀` cannot be a nonzero multiple of `X`. This is the part of Lemma 5.2 of the written proof
that uses the spectrum.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuousOn_comb {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
    {f g : E → F} (hf : ContinuousOn f K) (hg : ContinuousOn g K) (μ : ℝ) (c : F) :
    ContinuousOn (fun y => f y - μ • g y - c) K := (hf.sub (hg.const_smul μ)).sub continuousOn_const

/-- **Repelling sets of a field with a symmetric structure.** `S y` and `T y` play the parts of the second
derivative of `⟨M, P⟩` and of the linearised velocity. The conclusion says that two trapped curves which start
near the same point `y` do not differ by a nonzero multiple of `X`. -/
theorem exists_repelling [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {V : E → E} {T S : E → E →L[ℝ] E}
    (hT : ∀ y ∈ K, HasStrictFDerivAt V (T y) y) (hV : ∀ y ∈ K, V y = y) (hSc : ContinuousOn S K)
    {I : E →L[ℝ] E →L[ℝ] ℝ} (hIs : ∀ a b, I a b = I b a) {c₀ : ℝ} (hc₀ : 0 < c₀) (hI0 : ∀ a, c₀ * ‖a‖ ^ 2 ≤ I a a)
    (hSs : ∀ y ∈ K, ∀ a b, I (S y a) b = I (S y b) a) (hP : ∀ y ∈ K, ∀ a b, I (S y a) (T y b) = I (S y b) (T y a))
    {c : ℝ} (hc : 0 < c) (hcP : ∀ y ∈ K, ∀ a, c * I (T y a) (T y a) ≤ I (S y a) (T y a))
    {μ μ' β : ℝ} (hμ : 1 < μ) (hμ' : μ < μ') (hβ : 0 < β) (hspec : ∀ y ∈ K, ∀ a, T y a = μ • a → a = 0)
    (hX : ∀ y ∈ K, ∃ (X : E) (l : ℝ), X ≠ 0 ∧ μ' ≤ l ∧ T y X = l • X ∧ β * I X X ≤ I (S y X) X) :
    ∃ e > (0 : ℝ), ∀ y ∈ K, ∃ X : E, X ≠ 0 ∧ ∀ t₀ > (0 : ℝ), ∀ W W' : ℝ → E, TrappedFrom K V e t₀ W →
      TrappedFrom K V e t₀ W' → ‖t₀⁻¹ • W t₀ - y‖ ≤ 2 * e → ‖t₀⁻¹ • W' t₀ - y‖ ≤ 2 * e →
        ∀ a : ℝ, W' t₀ - W t₀ = a • X → a = 0 := by
  have hIp : ∀ a, 0 ≤ I a a := fun a => (by positivity : (0 : ℝ) ≤ c₀ * ‖a‖ ^ 2).trans (hI0 a)
  have hTc : ContinuousOn T K := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨δ, hδ, -, h1⟩ := uniform_strict hK hT (half_pos hε)
    refine ⟨δ, hδ, fun a ha hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    exact (h1 a ha y hy hd.le).trans_lt (by linarith)
  -- the gap at `μ`
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > (0 : ℝ), ∀ y ∈ K, ∀ a, γ * I a a ≤ I (T y a - μ • a) (T y a - μ • a) := by
    have hcomp : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) := hK.prod (isCompact_sphere _ _)
    have hcont : ContinuousOn (fun q : E × E => ‖T q.1 q.2 - μ • q.2‖) (K ×ˢ Metric.sphere (0 : E) 1) :=
      (((hTc.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd).sub (continuousOn_snd.const_smul μ)).norm
    by_cases hne : (K ×ˢ Metric.sphere (0 : E) 1).Nonempty
    · obtain ⟨⟨y₀, a₀⟩, hq, hmin⟩ := hcomp.exists_isMinOn hne hcont
      have h1 : 0 < ‖T y₀ a₀ - μ • a₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro h2
        have h3 := hspec y₀ hq.1 a₀ h2
        have h4 : ‖a₀‖ = 1 := by simpa using hq.2
        rw [h3, norm_zero] at h4
        exact zero_ne_one h4
      set g := ‖T y₀ a₀ - μ • a₀‖ with hg
      refine ⟨c₀ * g ^ 2 / (‖I‖ + 1), by positivity, fun y hy a => ?_⟩
      have h5 : g * ‖a‖ ≤ ‖T y a - μ • a‖ := by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
        have h6 := hmin (show (y, ‖a‖⁻¹ • a) ∈ K ×ˢ Metric.sphere (0 : E) 1 from
          ⟨hy, by simp [norm_smul, ha0.ne']⟩)
        simp only [mem_ofPred_eq] at h6
        rw [map_smul, smul_comm μ, ← smul_sub, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ ha0] at h6
        linarith
      have h7 : I a a ≤ ‖I‖ * ‖a‖ ^ 2 := (le_abs_self _).trans ((I.le_opNorm₂ a a).trans (by rw [mul_assoc, sq]))
      calc c₀ * g ^ 2 / (‖I‖ + 1) * I a a ≤ c₀ * g ^ 2 / (‖I‖ + 1) * ((‖I‖ + 1) * ‖a‖ ^ 2) := by
            gcongr; exact h7.trans (by gcongr; linarith)
        _ = c₀ * (g * ‖a‖) ^ 2 := by have := norm_nonneg I; field_simp
        _ ≤ c₀ * ‖T y a - μ • a‖ ^ 2 := by gcongr
        _ ≤ _ := hI0 _
    · refine ⟨1, one_pos, fun y hy a => ?_⟩
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact absurd ⟨(y, ‖a‖⁻¹ • a), hy, by simp [norm_smul, ha]⟩ hne
  have hμ0 : 0 < μ := by linarith
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k > (0 : ℝ), k ≤ 2 * μ * (c * γ) ∧ k < μ * (μ' - μ) * β := by
    have h1 : 0 < μ * (μ' - μ) * β := by have : 0 < μ' - μ := by linarith
                                         positivity
    exact ⟨min (2 * μ * (c * γ)) (μ * (μ' - μ) * β / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  -- the form
  set B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    ((I.comp ((S y).comp (T y))).flip.comp (T y)).flip - μ • ((I.comp (S y)).flip.comp (T y)).flip - k • I with hB
  have hBa : ∀ y a b, B y a b = I (S y (T y a)) (T y b) - μ * I (S y a) (T y b) - k * I a b := fun y a b => rfl
  have hBc : ContinuousOn B K := by
    have c1 : ContinuousOn (fun y => (I.comp ((S y).comp (T y)))) K := continuousOn_const.clm_comp (hSc.clm_comp hTc)
    have c2 : ContinuousOn (fun y => I.comp (S y)) K := continuousOn_const.clm_comp hSc
    have cf : ∀ A : E → E →L[ℝ] E →L[ℝ] ℝ, ContinuousOn A K → ContinuousOn (fun y => (A y).flip) K := fun A hA =>
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hA
    exact continuousOn_comb (F := E →L[ℝ] E →L[ℝ] ℝ) (cf _ ((cf _ c1).clm_comp hTc)) (cf _ ((cf _ c2).clm_comp hTc)) μ _
  have hBs : ∀ y ∈ K, ∀ a b, B y a b = B y b a := fun y hy a b => by
    rw [hBa, hBa, hSs y hy (T y a) (T y b), hP y hy a b, hIs a b]
  have hmain : ∀ y ∈ K, ∀ a, 2 * μ * B y a a + k * μ * c₀ * ‖a‖ ^ 2 ≤ 2 * B y a (T y a) := by
    intro y hy a
    rw [hBa, hBa]
    set w := T y a - μ • a with hw
    have e1 : I (S y w) (T y w) = I (S y (T y a)) (T y (T y a)) - 2 * μ * I (S y (T y a)) (T y a) + μ ^ 2 * I (S y a) (T y a) := by
      have e2 := hP y hy a (T y a)
      simp only [hw, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      rw [e2]; ring
    have e3 := hP y hy a (T y a)
    have h1 := hcP y hy w
    have e4 : T y w = T y (T y a) - μ • T y a := by rw [hw, map_sub, map_smul]
    have h2 := hgap y hy (T y a)
    rw [← e4] at h2
    have h3 : 0 ≤ I (T y a - μ • a) (T y a - μ • a) := hIp _
    have e5 : I (T y a - μ • a) (T y a - μ • a) = I (T y a) (T y a) - 2 * μ * I a (T y a) + μ ^ 2 * I a a := by
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      rw [hIs (T y a) a]; ring
    have h4 := hI0 a
    have h5 := hIp (T y a)
    have h6 : c * (γ * I (T y a) (T y a)) ≤ I (S y w) (T y w) := (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
    have h7 : k * I (T y a) (T y a) ≤ 2 * μ * I (S y w) (T y w) := by
      calc k * I (T y a) (T y a) ≤ 2 * μ * (c * γ) * I (T y a) (T y a) := by gcongr
        _ = 2 * μ * (c * (γ * I (T y a) (T y a))) := by ring
        _ ≤ _ := by gcongr
    have h8 : k * (2 * μ * I a (T y a)) ≤ k * (I (T y a) (T y a) + μ ^ 2 * I a a) := by
      rw [e5] at h3; gcongr; linarith
    have h9 : μ * (k * μ * c₀ * ‖a‖ ^ 2) ≤ k * μ ^ 2 * I a a := by
      calc _ = k * μ ^ 2 * (c₀ * ‖a‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h10 : μ * (2 * μ * (I (S y (T y a)) (T y a) - μ * I (S y a) (T y a) - k * I a a) + k * μ * c₀ * ‖a‖ ^ 2) ≤
        μ * (2 * (I (S y (T y a)) (T y (T y a)) - μ * I (S y a) (T y (T y a)) - k * I a (T y a))) := by
      rw [e3]; nlinarith
    exact le_of_mul_le_mul_left h10 hμ0
  obtain ⟨e, he, hno⟩ := no_trapped_pair hK hT hV hBc hBs hIs hc₀ hI0 hμ (show 0 < k * μ * c₀ by positivity) hmain
  refine ⟨e, he, fun y hy => ?_⟩
  obtain ⟨X, l, hX0, hl, hTX, hXβ⟩ := hX y hy
  refine ⟨X, hX0, fun t₀ ht₀ W W' hW hW' h1 h2 a ha => ?_⟩
  have h3 := hno t₀ ht₀ W W' hW hW' y hy h1 h2
  rw [ha, hBa] at h3
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, hTX] at h3
  by_contra ha0
  have hXX : 0 < I X X := lt_of_lt_of_le (by have := norm_pos_iff.2 hX0; positivity) (hI0 X)
  have h4 : 0 < a ^ 2 := by positivity
  have hl0 : 0 < l := by linarith
  have h5 : μ * (μ' - μ) * β * I X X ≤ l * (l - μ) * I (S y X) X := by
    have h6 : 0 ≤ μ' - μ := by linarith
    calc _ = μ * (μ' - μ) * (β * I X X) := by ring
      _ ≤ l * (l - μ) * (β * I X X) := by
          have h0 : 0 ≤ β * I X X := by positivity
          gcongr; linarith
      _ ≤ _ := by have : 0 ≤ l - μ := by linarith
                  gcongr
  have h7 : k * I X X < μ * (μ' - μ) * β * I X X := by gcongr
  nlinarith [mul_pos h4 (sub_pos.2 (h7.trans_le h5))]

end SchattenSteepestFlowDeepLinearNetworksEscapes
