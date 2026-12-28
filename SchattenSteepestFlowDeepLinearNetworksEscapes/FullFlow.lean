/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Certificate
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Escape

/-!
# The full flow from small starts

For `L ≥ 2`, `1 < p ≤ L`, and a rank-two target `M = U diag(s₁, s₂) Vᵀ` with `s₁ > s₂ > 0`: if a start `W̄`
satisfies the rank-one escape conclusion of Theorem 1(a), then the full flow from `ε W̄` satisfies
`‖P(W(t)) - t ^ L u₁ v₁ᵀ‖_F → 0` uniformly on `[0, (s₁ - s₂) ^ (1 / L)]` as `ε → 0`, and at the endpoint
the residual tends to `s₂ U Vᵀ`. This is Section 9 (Theorem 3) of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

section SchattenMono

/-- Schatten quasi-norm monotonicity used in Section 9 to bound `‖P‖_F ≤ ‖P‖_1 ≤ ‖P‖_{p/L}`. -/
theorem schatten_le_schatten_of_le {m n : ℕ} {a b : ℝ≥0∞} (hb0 : b ≠ 0) (ha_top : a ≠ ∞) (hba : b ≤ a)
    (A : Matrix (Fin m) (Fin n) ℝ) : schatten a A ≤ schatten b A := by
  have hb_top : b ≠ ∞ := ne_top_of_le_ne_top ha_top hba
  have ha0 : a ≠ 0 := (pos_iff_ne_zero.1 (lt_of_lt_of_le (pos_iff_ne_zero.2 hb0) hba))
  have hbp : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  have hap : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_top
  have hba_r : b.toReal ≤ a.toReal := ENNReal.toReal_mono ha_top hba
  by_cases hA : schatten b A = 0
  · have hA0 : A = 0 := by
      by_contra hne
      exact (schatten_pos hb0 hne).ne' hA
    rw [hA0, schatten_zero ha0, schatten_zero hb0]
  · have hSpos : 0 < schatten b A := (schatten_nonneg b A).lt_of_ne' hA
    set S := schatten b A with hS
    have hSb : ∑ i : Fin n, (sval A i / S) ^ b.toReal = 1 := by
      have h1 := schatten_rpow hb0 hb_top A
      have h2 : ∑ i : Fin n, sval A i ^ b.toReal = S ^ b.toReal := h1.symm
      simp_rw [Real.div_rpow (sval_nonneg A _) hSpos.le, ← Finset.sum_div, h2,
        div_self (Real.rpow_pos_of_pos hSpos _).ne']
    have hle1 : ∀ i : Fin n, sval A i / S ≤ 1 := fun i => by
      by_contra hgt
      have h1 : 1 < (sval A i / S) ^ b.toReal := Real.one_lt_rpow (not_le.1 hgt) hbp
      have h2 := Finset.single_le_sum (f := fun j : Fin n => (sval A j / S) ^ b.toReal)
        (fun j _ => Real.rpow_nonneg (div_nonneg (sval_nonneg _ _) hSpos.le) _) (Finset.mem_univ i)
      linarith
    have hSa : ∑ i : Fin n, (sval A i / S) ^ a.toReal ≤ 1 := by
      rw [← hSb]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (div_nonneg (sval_nonneg A i) hSpos.le).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hap.ne', Real.zero_rpow hbp.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos (hle1 i) hba_r
    have hSa' : ∑ i : Fin n, sval A i ^ a.toReal ≤ S ^ a.toReal := by
      simp_rw [Real.div_rpow (sval_nonneg A _) hSpos.le, ← Finset.sum_div] at hSa
      rwa [div_le_one (Real.rpow_pos_of_pos hSpos _)] at hSa
    rw [← schatten_rpow ha0 ha_top A] at hSa'
    exact (Real.rpow_le_rpow_iff (schatten_nonneg a A) hSpos.le hap).1 hSa'

/-- Diagonal-entry trace bound used in `full_flow_algebra` (Section 9). -/
theorem abs_frob_pair_le_schatten_one {m n : ℕ} {U : Matrix (Fin m) (Fin 2) ℝ} {V : Matrix (Fin n) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (Q : Matrix (Fin m) (Fin n) ℝ) :
    |frob (Matrix.vecMulVec (fun i => U i 0) (fun j => V j 0)) Q| +
      |frob (Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1)) Q| ≤ schatten 1 Q := by
  let q₀ := frob (Matrix.vecMulVec (fun i => U i 0) (fun j => V j 0)) Q
  let q₁ := frob (Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1)) Q
  let σ₀ : ℝ := if 0 ≤ q₀ then 1 else -1
  let σ₁ : ℝ := if 0 ≤ q₁ then 1 else -1
  have hσ₀ : σ₀ * q₀ = |q₀| := by
    simp only [σ₀]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  have hσ₁ : σ₁ * q₁ = |q₁| := by
    simp only [σ₁]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  set S : Matrix (Fin m) (Fin n) ℝ := U * Matrix.diagonal ![σ₀, σ₁] * Vᵀ
  have hfrob : frob S Q = |q₀| + |q₁| := by
    have hS : S = σ₀ • Matrix.vecMulVec (fun i => U i 0) (fun j => V j 0) +
        σ₁ • Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1) := by
      ext i j
      simp only [S, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hS, frob_add_left, frob_smul_left, frob_smul_left, hσ₀, hσ₁]
  have hS_top : schatten ∞ S ≤ 1 := by
    rw [schatten_top]
    let U' : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i k => if k = 0 then σ₀ * U i 0 else σ₁ * U i 1
    have hU' : U'ᵀ * U' = 1 := by
      have hsq0 : σ₀ * σ₀ = 1 := by simp only [σ₀]; split_ifs <;> norm_num
      have hsq1 : σ₁ * σ₁ = 1 := by simp only [σ₁]; split_ifs <;> norm_num
      ext a b
      have h1 := congrFun (congrFun hU a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U', Matrix.of_apply] at h1 ⊢
      fin_cases a <;> fin_cases b
      · simp only [Fin.zero_eta, ↓reduceIte] at h1 ⊢
        have : ∑ x, σ₀ * U x 0 * (σ₀ * U x 0) = (σ₀ * σ₀) * ∑ x, U x 0 * U x 0 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [this, hsq0, one_mul]; exact h1
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] at h1 ⊢
        have : ∑ x, σ₀ * U x 0 * (σ₁ * U x 1) = (σ₀ * σ₁) * ∑ x, U x 0 * U x 1 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [this, h1, mul_zero]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] at h1 ⊢
        have : ∑ x, σ₁ * U x 1 * (σ₀ * U x 0) = (σ₁ * σ₀) * ∑ x, U x 1 * U x 0 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [this, h1, mul_zero]
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte] at h1 ⊢
        have : ∑ x, σ₁ * U x 1 * (σ₁ * U x 1) = (σ₁ * σ₁) * ∑ x, U x 1 * U x 1 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [this, hsq1, one_mul]; exact h1
    have hS_dec : S = dec U' (fun _ => 1) V := by
      ext i j
      simp only [S, dec, U', Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
      ring
    rw [hS_dec]
    exact (sval_zero_dec_le hU' hV (fun _ => zero_le_one) zero_le_one).2 fun _ => le_rfl
  have hdnorm_top : dnorm ∞ Q = schatten 1 Q := by
    rw [dnorm, ite_eq_left rfl, schatten, ite_eq_right (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  have h1 := frob_le_mul (p := ∞) (by simp) Q S
  rw [frob_comm, hfrob, hdnorm_top] at h1
  exact h1.trans (mul_le_of_le_one_right (schatten_nonneg 1 Q) hS_top)

/-- The algebraic inequality after (9.3) in Section 9 of the written proof. -/
theorem full_flow_algebra {m n : ℕ} {s₁ s₂ x δ : ℝ} (h12 : s₂ < s₁) (h2 : 0 < s₂) (hx0 : 0 ≤ x)
    (hxd : x ≤ s₁ - s₂) (hδ0 : 0 < δ) (hδ : δ < (s₁ - s₂) / 4)
    {U : Matrix (Fin m) (Fin 2) ℝ} {V : Matrix (Fin n) (Fin 2) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {Q : Matrix (Fin m) (Fin n) ℝ} (hQ1 : schatten 1 Q ≤ 1) (hQ2 : schatten 2 Q ≤ 1)
    (halign : s₁ - 2 * δ ≤ frob (U * Matrix.diagonal ![s₁, s₂] * Vᵀ) Q + (x / 2) * (1 - schatten 2 Q ^ 2)) :
    schatten 2 (Q - topPair U V) ^ 2 ≤ 2 * max (4 * δ / (s₁ - s₂)) (√(8 * δ / (s₁ - s₂))) := by
  set d := s₁ - s₂ with hd
  have hdpos : 0 < d := sub_pos.2 h12
  let P₁ := topPair U V
  let P₂ := Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1)
  set q₁ := frob P₁ Q with hq1
  set q₂ := frob P₂ Q with hq2
  have hM_split : U * Matrix.diagonal ![s₁, s₂] * Vᵀ = s₁ • P₁ + s₂ • P₂ := by
    ext i j
    simp only [P₁, P₂, topPair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfM : frob (U * Matrix.diagonal ![s₁, s₂] * Vᵀ) Q = s₁ * q₁ + s₂ * q₂ := by
    rw [hM_split, frob_add_left, frob_smul_left, frob_smul_left]
  have hqsum : |q₁| + |q₂| ≤ 1 := (abs_frob_pair_le_schatten_one hU hV Q).trans hQ1
  have hP1_nF : frob P₁ P₁ = 1 := by
    have h1 : P₁ = dec (Matrix.of fun i (_ : Fin 1) => U i 0) (fun _ => 1) (Matrix.of fun j (_ : Fin 1) => V j 0) := by
      ext i j; simp [P₁, topPair, dec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hU0 : (Matrix.of fun i (_ : Fin 1) => U i 0)ᵀ * (Matrix.of fun i (_ : Fin 1) => U i 0) = 1 := by
      ext a b; fin_cases a; fin_cases b
      have := congrFun (congrFun hU 0) 0; simpa [Matrix.mul_apply] using this
    have hV0 : (Matrix.of fun j (_ : Fin 1) => V j 0)ᵀ * (Matrix.of fun j (_ : Fin 1) => V j 0) = 1 := by
      ext a b; fin_cases a; fin_cases b
      have := congrFun (congrFun hV 0) 0; simpa [Matrix.mul_apply] using this
    rw [h1, frob_dec_same hU0 hV0]; simp
  have hq1_sq : q₁ ^ 2 ≤ schatten 2 Q ^ 2 := by
    have hnn : 0 ≤ frob (Q - q₁ • P₁) (Q - q₁ • P₁) := frob_self_nonneg _
    rw [frob_sub_self, frob_smul_right, frob_smul_left, frob_smul_right, hP1_nF, frob_comm Q P₁,
      ← hq1, frob_self_eq_sq] at hnn
    linarith
  have hq1_nn : 0 ≤ q₁ := by
    by_contra hneg
    have hlt : q₁ < 0 := not_le.1 hneg
    have h1 : s₁ * q₁ + s₂ * q₂ ≤ s₂ := by
      have : q₂ ≤ 1 := (le_abs_self q₂).trans (by linarith [abs_nonneg q₁])
      nlinarith
    have h2 : (x / 2) * (1 - schatten 2 Q ^ 2) ≤ d / 2 := by
      have h3 : 1 - schatten 2 Q ^ 2 ≤ 1 := by nlinarith [schatten_nonneg 2 Q]
      have h4 : 0 ≤ 1 - schatten 2 Q ^ 2 := by nlinarith [schatten_nonneg 2 Q]
      nlinarith
    rw [hfM] at halign
    linarith
  have hq1_le1 : q₁ ≤ 1 := by linarith [abs_of_nonneg hq1_nn, abs_nonneg q₂]
  have hq2_le : q₂ ≤ 1 - q₁ := by
    rw [abs_of_nonneg hq1_nn] at hqsum
    linarith [le_abs_self q₂]
  have hkey : (d - x) * (1 - q₁) + (x / 2) * (1 - q₁) ^ 2 ≤ 2 * δ := by
    rw [hfM] at halign
    have h1 : s₁ * q₁ + s₂ * q₂ ≤ s₁ * q₁ + s₂ * (1 - q₁) := by nlinarith
    have h2 : (x / 2) * (1 - schatten 2 Q ^ 2) ≤ (x / 2) * (1 - q₁ ^ 2) := by nlinarith
    have h3 : s₁ * q₁ + s₂ * (1 - q₁) + (x / 2) * (1 - q₁ ^ 2) =
        s₁ - (d - x) * (1 - q₁) - (x / 2) * (1 - q₁) ^ 2 := by rw [hd]; ring
    linarith
  have h1mq1 : 1 - q₁ ≤ max (4 * δ / d) (√(8 * δ / d)) := by
    rcases le_total x (d / 2) with hxle | hxge
    · refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hdpos]
      nlinarith [sq_nonneg (1 - q₁)]
    · refine le_trans ?_ (le_max_right _ _)
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hdpos]
      have h1 : (d - x) * (1 - q₁) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      nlinarith
  rw [← frob_self_eq_sq, frob_sub_self, frob_self_eq_sq Q, hP1_nF, frob_comm Q P₁]
  have hQ2_sq : schatten 2 Q ^ 2 ≤ 1 := by nlinarith [schatten_nonneg 2 Q]
  linarith

end SchattenMono

section FullFlowMain
variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Monotonicity step (9.1) of Section 9, used in `small_start_tracks_top`. -/
theorem full_flow_monotone (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {Wbar : Layers h} (hunit : UnitStart p Wbar)
    {ε : ℝ} (hε : 0 < ε) {W : ℝ → Layers h} (hW : Flow p M W) (hW0 : W 0 = ε • Wbar) :
    MonotoneOn (fun t : ℝ => pot M 1 (W t) / (t + ε) ^ L + (t + ε) ^ L / 2) (Ici 0) := by
  have hL0 : 0 < L := by omega
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hG := flow_iff_gflow.1 hW
  have hS := hG.speed hp1
  have hstart : ∀ l, schatten p (lay (W 0) l) ≤ ε := fun l => by
    have : lay (W 0) l = ε • lay Wbar l := by rw [hW0]; rfl
    rw [this, schatten_smul hp0 hε.le]
    exact mul_le_of_le_one_right hε.le (hunit l)
  have hlay_le : ∀ t, 0 ≤ t → ∀ l, schatten p (lay (W t) l) ≤ t + ε := fun t ht l => by
    have := hS.schatten_le hp1 le_rfl ht l
    linarith [hstart l]
  have hnet_one : ∀ t, 0 ≤ t → schatten 1 (net (W t)) ≤ (t + ε) ^ L := fun t ht => by
    have hdiv_le : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hL0.ne'])) (Or.inl (ENNReal.natCast_ne_top L)), one_mul]
      exact_mod_cast hpL
    have hdiv_ne0 : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0 := by simp [hp0, ENNReal.div_eq_zero_iff]
    refine (schatten_le_schatten_of_le hdiv_ne0 (by norm_num) hdiv_le (net (W t))).trans ?_
    refine (schatten_net_le hL0 hp0 (W t)).trans ?_
    calc ∏ l, schatten p (lay (W t) l) ≤ ∏ _l : Fin L, (t + ε) :=
          Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => hlay_le t ht l
      _ = (t + ε) ^ L := by simp
  have hnet_two : ∀ t, 0 ≤ t → schatten 2 (net (W t)) ≤ (t + ε) ^ L := fun t ht =>
    (schatten_le_schatten_of_le (by norm_num) (by norm_num) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (net (W t))).trans (hnet_one t ht)
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  refine ac_mono (f := fun t => pot M 1 (W t) / (t + ε) ^ L + (t + ε) ^ L / 2) hab ?_ ?_
  · have h1 : AbsolutelyContinuousOnInterval (fun t => pot M 1 (W t)) a b := (isAC_pot M 1 hW.1).on ha0 hab
    have h2 : AbsolutelyContinuousOnInterval (fun t => ((t + ε) ^ L)⁻¹) a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      intro t ht
      rw [uIcc_of_le hab] at ht
      have hpos : 0 < t + ε := by linarith [ht.1]
      exact (((contDiff_id.add contDiff_const).pow L).contDiffWithinAt).inv (pow_pos hpos L).ne'
    have h3 : AbsolutelyContinuousOnInterval (fun t => (t + ε) ^ L / 2) a b :=
      ((((contDiff_id.add contDiff_const).pow L).div_const 2).contDiffOn).absolutelyContinuousOnInterval
    exact (h1.fun_mul h2).fun_add h3
  · filter_upwards [ae_Ioo_of_ae (hG.ae_hasDerivAt_pot hp1) ha0 (b := b)] with t ht htab
    have ht0 : 0 ≤ t := ha0.trans htab.1.le
    have hTpos : 0 < t + ε := by linarith
    have h1 := ht htab
    have h2 : HasDerivAt (fun τ : ℝ => (τ + ε) ^ L) ((L : ℝ) * (t + ε) ^ (L - 1)) t := by
      have h2' := ((hasDerivAt_id t).add_const ε).pow L
      exact h2'.congr_deriv (by simp)
    refine ⟨_, (h1.div h2 (pow_pos hTpos L).ne').add (h2.div_const 2), ?_⟩
    set T := t + ε
    have hTL : T ^ L = T * T ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hr : (L : ℝ) * (frob (res M 1 (W t)) (net (W t)) / T) ≤ rate p M 1 (W t) := by
      rw [rate, show (L : ℝ) * (frob (res M 1 (W t)) (net (W t)) / T) =
          ∑ _l : Fin L, frob (res M 1 (W t)) (net (W t)) / T by simp]
      exact Finset.sum_le_sum fun l _ => le_dnorm_grad hp1 _ _ l hTpos (hlay_le t ht0 l)
    have hD : frob (res M 1 (W t)) (net (W t)) = pot M 1 (W t) - frob (net (W t)) (net (W t)) / 2 := by
      rw [res, frob_sub_left, frob_smul_left, pot]; ring
    have hnt : frob (net (W t)) (net (W t)) ≤ T ^ (2 * L) := by
      rw [frob_self_eq_sq, show 2 * L = L * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (schatten_nonneg _ _) (hnet_two t ht0) 2
    have hTL0 : T ^ L ≠ 0 := (pow_pos hTpos L).ne'
    have hgoal : (rate p M 1 (W t) * T ^ L - pot M 1 (W t) * ((L : ℝ) * T ^ (L - 1))) / (T ^ L) ^ 2 +
        (L : ℝ) * T ^ (L - 1) / 2 =
        (rate p M 1 (W t) - (L : ℝ) * (pot M 1 (W t) / T) + (L : ℝ) * (T ^ (2 * L) / (2 * T))) / T ^ L := by
      have h2L : T ^ (2 * L) = T ^ L * T ^ L := by rw [← pow_add]; congr 1; omega
      rw [h2L, hTL]
      have hTL1 : T ^ (L - 1) ≠ 0 := (pow_pos hTpos (L - 1)).ne'
      field_simp [hTpos.ne', hTL1]
    rw [hgoal]
    apply div_nonneg _ (pow_pos hTpos L).le
    rw [hD] at hr
    have hLnn : (0 : ℝ) ≤ L := L.cast_nonneg
    have hdiv_le : frob (net (W t)) (net (W t)) / (2 * T) ≤ T ^ (2 * L) / (2 * T) :=
      div_le_div_of_nonneg_right hnt (by positivity)
    have hr' : (L : ℝ) * (pot M 1 (W t) / T) - (L : ℝ) * (frob (net (W t)) (net (W t)) / (2 * T)) ≤ rate p M 1 (W t) := by
      have : (L : ℝ) * ((pot M 1 (W t) - frob (net (W t)) (net (W t)) / 2) / T) =
          (L : ℝ) * (pot M 1 (W t) / T) - (L : ℝ) * (frob (net (W t)) (net (W t)) / (2 * T)) := by
        field_simp [hTpos.ne']
      linarith
    nlinarith

/-- Lipschitz bound on `net` over a bounded ball, used in `small_start_tracks_top`. -/
theorem net_lip_on_ball (R : ℝ) (hR : 0 < R) :
    ∃ K > (0 : ℝ), ∀ X Y : Layers h, ‖X‖ ≤ R → ‖Y‖ ≤ R →
      schatten 2 (net X - net Y) ≤ K * ‖X - Y‖ := by
  set B : ℝ := max (∑ j : Fin (L + 1), (h j : ℝ) + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hlay_nF : ∀ Z : Layers h, ∀ l : Fin L, nF (lay Z l) ≤ B * ‖Z‖ := fun Z l => by
    have h1 : nF (lay Z l) ≤ √((h l.succ : ℝ) * h l.castSucc) * ‖Z‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [frob_eq_sum, mul_pow, Real.sq_sqrt (by positivity)]
      have hent : ∀ i j, |lay Z l i j| ≤ ‖Z‖ := fun i j =>
        ((norm_le_pi_norm (Z l i) j).trans (norm_le_pi_norm (Z l) i)).trans (norm_le_pi_norm Z l)
      calc ∑ i : Fin (h l.succ), ∑ j : Fin (h l.castSucc), lay Z l i j * lay Z l i j
          ≤ ∑ _i : Fin (h l.succ), ∑ _j : Fin (h l.castSucc), ‖Z‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
        _ = (h l.succ : ℝ) * h l.castSucc * ‖Z‖ ^ 2 := by simp [mul_assoc]
    have hsq : √((h l.succ : ℝ) * h l.castSucc) ≤ B := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have hs1 : (h l.succ : ℝ) ≤ B := (Finset.single_le_sum (f := fun j : Fin (L + 1) => (h j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ l.succ)).trans (by linarith [le_max_left (∑ j : Fin (L + 1), (h j : ℝ) + 1) 1])
      have hs2 : (h l.castSucc : ℝ) ≤ B := (Finset.single_le_sum (f := fun j : Fin (L + 1) => (h j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ l.castSucc)).trans (by linarith [le_max_left (∑ j : Fin (L + 1), (h j : ℝ) + 1) 1])
      nlinarith [Nat.cast_nonneg (α := ℝ) (h l.succ), Nat.cast_nonneg (α := ℝ) (h l.castSucc)]
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  set M := max (B * R) B
  have hM1 : 1 ≤ M := hB1.trans (le_max_right _ _)
  have hpre_le : ∀ Z : Layers h, ‖Z‖ ≤ R → ∀ j : Fin (L + 1), nF (pre Z j) ≤ M ^ ((j : ℕ) + 1) := fun Z hZ j => by
    induction j using Fin.induction with
    | zero =>
      rw [pre_zero, Fin.val_zero, zero_add, pow_one]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have h1 : frob (1 : Matrix (Fin (h 0)) (Fin (h 0)) ℝ) 1 = (h 0 : ℝ) := by simp [frob, Matrix.trace]
      rw [h1]
      have h2 : (h 0 : ℝ) ≤ B := (Finset.single_le_sum (f := fun j : Fin (L + 1) => (h j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (0 : Fin (L + 1)))).trans (by linarith [le_max_left (∑ j : Fin (L + 1), (h j : ℝ) + 1) 1])
      have h3 : B ≤ M := le_max_right _ _
      nlinarith
    | succ l ih =>
      rw [pre_succ, Fin.val_succ, pow_succ']
      have h1 : nF (lay Z l) ≤ M := (hlay_nF Z l).trans ((mul_le_mul_of_nonneg_left hZ (by linarith)).trans (le_max_left _ _))
      exact (nF_mul _ _).trans (mul_le_mul h1 ih (nF_nonneg _) (by linarith))
  have hstep : ∀ X Y : Layers h, ‖X‖ ≤ R → ‖Y‖ ≤ R → ∀ j : Fin (L + 1),
      nF (pre X j - pre Y j) ≤ (j : ℕ) * M ^ ((j : ℕ) + 1) * (B * ‖X - Y‖) := fun X Y hX hY j => by
    induction j using Fin.induction with
    | zero => rw [pre_zero, pre_zero, sub_self, nF_zero]; simp
    | succ l ih =>
      rw [pre_succ, pre_succ]
      have heq : lay X l * pre X l.castSucc - lay Y l * pre Y l.castSucc =
          lay X l * (pre X l.castSucc - pre Y l.castSucc) + (lay X l - lay Y l) * pre Y l.castSucc := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [heq]
      have hX1 : nF (lay X l) ≤ M := (hlay_nF X l).trans ((mul_le_mul_of_nonneg_left hX (by linarith)).trans (le_max_left _ _))
      have hdiff : nF (lay X l - lay Y l) ≤ B * ‖X - Y‖ := hlay_nF (X - Y) l
      have ht1 : nF (lay X l * (pre X l.castSucc - pre Y l.castSucc)) ≤ (l : ℕ) * M ^ ((l : ℕ) + 2) * (B * ‖X - Y‖) := by
        calc _ ≤ M * ((l : ℕ) * M ^ ((l : ℕ) + 1) * (B * ‖X - Y‖)) :=
              (nF_mul _ _).trans (mul_le_mul hX1 ih (nF_nonneg _) (by linarith))
          _ = (l : ℕ) * (M * M ^ ((l : ℕ) + 1)) * (B * ‖X - Y‖) := by ring
          _ = _ := by rw [← pow_succ']
      have ht2 : nF ((lay X l - lay Y l) * pre Y l.castSucc) ≤ M ^ ((l : ℕ) + 2) * (B * ‖X - Y‖) := by
        calc _ ≤ (B * ‖X - Y‖) * M ^ ((l : ℕ) + 1) :=
              (nF_mul _ _).trans (mul_le_mul hdiff (hpre_le Y hY l.castSucc) (nF_nonneg _) (by positivity))
          _ ≤ (B * ‖X - Y‖) * M ^ ((l : ℕ) + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) (by positivity)
          _ = _ := mul_comm _ _
      refine (nF_add _ _).trans ?_
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith
  refine ⟨L * M ^ (L + 1) * B + 1, by positivity, fun X Y hX hY => ?_⟩
  rw [schatten_two]
  have h1 := hstep X Y hX hY (Fin.last L)
  simp only [Fin.val_last] at h1
  change nF (net X - net Y) ≤ _
  rw [net_eq_pre, net_eq_pre]
  exact h1.trans (by nlinarith [norm_nonneg (X - Y)])

set_option maxHeartbeats 400000 in
/-- Pointwise Theorem 3 (Section 9), combined with `Main.rank_one_escape` in `Main.small_starts_learn_top`. -/
theorem small_start_tracks_top (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L)
    {s₁ s₂ : ℝ} (h12 : s₂ < s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ)
    {Wbar : Layers h} (hunit : UnitStart p Wbar)
    (hesc : ∀ Y : ℝ → Layers h, EarlyFlow p M Y → Y 0 = Wbar →
      Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (Y t)) atTop (𝓝 (topPair U V))) :
    ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
      Flow p M W → W 0 = ε • Wbar →
        (∀ t : ℝ, 0 ≤ t → t ≤ (s₁ - s₂) ^ (1 / (L : ℝ)) →
          schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η) ∧
        schatten 2 (M - net (W ((s₁ - s₂) ^ (1 / (L : ℝ)))) - s₂ • (U * Vᵀ)) ≤ η := by
  have hL0 : 0 < L := by omega
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  set d := s₁ - s₂ with hd
  have hdpos : 0 < d := sub_pos.2 h12
  set tEnd := d ^ (1 / (L : ℝ)) with htEnd
  have htEnd_pos : 0 < tEnd := Real.rpow_pos_of_pos hdpos _
  have htEnd_L : tEnd ^ L = d := by
    rw [htEnd, ← Real.rpow_natCast, ← Real.rpow_mul hdpos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  -- Residual identity at `tEnd`
  have hres_id : ∀ A : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ,
      M - A - s₂ • (U * Vᵀ) = -(A - tEnd ^ L • topPair U V) := fun A => by
    ext i j
    rw [hM, htEnd_L]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, topPair, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hd]
    ring
  intro η hη
  -- Enough to prove the first bound; the second follows from `hres_id`
  suffices hmain : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
      Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → t ≤ tEnd →
        schatten 2 (net (W t) - t ^ L • topPair U V) ≤ η by
    obtain ⟨ε₀, hε₀, h1⟩ := hmain
    refine ⟨ε₀, hε₀, fun ε hε W hW hW0 => ⟨h1 ε hε W hW hW0, ?_⟩⟩
    rw [hres_id, schatten_neg]
    exact h1 ε hε W hW hW0 tEnd htEnd_pos.le le_rfl
  -- Proof by contradiction
  by_contra hfail
  push Not at hfail
  have hseq : ∀ n : ℕ, ∃ (ε : ℝ) (W : ℝ → Layers h) (t : ℝ),
      0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧ Flow p M W ∧ W 0 = ε • Wbar ∧ 0 ≤ t ∧ t ≤ tEnd ∧
      η < schatten 2 (net (W t) - t ^ L • topPair U V) := fun n => by
    obtain ⟨ε, ⟨h1, h2⟩, W, hW, hW0, t, ht0, htE, hgt⟩ := hfail (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ε, W, t, h1, h2, hW, hW0, ht0, htE, hgt⟩
  choose ε W τ hε_pos hε_lt hW hW0 hτ0 hτE hη_lt using hseq
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε_pos n).le) (fun n => (hε_lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, Y, hφ, hY, hY0, hunif⟩ := rescaled_flow_limit hL M p hp Wbar ε W hε_pos hε0 fun n => ⟨hW n, hW0 n⟩
  have hεφ0 : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  -- Choose `δ > 0` small enough for the algebraic bound
  set δ := min (d / 8) (min (d * (η / 4) ^ 2 / (8 * d ^ 2)) (d * (η / 4) ^ 4 / (32 * d ^ 4))) with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_lt : δ < d / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_alg : 2 * d ^ 2 * max (4 * δ / d) (√(8 * δ / d)) ≤ (η / 4) ^ 2 := by
    have h1 : δ ≤ d * (η / 4) ^ 2 / (8 * d ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ d * (η / 4) ^ 4 / (32 * d ^ 4) := (min_le_right _ _).trans (min_le_right _ _)
    have hb1 : 2 * d ^ 2 * (4 * δ / d) ≤ (η / 4) ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at h1
      have : 2 * d ^ 2 * (4 * δ / d) = 8 * d ^ 2 * δ / d := by field_simp [hdpos.ne']; ring
      rw [this, div_le_iff₀ hdpos]; linarith
    have hb2 : 2 * d ^ 2 * √(8 * δ / d) ≤ (η / 4) ^ 2 := by
      have : 2 * d ^ 2 * √(8 * δ / d) = √(4 * d ^ 4 * (8 * δ / d)) := by
        rw [Real.sqrt_mul (by positivity), show (4 * d ^ 4 : ℝ) = (2 * d ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [this]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [le_div_iff₀ (by positivity)] at h2
      have e1 : 4 * d ^ 4 * (8 * δ / d) = 32 * d ^ 4 * δ / d := by field_simp [hdpos.ne']; ring
      rw [e1, div_le_iff₀ hdpos]
      have e2 : ((η / 4) ^ 2) ^ 2 = (η / 4) ^ 4 := by ring
      linarith
    exact (mul_max_of_nonneg _ _ (by positivity)).le.trans (max_le hb1 hb2)
  -- Early phase: choose `x₀ > 0` with `frob M (net (Y x₀)) / (1 + x₀) ^ L > s₁ - δ`
  have hfrob_top : frob M (topPair U V) = s₁ := by
    have hP1 : topPair U V = dec (Matrix.of fun i (_ : Fin 1) => U i 0) (fun _ => 1) (Matrix.of fun j (_ : Fin 1) => V j 0) := by
      ext i j; simp [topPair, dec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hM' : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ := hM
    rw [hM', frob_eq_sum]
    have h1 : frob (U * Matrix.diagonal ![s₁, s₂] * Vᵀ) (topPair U V) =
        s₁ * frob (topPair U V) (topPair U V) + s₂ * frob (Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1)) (topPair U V) := by
      have e : U * Matrix.diagonal ![s₁, s₂] * Vᵀ =
          s₁ • topPair U V + s₂ • Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply, topPair, Matrix.vecMulVec_apply, Fin.sum_univ_two, Fin.reduceEq,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e, frob_add_left, frob_smul_left, frob_smul_left]
    rw [← frob_eq_sum, h1]
    have hU00 : frob (topPair U V) (topPair U V) = 1 := by
      have h1' : (Matrix.of fun i (_ : Fin 1) => U i 0)ᵀ * (Matrix.of fun i (_ : Fin 1) => U i 0) = 1 := by
        ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply] using congrFun (congrFun hU 0) 0
      have h2' : (Matrix.of fun j (_ : Fin 1) => V j 0)ᵀ * (Matrix.of fun j (_ : Fin 1) => V j 0) = 1 := by
        ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply] using congrFun (congrFun hV 0) 0
      rw [hP1, frob_dec_same h1' h2']; simp
    have hU10 : frob (Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1)) (topPair U V) = 0 := by
      have e1 : (Matrix.vecMulVec (fun i => U i 1) (fun j => V j 1))ᵀ * topPair U V =
          ((fun i => U i 1) ⬝ᵥ (fun i => U i 0)) • Matrix.vecMulVec (fun j => V j 1) (fun j => V j 0) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, topPair, Matrix.smul_apply, smul_eq_mul, dotProduct]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      have hu10 : (fun i => U i 1) ⬝ᵥ (fun i => U i 0) = 0 := by
        simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hU 1) 0
      rw [frob, e1, hu10, zero_smul, Matrix.trace_zero]
    rw [hU00, hU10]; ring
  have hYlim : Tendsto (fun x : ℝ => frob M (net (Y x)) / (1 + x) ^ L) atTop (𝓝 s₁) := by
    have h1 := (((continuous_const (y := M)).frob continuous_id).tendsto (topPair U V)).comp (hesc Y hY hY0)
    dsimp only [id] at h1
    rw [hfrob_top] at h1
    have h2 : Tendsto (fun x : ℝ => (x / (1 + x)) ^ L) atTop (𝓝 1) := by
      have h3 : Tendsto (fun x : ℝ => 1 / (x⁻¹ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
        tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by norm_num)
      rw [zero_add, div_one] at h3
      have h4 : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := h3.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne', (show 1 + x ≠ 0 by linarith)])
      simpa using h4.pow L
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp, frob_smul_right]
    have hxL : x ^ L ≠ 0 := pow_ne_zero L hx.ne'
    have h1x : (1 + x) ^ L ≠ 0 := pow_ne_zero L (by linarith)
    rw [div_pow]; field_simp [hxL, h1x]
  obtain ⟨x₀, hx₀_pos, hx₀_gt⟩ : ∃ x₀ > (0 : ℝ), s₁ - δ < frob M (net (Y x₀)) / (1 + x₀) ^ L := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_order.1 hYlim).1 (s₁ - δ) (by linarith))
    exact ⟨max X 1, by positivity, hX _ (le_max_left _ _)⟩
  -- For large `k`, with `T = ε (φ k) * (1 + x₀)`, `pot M 1 (W (φ k) (ε (φ k) * x₀)) / T ^ L + T ^ L / 2 ≥ s₁ - 2 * δ`
  have hpot_x0 : ∀ᶠ k in atTop,
      s₁ - 2 * δ ≤ pot M 1 (W (φ k) (ε (φ k) * x₀)) / (ε (φ k) * x₀ + ε (φ k)) ^ L +
        (ε (φ k) * x₀ + ε (φ k)) ^ L / 2 := by
    have hYk := (hunif x₀).tendsto_at (show x₀ ∈ Icc 0 x₀ from ⟨hx₀_pos.le, le_rfl⟩)
    have hfk : Tendsto (fun k => frob M (net ((ε (φ k))⁻¹ • W (φ k) (ε (φ k) * x₀))) / (1 + x₀) ^ L) atTop
        (𝓝 (frob M (net (Y x₀)) / (1 + x₀) ^ L)) :=
      (((continuous_f M).tendsto _).comp hYk).div_const _
    have hrem : Tendsto (fun k => ((ε (φ k) * (1 + x₀)) ^ L) / 2) atTop (𝓝 0) := by
      have := ((hεφ0.mul_const (1 + x₀)).pow L).div_const 2
      simpa [hL0.ne'] using this
    filter_upwards [(tendsto_order.1 hfk).1 (s₁ - δ) hx₀_gt, (tendsto_order.1 hrem).2 δ hδpos] with k hk1 hk2
    have hεk := hε_pos (φ k)
    have hT_eq : ε (φ k) * x₀ + ε (φ k) = ε (φ k) * (1 + x₀) := by ring
    rw [hT_eq]
    have hnet_eq : frob M (net ((ε (φ k))⁻¹ • W (φ k) (ε (φ k) * x₀))) / (1 + x₀) ^ L =
        frob M (net (W (φ k) (ε (φ k) * x₀))) / (ε (φ k) * (1 + x₀)) ^ L := by
      rw [net_smul, frob_smul_right, inv_pow, mul_pow]
      field_simp [(pow_pos hεk L).ne', (pow_pos (show 0 < 1 + x₀ by linarith) L).ne']
    rw [hnet_eq] at hk1
    -- Bound `‖P‖_F² / (2 T^L) ≤ T^L / 2`
    have hTpos : 0 < ε (φ k) * (1 + x₀) := mul_pos hεk (by linarith)
    have hP2 : schatten 2 (net (W (φ k) (ε (φ k) * x₀))) ≤ (ε (φ k) * (1 + x₀)) ^ L := by
      have hG := flow_iff_gflow.1 (hW (φ k))
      have hS := hG.speed hp1
      have hdiv_le : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hL0.ne'])) (Or.inl (ENNReal.natCast_ne_top L)), one_mul]
        exact_mod_cast hpL
      have hdiv_ne0 : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0 := by simp [hp0, ENNReal.div_eq_zero_iff]
      refine (schatten_le_schatten_of_le hdiv_ne0 (by norm_num) (hdiv_le.trans (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _).trans ?_
      refine (schatten_net_le hL0 hp0 _).trans ?_
      calc ∏ l, schatten p (lay (W (φ k) (ε (φ k) * x₀)) l)
          ≤ ∏ _l : Fin L, (ε (φ k) * (1 + x₀)) := Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
            have h1 := hS.schatten_le hp1 le_rfl (mul_nonneg hεk.le hx₀_pos.le) l
            have h2 : lay (W (φ k) 0) l = ε (φ k) • lay Wbar l := by rw [hW0]; rfl
            rw [h2, schatten_smul hp0 hεk.le] at h1
            have h3 := mul_le_of_le_one_right hεk.le (hunit l)
            linarith
        _ = (ε (φ k) * (1 + x₀)) ^ L := by simp
    have hpot_diff : pot M 1 (W (φ k) (ε (φ k) * x₀)) / (ε (φ k) * (1 + x₀)) ^ L + (ε (φ k) * (1 + x₀)) ^ L / 2 ≥
        frob M (net (W (φ k) (ε (φ k) * x₀))) / (ε (φ k) * (1 + x₀)) ^ L := by
      rw [pot, frob_self_eq_sq]
      have hsq : schatten 2 (net (W (φ k) (ε (φ k) * x₀))) ^ 2 ≤ ((ε (φ k) * (1 + x₀)) ^ L) ^ 2 :=
        pow_le_pow_left₀ (schatten_nonneg _ _) hP2 2
      have hTLpos : 0 < (ε (φ k) * (1 + x₀)) ^ L := pow_pos hTpos L
      have e1 : (frob M (net (W (φ k) (ε (φ k) * x₀))) - 1 / 2 * schatten 2 (net (W (φ k) (ε (φ k) * x₀))) ^ 2) /
            (ε (φ k) * (1 + x₀)) ^ L + (ε (φ k) * (1 + x₀)) ^ L / 2 -
          frob M (net (W (φ k) (ε (φ k) * x₀))) / (ε (φ k) * (1 + x₀)) ^ L =
          (((ε (φ k) * (1 + x₀)) ^ L) ^ 2 - schatten 2 (net (W (φ k) (ε (φ k) * x₀))) ^ 2) / (2 * (ε (φ k) * (1 + x₀)) ^ L) := by
        field_simp [hTLpos.ne']; ring
      have hnn : 0 ≤ (((ε (φ k) * (1 + x₀)) ^ L) ^ 2 - schatten 2 (net (W (φ k) (ε (φ k) * x₀))) ^ 2) / (2 * (ε (φ k) * (1 + x₀)) ^ L) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    linarith
  -- Uniform bound on `schatten 2 (net (W (φ k) t) - (t + ε (φ k)) ^ L • topPair U V)` for `ε (φ k) * x₀ ≤ t` and `(t + ε (φ k)) ^ L ≤ d`
  have hmid_bound : ∀ᶠ k in atTop, ∀ t : ℝ, ε (φ k) * x₀ ≤ t → (t + ε (φ k)) ^ L ≤ d →
      schatten 2 (net (W (φ k) t) - (t + ε (φ k)) ^ L • topPair U V) ≤ η / 4 := by
    filter_upwards [hpot_x0] with k hpk t ht_lo ht_hi
    have hεk := hε_pos (φ k)
    have ht0 : 0 ≤ t := (mul_nonneg hεk.le hx₀_pos.le).trans ht_lo
    have hTpos : 0 < t + ε (φ k) := by linarith
    have hmono := full_flow_monotone hL hp hpL M hunit hεk (hW (φ k)) (hW0 (φ k))
      (mul_nonneg hεk.le hx₀_pos.le) ht0 ht_lo
    have hge : s₁ - 2 * δ ≤ pot M 1 (W (φ k) t) / (t + ε (φ k)) ^ L + (t + ε (φ k)) ^ L / 2 := hpk.trans hmono
    set T := t + ε (φ k)
    set Q := (T ^ L)⁻¹ • net (W (φ k) t)
    have hTLpos : 0 < T ^ L := pow_pos hTpos L
    have hP1 : schatten 1 (net (W (φ k) t)) ≤ T ^ L := by
      have hG := flow_iff_gflow.1 (hW (φ k))
      have hS := hG.speed hp1
      have hdiv_le : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hL0.ne'])) (Or.inl (ENNReal.natCast_ne_top L)), one_mul]
        exact_mod_cast hpL
      have hdiv_ne0 : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0 := by simp [hp0, ENNReal.div_eq_zero_iff]
      refine (schatten_le_schatten_of_le hdiv_ne0 (by norm_num) hdiv_le _).trans ((schatten_net_le hL0 hp0 _).trans ?_)
      calc ∏ l, schatten p (lay (W (φ k) t) l) ≤ ∏ _l : Fin L, T := Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
            have h1 := hS.schatten_le hp1 le_rfl ht0 l
            have h2 : lay (W (φ k) 0) l = ε (φ k) • lay Wbar l := by rw [hW0]; rfl
            rw [h2, schatten_smul hp0 hεk.le] at h1
            have h3 := mul_le_of_le_one_right hεk.le (hunit l)
            linarith
        _ = T ^ L := by simp
    have hQ1 : schatten 1 Q ≤ 1 := by
      rw [schatten_smul (by norm_num) (inv_nonneg.2 hTLpos.le), inv_mul_le_iff₀ hTLpos, mul_one]; exact hP1
    have hQ2 : schatten 2 Q ≤ 1 := (schatten_le_schatten_of_le (by norm_num) (by norm_num) (by norm_num) Q).trans hQ1
    have halign : s₁ - 2 * δ ≤ frob (U * Matrix.diagonal ![s₁, s₂] * Vᵀ) Q + (T ^ L / 2) * (1 - schatten 2 Q ^ 2) := by
      rw [← hM]
      have hQ_frob : frob M Q = frob M (net (W (φ k) t)) / T ^ L := by rw [frob_smul_right, inv_mul_eq_div]
      have hQ_s2 : schatten 2 Q = schatten 2 (net (W (φ k) t)) / T ^ L := by
        rw [schatten_smul (by norm_num) (inv_nonneg.2 hTLpos.le), inv_mul_eq_div]
      rw [hQ_frob, hQ_s2]
      rw [pot, frob_self_eq_sq] at hge
      have e1 : frob M (net (W (φ k) t)) / T ^ L + T ^ L / 2 * (1 - (schatten 2 (net (W (φ k) t)) / T ^ L) ^ 2) =
          (frob M (net (W (φ k) t)) - 1 / 2 * schatten 2 (net (W (φ k) t)) ^ 2) / T ^ L + T ^ L / 2 := by
        field_simp [hTLpos.ne']; ring
      linarith
    have halg := full_flow_algebra h12 h2 hTLpos.le ht_hi hδpos hδ_lt hU hV hQ1 hQ2 halign
    have hscale : schatten 2 (net (W (φ k) t) - T ^ L • topPair U V) = T ^ L * schatten 2 (Q - topPair U V) := by
      have : net (W (φ k) t) - T ^ L • topPair U V = T ^ L • (Q - topPair U V) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hTLpos.ne', one_smul]
      rw [this, schatten_smul (by norm_num) hTLpos.le]
    rw [hscale]
    have hsq : (T ^ L * schatten 2 (Q - topPair U V)) ^ 2 ≤ (η / 4) ^ 2 := by
      rw [mul_pow]
      calc (T ^ L) ^ 2 * schatten 2 (Q - topPair U V) ^ 2
          ≤ d ^ 2 * (2 * max (4 * δ / d) (√(8 * δ / d))) :=
            mul_le_mul (pow_le_pow_left₀ hTLpos.le ht_hi 2) halg (sq_nonneg _) (sq_nonneg d)
        _ = 2 * d ^ 2 * max (4 * δ / d) (√(8 * δ / d)) := by ring
        _ ≤ (η / 4) ^ 2 := hδ_alg
    nlinarith [mul_nonneg hTLpos.le (schatten_nonneg 2 (Q - topPair U V))]
  set R_all : ℝ := ‖Wbar‖ + layBound h * tEnd + 1
  obtain ⟨Klip, hKlip, hlip_net⟩ := net_lip_on_ball (h := h) R_all (by have := layBound_nonneg h; positivity)
  -- Uniformly small error terms as `k → ∞`
  have hP1_s2 : schatten 2 (topPair U V) = 1 := by
    rw [schatten_two]
    have hP1 : topPair U V = dec (Matrix.of fun i (_ : Fin 1) => U i 0) (fun _ => 1) (Matrix.of fun j (_ : Fin 1) => V j 0) := by
      ext i j; simp [topPair, dec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hU0 : (Matrix.of fun i (_ : Fin 1) => U i 0)ᵀ * (Matrix.of fun i (_ : Fin 1) => U i 0) = 1 := by
      ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply] using congrFun (congrFun hU 0) 0
    have hV0 : (Matrix.of fun j (_ : Fin 1) => V j 0)ᵀ * (Matrix.of fun j (_ : Fin 1) => V j 0) = 1 := by
      ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply] using congrFun (congrFun hV 0) 0
    rw [hP1, frob_dec_same hU0 hV0]; simp
  have hev_small : ∀ᶠ k in atTop,
      ε (φ k) ≤ 1 ∧
      ε (φ k) * (1 + x₀) < tEnd ∧
      2 * (ε (φ k) * (1 + x₀)) ^ L < η ∧
      ((tEnd + ε (φ k)) ^ L - tEnd ^ L) < η / 4 ∧
      (tEnd ^ L - (tEnd - ε (φ k)) ^ L) < η / 4 ∧
      Klip * layBound h * ε (φ k) < η / 4 := by
    have c1 := (tendsto_order.1 hεφ0).2 1 one_pos
    have c2t : Tendsto (fun k => ε (φ k) * (1 + x₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ε (φ k) * (1 + x₀)) atTop (𝓝 (0 * (1 + x₀))) := hεφ0.mul_const (1 + x₀)
      rwa [zero_mul] at h1
    have c2 := (tendsto_order.1 c2t).2 tEnd htEnd_pos
    have c3t : Tendsto (fun k => 2 * (ε (φ k) * (1 + x₀)) ^ L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => 2 * (ε (φ k) * (1 + x₀)) ^ L) atTop (𝓝 (2 * (0 : ℝ) ^ L)) :=
        (c2t.pow L).const_mul 2
      rwa [zero_pow hL0.ne', mul_zero] at h1
    have c3 := (tendsto_order.1 c3t).2 η hη
    have c4 : Tendsto (fun k => (tEnd + ε (φ k)) ^ L - tEnd ^ L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => (tEnd + ε (φ k)) ^ L - tEnd ^ L) atTop (𝓝 ((tEnd + 0) ^ L - tEnd ^ L)) :=
        ((tendsto_const_nhds.add hεφ0).pow L).sub_const (tEnd ^ L)
      rwa [add_zero, sub_self] at h1
    have c5 : Tendsto (fun k => tEnd ^ L - (tEnd - ε (φ k)) ^ L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => tEnd ^ L - (tEnd - ε (φ k)) ^ L) atTop (𝓝 (tEnd ^ L - (tEnd - 0) ^ L)) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.sub hεφ0).pow L)
      rwa [sub_zero, sub_self] at h1
    have c6t : Tendsto (fun k => Klip * layBound h * ε (φ k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => Klip * layBound h * ε (φ k)) atTop (𝓝 (Klip * layBound h * 0)) :=
        hεφ0.const_mul (Klip * layBound h)
      rwa [mul_zero] at h1
    have c6 := (tendsto_order.1 c6t).2 (η / 4) (by positivity)
    filter_upwards [c1, c2, c3, (tendsto_order.1 c4).2 (η / 4) (by positivity),
      (tendsto_order.1 c5).2 (η / 4) (by positivity), c6] with k a1 a2 a3 a4 a5 a6
    exact ⟨a1.le, a2, a3, a4, a5, a6⟩
  -- Pick one large `k` where both `hmid_bound` and `hev_small` hold, and contradict `hη_lt (φ k)`
  obtain ⟨k, hmid, hε1, hε_end, h_early, h_pow_plus, h_pow_minus, h_lip⟩ := (hmid_bound.and hev_small).exists
  have hcontra := hη_lt (φ k)
  set t := τ (φ k)
  have ht0 : 0 ≤ t := hτ0 (φ k)
  have htE : t ≤ tEnd := hτE (φ k)
  have hεk : 0 < ε (φ k) := hε_pos (φ k)
  have hpow_diff : ∀ s : ℝ, 0 ≤ s → s ≤ tEnd → (s + ε (φ k)) ^ L - s ^ L ≤ (tEnd + ε (φ k)) ^ L - tEnd ^ L := by
    intro s hs hsE
    have hd : ∀ u : ℝ, HasDerivAt (fun x => (x + ε (φ k)) ^ L - x ^ L)
        ((L : ℝ) * (u + ε (φ k)) ^ (L - 1) - (L : ℝ) * u ^ (L - 1)) u := fun u =>
      ((((hasDerivAt_id u).add_const (ε (φ k))).pow L).congr_deriv (by simp)).sub (hasDerivAt_pow L u)
    have hmono : MonotoneOn (fun x => (x + ε (φ k)) ^ L - x ^ L) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [interior_Ici] at hu
      rw [(hd u).deriv]
      have h1 : u ^ (L - 1) ≤ (u + ε (φ k)) ^ (L - 1) := pow_le_pow_left₀ hu.le (by linarith) (L - 1)
      nlinarith [show (0 : ℝ) ≤ L from L.cast_nonneg]
    exact hmono hs htEnd_pos.le hsE
  -- Case 1: `t ≤ ε (φ k) * x₀`
  by_cases hc1 : t ≤ ε (φ k) * x₀
  · have hP_le : schatten 2 (net (W (φ k) t)) ≤ (ε (φ k) * (1 + x₀)) ^ L := by
      have hG := flow_iff_gflow.1 (hW (φ k))
      have hS := hG.speed hp1
      have hdiv_le : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hL0.ne'])) (Or.inl (ENNReal.natCast_ne_top L)), one_mul]
        exact_mod_cast hpL
      have hdiv_ne0 : (p : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0 := by simp [hp0, ENNReal.div_eq_zero_iff]
      refine (schatten_le_schatten_of_le hdiv_ne0 (by norm_num) (hdiv_le.trans (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _).trans ?_
      refine (schatten_net_le hL0 hp0 _).trans ?_
      calc ∏ l, schatten p (lay (W (φ k) t) l) ≤ ∏ _l : Fin L, (ε (φ k) * (1 + x₀)) :=
            Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
              have h1 := hS.schatten_le hp1 le_rfl ht0 l
              have h2 : lay (W (φ k) 0) l = ε (φ k) • lay Wbar l := by rw [hW0]; rfl
              rw [h2, schatten_smul hp0 hεk.le] at h1
              have h3 := mul_le_of_le_one_right hεk.le (hunit l)
              linarith
        _ = (ε (φ k) * (1 + x₀)) ^ L := by simp
    have htri := schatten_sub_le (p := 2) (by norm_num) (net (W (φ k) t)) (t ^ L • topPair U V)
    rw [schatten_smul (by norm_num) (pow_nonneg ht0 L), hP1_s2, mul_one] at htri
    have htL_le : t ^ L ≤ (ε (φ k) * (1 + x₀)) ^ L := pow_le_pow_left₀ ht0 (by linarith) L
    linarith
  -- Case 2: `ε (φ k) * x₀ < t` and `(t + ε (φ k)) ^ L ≤ d`
  · push Not at hc1
    by_cases hc2 : (t + ε (φ k)) ^ L ≤ d
    · have hm := hmid t hc1.le hc2
      have htri : schatten 2 (net (W (φ k) t) - t ^ L • topPair U V) ≤
          schatten 2 (net (W (φ k) t) - (t + ε (φ k)) ^ L • topPair U V) +
            schatten 2 (((t + ε (φ k)) ^ L - t ^ L) • topPair U V) := by
        have e : net (W (φ k) t) - t ^ L • topPair U V =
            (net (W (φ k) t) - (t + ε (φ k)) ^ L • topPair U V) + ((t + ε (φ k)) ^ L - t ^ L) • topPair U V := by
          rw [sub_smul]; abel
        rw [e]; exact schatten_add_le (by norm_num) _ _
      have hdiff_nn : 0 ≤ (t + ε (φ k)) ^ L - t ^ L := sub_nonneg.2 (pow_le_pow_left₀ ht0 (by linarith) L)
      rw [schatten_smul (by norm_num) hdiff_nn, hP1_s2, mul_one] at htri
      have hpd := hpow_diff t ht0 htE
      linarith
    -- Case 3: `t ≤ tEnd` and `d < (t + ε (φ k)) ^ L`
    · push Not at hc2
      set s := tEnd - ε (φ k) with hsdef
      have hs_ge : ε (φ k) * x₀ ≤ s := by linarith
      have hs_le_t : s ≤ t := by
        by_contra hlt
        have h1 : t + ε (φ k) < tEnd := by linarith
        have h2 : (t + ε (φ k)) ^ L < tEnd ^ L := pow_lt_pow_left₀ h1 (by linarith) hL0.ne'
        linarith [htEnd_L]
      have hs_hi : (s + ε (φ k)) ^ L ≤ d := by rw [hsdef, sub_add_cancel, htEnd_L]
      have hm := hmid s hs_ge hs_hi
      rw [hsdef, sub_add_cancel] at hm
      -- Bound `schatten 2 (net (W (φ k) t) - net (W (φ k) s))` via Lipschitz continuity of `net`
      have hS := (flow_iff_gflow.1 (hW (φ k))).speed hp1
      have hW_norm : ∀ u : ℝ, 0 ≤ u → u ≤ tEnd → ‖W (φ k) u‖ ≤ R_all := fun u hu0 huE => by
        have h1 := hS.norm_sub_le hp0 le_rfl hu0
        rw [sub_zero, hW0] at h1
        have h2 := norm_le_norm_add_norm_sub' (W (φ k) u) (ε (φ k) • Wbar)
        rw [norm_smul, Real.norm_of_nonneg hεk.le] at h2
        have h3 : ε (φ k) * ‖Wbar‖ ≤ ‖Wbar‖ := mul_le_of_le_one_left (norm_nonneg _) hε1
        have h4 : layBound h * u ≤ layBound h * tEnd := mul_le_mul_of_nonneg_left huE (layBound_nonneg h)
        linarith
      have hnet_diff : schatten 2 (net (W (φ k) t) - net (W (φ k) s)) ≤ Klip * layBound h * ε (φ k) := by
        have hs0 : 0 ≤ s := (mul_nonneg hεk.le hx₀_pos.le).trans hs_ge
        have h1 := hlip_net (W (φ k) t) (W (φ k) s) (hW_norm t ht0 htE) (hW_norm s hs0 (hs_le_t.trans htE))
        have h2 := hS.norm_sub_le hp0 hs0 hs_le_t
        have h3 : t - s ≤ ε (φ k) := by linarith
        have h4 : layBound h * (t - s) ≤ layBound h * ε (φ k) := mul_le_mul_of_nonneg_left h3 (layBound_nonneg h)
        nlinarith [hKlip]
      have htri : schatten 2 (net (W (φ k) t) - t ^ L • topPair U V) ≤
          schatten 2 (net (W (φ k) t) - net (W (φ k) s)) +
            schatten 2 (net (W (φ k) s) - tEnd ^ L • topPair U V) +
            schatten 2 ((tEnd ^ L - t ^ L) • topPair U V) := by
        have e : net (W (φ k) t) - t ^ L • topPair U V =
            ((net (W (φ k) t) - net (W (φ k) s)) + (net (W (φ k) s) - tEnd ^ L • topPair U V)) +
              (tEnd ^ L - t ^ L) • topPair U V := by
          rw [sub_smul]; abel
        rw [e]
        exact (schatten_add_le (by norm_num) _ _).trans (add_le_add (schatten_add_le (by norm_num) _ _) le_rfl)
      have htEnd_sub_nn : 0 ≤ tEnd ^ L - t ^ L := sub_nonneg.2 (pow_le_pow_left₀ ht0 htE L)
      rw [schatten_smul (by norm_num) htEnd_sub_nn, hP1_s2, mul_one] at htri
      have hs0 : 0 ≤ s := (mul_nonneg hεk.le hx₀_pos.le).trans hs_ge
      have htL_ge : s ^ L ≤ t ^ L := pow_le_pow_left₀ hs0 hs_le_t L
      linarith

/-- Singular-value computation for the final residual in Theorem 3, used in `Main.small_starts_learn_top`. -/
theorem sval_residual_end {m n : ℕ} {s₂ : ℝ} (h2 : 0 < s₂)
    {U : Matrix (Fin m) (Fin 2) ℝ} {V : Matrix (Fin n) (Fin 2) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (i : ℕ) :
    sval (s₂ • (U * Vᵀ)) i = if i < 2 then s₂ else 0 := by
  have h1 : s₂ • (U * Vᵀ) = dec U (fun _ : Fin 2 => s₂) V := by
    have : (Matrix.diagonal fun _ : Fin 2 => s₂) = s₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [dec, this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h1, sval_dec hU hV (fun _ => h2.le) (fun _ _ _ => le_rfl)]
  by_cases hi : i < 2
  · simp [hi]
  · simp [hi]

end FullFlowMain

end SchattenSteepestFlowDeepLinearNetworksEscapes
