/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenSteepestFlowDeepLinearNetworksEscapes.Regular
public import SchattenSteepestFlowDeepLinearNetworksEscapes.AlignMax
public import SchattenSteepestFlowDeepLinearNetworksEscapes.Smooth

/-!
# Limits of the product along the early flow

If `W(t) / t` approaches a compact set of critical weights, then `P(W(t)) / t ^ L` approaches the products of
its members. This gives Theorem 2 of the written proof, and the products of the critical weights of rank one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem tendsto_of_approaches {X : Type*} [TopologicalSpace X] {γ : ℝ → Layers h} {S : Set (Layers h)} (hγ : Approaches γ S)
    {f : Layers h → X} {x : X} (hf : ∀ y ∈ S, ContinuousAt f y ∧ f y = x) : Tendsto (fun t => f (γ t)) atTop (𝓝 x) := by
  refine tendsto_nhds.2 fun O hO hx => ?_
  have h1 : S ⊆ interior (f ⁻¹' O) := fun y hy => mem_interior_iff_mem_nhds.2
    ((hf y hy).1.preimage_mem_nhds (hO.mem_nhds (by rw [(hf y hy).2]; exact hx)))
  filter_upwards [hγ _ isOpen_interior h1] with t ht using interior_subset (s := f ⁻¹' O) ht

theorem net_scaled (W : Layers h) (t : ℝ) : (t ^ L)⁻¹ • net W = net (t⁻¹ • W) := by
  rw [net_smul, inv_pow]

theorem tendsToSet_of_approaches {γ : ℝ → Layers h} {S : Set (Layers h)} (hγ : Approaches γ S)
    {B : Set (Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)} (hB : ∀ y ∈ S, net y ∈ B) : TendsToSet (fun t => net (γ t)) B := by
  intro η hη
  set O : Set (Layers h) := ⋃ y ∈ S, {W | schatten 2 (net W - net y) < η} with hO
  have h1 : IsOpen O := isOpen_biUnion fun y _ => isOpen_lt ((continuous_schatten (by norm_num)).comp
    (continuous_net.sub continuous_const)) continuous_const
  have h2 : S ⊆ O := fun y hy => mem_iUnion₂.2 ⟨y, hy, by
    change schatten 2 (net y - net y) < η
    rw [sub_self, schatten_zero (by norm_num)]; exact hη⟩
  filter_upwards [hγ O h1 h2] with t ht
  obtain ⟨y, hy, h3⟩ := mem_iUnion₂.1 ht
  exact ⟨net y, hB y hy, h3⟩

theorem frame_norm {m : ℕ} {Q : Matrix (Fin m) (Fin 1) ℝ} (hQ : Qᵀ * Q = 1) : (fun i => Q i 0) ⬝ᵥ (fun i => Q i 0) = 1 := by
  have := congrFun (congrFun hQ 0) 0
  simpa [Matrix.mul_apply, dotProduct] using this

theorem dec_single {m n : ℕ} (Q : Matrix (Fin m) (Fin 1) ℝ) (Q' : Matrix (Fin n) (Fin 1) ℝ) (a : Fin 1 → ℝ) :
    dec Q a Q' = a 0 • Matrix.vecMulVec (fun i => Q i 0) (fun i => Q' i 0) := by
  ext i j
  simp only [dec, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Fin.isValue, Matrix.diagonal_apply_eq]
  ring

theorem frame_pair {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {d : Fin 1 → ℝ} {Q : Matrix (Fin m) (Fin 1) ℝ} {Q' : Matrix (Fin n) (Fin 1) ℝ}
    (h1 : M * Q' = Q * Matrix.diagonal d) : M *ᵥ (fun i => Q' i 0) = d 0 • fun i => Q i 0 := by
  funext i
  have := congrFun (congrFun h1 i) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.diagonal_apply_eq] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, this]
  ring

/-- Lemma 1.2 (1) and (2): what the critical weights of a given level look like. -/
theorem level_cases (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {y : Layers h}
    (hy : y ∈ levelSet p M c) (hc1 : p < L → sval M 0 ≤ c) (hc2 : p = L → c = sval M 0 ∧ sval M 1 < sval M 0) (hpL : p ≤ L) :
    ∃ (a : Fin (h (Fin.last L)) → ℝ) (b : Fin (h 0) → ℝ), a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ M *ᵥ b = c • a ∧ Mᵀ *ᵥ a = c • b ∧
      net y = Matrix.vecMulVec a b := by
  obtain ⟨k, σ, Q, e, hk, hσ, hs, rfl, hQ, he⟩ := level_form hL hp hy
  have hc := level_pos hL hp hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hle : ∀ i, sval M (e i) ≤ sval M 0 := fun i => sval_antitone M (Nat.zero_le _)
  have hσ1 : ∀ i, σ i ≤ 1 := fun i => by
    by_contra h1
    have h2 := Finset.single_le_sum (f := fun i => σ i ^ (p : ℝ)) (fun j _ => (Real.rpow_pos_of_pos (hσ j) _).le) (Finset.mem_univ i)
    rw [hs] at h2
    exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 h1) hp0))
  have hk1 : k = 1 := by
    by_contra hk1
    have h2k : 2 ≤ k := by omega
    rcases hpL.lt_or_eq with h1 | h1
    · have h2 : σ ⟨0, hk⟩ < 1 := by
        refine lt_of_le_of_ne (hσ1 _) fun h3 => ?_
        have h4 := Finset.add_le_sum (f := fun i => σ i ^ (p : ℝ)) (fun j _ => (Real.rpow_pos_of_pos (hσ j) _).le)
          (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (Finset.mem_univ (⟨1, h2k⟩ : Fin k)) (by simp)
        rw [hs, h3, Real.one_rpow] at h4
        linarith [Real.rpow_pos_of_pos (hσ ⟨1, h2k⟩) (p : ℝ)]
      have h3 : 1 < σ ⟨0, hk⟩ ^ ((p : ℝ) - L) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hσ _) h2 (by
        have : (p : ℝ) < L := by exact_mod_cast h1
        linarith)
      have h4 := he ⟨0, hk⟩
      nlinarith [hle ⟨0, hk⟩, hc1 h1]
    · obtain ⟨h2, h3⟩ := hc2 h1
      have h4 : ∀ i, sval M (e i) = sval M 0 := fun i => by
        rw [he i, h2, show ((p : ℝ) - L) = 0 by rw [h1]; simp, Real.rpow_zero, mul_one]
      have h5 : ∀ i, (e i : ℕ) = 0 := fun i => by
        by_contra h6
        have := sval_antitone M (show 1 ≤ (e i : ℕ) by omega)
        rw [h4 i] at this
        exact absurd this (not_le.2 h3)
      have h6 : (⟨0, hk⟩ : Fin k) = ⟨1, h2k⟩ := e.injective (Fin.ext (by rw [h5, h5]))
      exact absurd (congrArg Fin.val h6) (by simp)
  subst hk1
  have hσ0 : σ 0 = 1 := by
    rw [Fin.sum_univ_one] at hs
    have h2 : (σ 0 ^ (p : ℝ)) ^ (1 / (p : ℝ)) = 1 ^ (1 / (p : ℝ)) := by rw [hs]
    rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h2
  refine ⟨fun i => Q (Fin.last L) i 0, fun i => Q 0 i 0, frame_norm (hQ.1 _), frame_norm (hQ.1 _), ?_, ?_, ?_⟩
  · rw [frame_pair hQ.2.1, hσ0, Real.one_rpow, mul_one]
  · rw [frame_pair hQ.2.2, hσ0, Real.one_rpow, mul_one]
  · rw [net_diag hL hQ.1, dec_single]
    simp only [hσ0, Finset.prod_const_one, one_smul]

/-- A matrix is determined by a frame of singular vectors that uses all its singular values. -/
theorem eq_dec_of_frame {m n r : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {k : ℕ} {d : Fin k → ℝ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) (h2 : Mᵀ * A = B * Matrix.diagonal d) {e : Fin k → Fin r} (he : Function.Bijective e) (hs : ∀ i, s (e i) = d i) :
    M = dec A d B := by
  have h1 : frob M (dec A d B) = ∑ i, d i * d i := by
    rw [dec, frob_mul_right, Matrix.transpose_transpose, ← frob_transpose, Matrix.transpose_mul]
    have : frob (Bᵀ * Mᵀ) (A * Matrix.diagonal d)ᵀ = frob (Bᵀ * Mᵀ) (A * Matrix.diagonal d)ᵀ := rfl
    rw [Matrix.transpose_mul, frob_mul_right, Matrix.transpose_transpose, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hB, Matrix.one_mul]
    simp [frob, Matrix.trace, Matrix.diagonal_mul_diagonal]
  have h3 : frob M M = ∑ i, s i * s i := by
    have := hM.2.2.2.2
    have h4 : M = dec U s V := this
    conv_lhs => rw [h4]
    exact frob_dec_same hM.1 hM.2.1 s s
  have h4 : ∑ i, s i * s i = ∑ i, d i * d i := by
    rw [← he.sum_comp]; simp only [hs]
  have h5 : frob (M - dec A d B) (M - dec A d B) = 0 := by
    rw [frob_sub_self, h1, h3, h4, frob_dec_same hA hB]; ring
  exact sub_eq_zero.1 (frob_self_eq_zero.1 h5)

theorem antitone_pair {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) : Antitone ![s₁, s₂] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem compactSVD_pair {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) (h2 : 0 < s₂) {U : Matrix (Fin m) (Fin 2) ℝ}
    {V : Matrix (Fin n) (Fin 2) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ) :
    IsCompactSVD M U ![s₁, s₂] V :=
  ⟨hU, hV, antitone_pair h12, fun i => by fin_cases i <;> simp <;> linarith, hM⟩

theorem frame_width {m k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} (hU : Uᵀ * U = 1) : k ≤ m := by
  have h1 := Matrix.rank_mul_le_right Uᵀ U
  rw [hU, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1.trans ((Matrix.rank_le_card_height U).trans_eq (Fintype.card_fin m))

theorem pair_widths (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : ∀ k, 2 ≤ h k := by
  intro k
  by_cases h1 : k = 0
  · subst h1; exact frame_width hV
  · by_cases h2 : k = Fin.last L
    · subst h2; exact frame_width hU
    · exact hw k h1 h2

/-- The limit matrix of Theorem 2, from the critical weights with alignment above `s_1`. -/
theorem level_net_two (hL : 0 < L) {p : ℝ≥0} (hp : L < p) (hp1 : 1 < p) {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : IsCompactSVD M U ![s₁, s₂] V) {c : ℝ} (hc : s₁ < c) {y : Layers h}
    (hy : y ∈ levelSet p M c) : net y = rankTwoLimit L p s₁ s₂ U V := by
  have hpos := level_pos hL hp1 hy
  obtain ⟨k, σ, Q, hk, hσ, hs, hyQ, hQ⟩ := critical_diag hL hp1 hy.1
  have hal : frob M (net y) = c := (criticalSet_align hL (coe_gt hp1) hy.1).symm.trans hy.2
  rw [hal] at hQ
  set d : Fin k → ℝ := fun i => c * σ i ^ ((p : ℝ) - L) with hd
  have hdpos : ∀ i, 0 < d i := fun i => mul_pos hpos (Real.rpow_pos_of_pos (hσ i) _)
  obtain ⟨e, he⟩ := frame_index hM hdpos hQ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp1
  have hpL : (0 : ℝ) < p - L := sub_pos.2 (by exact_mod_cast hp)
  have hk2 : k = 2 := by
    have h3 : k ≤ 2 := by simpa using Fintype.card_le_of_embedding e
    by_contra h4
    have h5 : k = 1 := by omega
    subst h5
    rw [Fin.sum_univ_one] at hs
    have h6 : σ 0 = 1 := by
      have h2 : (σ 0 ^ (p : ℝ)) ^ (1 / (p : ℝ)) = 1 ^ (1 / (p : ℝ)) := by rw [hs]
      rwa [← Real.rpow_mul (hσ 0).le, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at h2
    have h7 := he 0
    simp only [hd, h6, Real.one_rpow, mul_one] at h7
    have h8 : (![s₁, s₂] : Fin 2 → ℝ) (e 0) ≤ s₁ := by
      have := antitone_pair h12 (Fin.zero_le (e 0)); simpa using this
    linarith
  subst hk2
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.1 e.injective
  have hMd := eq_dec_of_frame hM (hQ.1 _) (hQ.1 _) hQ.2.2 hbij he
  -- entries of `σ`
  have hσe : ∀ i, σ i = (d i / c) ^ (1 / ((p : ℝ) - L)) := fun i => by
    rw [hd]; simp only
    rw [mul_div_cancel_left₀ _ hpos.ne', ← Real.rpow_mul (hσ i).le, mul_one_div_cancel hpL.ne', Real.rpow_one]
  have hσL : ∀ i, σ i ^ L = c ^ (-((L : ℝ) / (p - L))) * d i ^ ((L : ℝ) / (p - L)) := fun i => by
    rw [hσe i, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos (hdpos i) hpos).le, one_div_mul_eq_div, Real.div_rpow (hdpos i).le hpos.le,
      Real.rpow_neg hpos.le, div_eq_inv_mul]
  have hσp : ∀ i, σ i ^ (p : ℝ) = c ^ (-((p : ℝ) / (p - L))) * d i ^ ((p : ℝ) / (p - L)) := fun i => by
    rw [hσe i, ← Real.rpow_mul (div_pos (hdpos i) hpos).le, one_div_mul_eq_div, Real.div_rpow (hdpos i).le hpos.le,
      Real.rpow_neg hpos.le, div_eq_inv_mul]
  have hsum : s₁ ^ ((p : ℝ) / (p - L)) + s₂ ^ ((p : ℝ) / (p - L)) = c ^ ((p : ℝ) / (p - L)) := by
    have h3 : ∑ i, d i ^ ((p : ℝ) / (p - L)) = s₁ ^ ((p : ℝ) / (p - L)) + s₂ ^ ((p : ℝ) / (p - L)) := by
      have h4 := hbij.sum_comp fun j => (![s₁, s₂] : Fin 2 → ℝ) j ^ ((p : ℝ) / (p - L))
      simp only [he] at h4
      rw [h4]; simp
    rw [← h3]
    simp only [hσp, ← Finset.mul_sum] at hs
    rw [Real.rpow_neg hpos.le] at hs
    have h5 := Real.rpow_pos_of_pos hpos ((p : ℝ) / (p - L))
    field_simp at hs
    exact hs
  have hscale : (s₁ ^ ((p : ℝ) / (p - L)) + s₂ ^ ((p : ℝ) / (p - L))) ^ (-((L : ℝ) / p)) = c ^ (-((L : ℝ) / (p - L))) := by
    rw [hsum, ← Real.rpow_mul hpos.le]
    congr 1
    field_simp
  have hf0 : (0 : ℝ) ^ ((L : ℝ) / (p - L)) = 0 := Real.zero_rpow (by positivity)
  have h3 : dec (Q (Fin.last L)) (fun i => d i ^ ((L : ℝ) / (p - L))) (Q 0) = dec U (fun i => ![s₁, s₂] i ^ ((L : ℝ) / (p - L))) V := by
    have a1 := sfun_dec (f := fun x => x ^ ((L : ℝ) / (p - L))) (hQ.1 (Fin.last L)) (hQ.1 0) (fun i => (hdpos i).le) hf0
    have a2 := sfun_dec (f := fun x => x ^ ((L : ℝ) / (p - L))) hM.1 hM.2.1 (fun i => (hM.2.2.2.1 i).le) hf0
    rw [← hMd] at a1
    have h4 : M = dec U ![s₁, s₂] V := hM.2.2.2.2
    rw [← h4] at a2
    rw [← a1, ← a2]
  rw [hyQ, net_diag hL hQ.1]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hσL]
  rw [dec_smul, h3, rankTwoLimit, hscale]
  congr 1

/-- The limit matrix of Theorem 2 has rank two. -/
theorem rank_rankTwoLimit {m n : ℕ} (L : ℕ) (p : ℝ) {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂) {U : Matrix (Fin m) (Fin 2) ℝ}
    {V : Matrix (Fin n) (Fin 2) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : (rankTwoLimit L p s₁ s₂ U V).rank = 2 := by
  have h3 : (0 : ℝ) < (s₁ ^ (p / (p - L)) + s₂ ^ (p / (p - L))) ^ (-(L / p)) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)) _
  have h4 : rankTwoLimit L p s₁ s₂ U V = dec U (fun i => (s₁ ^ (p / (p - L)) + s₂ ^ (p / (p - L))) ^ (-(L / p)) *
      ![s₁ ^ (L / (p - L)), s₂ ^ (L / (p - L))] i) V := by
    rw [dec_smul]; rfl
  rw [h4]
  refine rank_dec hU hV fun i => mul_ne_zero h3.ne' ?_
  fin_cases i
  · exact (Real.rpow_pos_of_pos h1 _).ne'
  · exact (Real.rpow_pos_of_pos h2 _).ne'

/-- The starts of Theorem 2 have positive measure. -/
theorem positive_starts (hL : 2 ≤ L) {p : ℝ≥0} (hp : L < p) {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : IsCompactSVD M U ![s₁, s₂] V) (hw : ∀ k, 2 ≤ h k) :
    ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧ ∀ w ∈ O, UnitStart p w ∧ s₁ < frob M (net w) := by
  have hL0 : 0 < L := by omega
  have hp1 : 1 < p := lt_trans (by exact_mod_cast hL) hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
  have hpL : (0 : ℝ) < p - L := sub_pos.2 (by exact_mod_cast hp)
  have hs1 : 0 < s₁ := h2.trans_le h12
  refine ⟨{w | (∀ l, schatten p (lay w l) < 1) ∧ s₁ < frob M (net w)}, ?_, ?_, fun w hw => ⟨fun l => (hw.1 l).le, hw.2⟩⟩
  · have h3 : IsOpen {w : Layers h | ∀ l, schatten p (lay w l) < 1} := by
      rw [show {w : Layers h | ∀ l, schatten p (lay w l) < 1} = ⋂ l, {w : Layers h | schatten p (lay w l) < 1} by ext; simp]
      exact isOpen_iInter_of_finite fun l => isOpen_lt (continuous_schatten_lay hp0 l) continuous_const
    exact h3.inter (isOpen_lt continuous_const (continuous_f M))
  · obtain ⟨y, hy, hyj⟩ := exists_critical_jmax hL hp1 two_pos hM hw
    have hj : s₁ < jmax L p M := by
      rw [jmax, ite_eq_left hp, hM.alignMax_eq]
      have ha : 0 < (p : ℝ) / (p - L) := div_pos (by linarith [show (0 : ℝ) ≤ L from L.cast_nonneg]) hpL
      have h3 : s₁ = (s₁ ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) := by
        rw [← Real.rpow_mul hs1.le, div_mul_div_cancel₀ hpL.ne', div_self (by linarith [show (0 : ℝ) ≤ L from L.cast_nonneg]), Real.rpow_one]
      conv_lhs => rw [h3]
      refine Real.rpow_lt_rpow (Real.rpow_pos_of_pos hs1 _).le ?_ (div_pos hpL (by linarith [show (0 : ℝ) ≤ L from L.cast_nonneg]))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [Real.rpow_pos_of_pos h2 ((p : ℝ) / (p - L))]
    have hf : frob M (net y) = jmax L p M := (criticalSet_align hL0 (coe_gt hp1) hy).symm.trans hyj
    have h4 : Tendsto (fun x : ℝ => x ^ L * jmax L p M) (𝓝[<] 1) (𝓝 (1 ^ L * jmax L p M)) :=
      ((continuous_pow L).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h5 := h4.eventually (lt_mem_nhds (show s₁ < 1 ^ L * jmax L p M by rwa [one_pow, one_mul]))
    obtain ⟨x, h6, h7, h8⟩ := (h5.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    refine ⟨x • y, fun l => ?_, ?_⟩
    · change schatten p (x • lay y l) < 1
      rw [schatten_smul hp0 h7.le, criticalSet_schatten hL0 (coe_gt hp1) hy, mul_one]; exact h8
    · rw [net_smul, frob_smul_right, hf]; exact h6

/-- Theorem 2 for one solution. -/
theorem rank_two_limit (hL : 2 ≤ L) {p : ℝ≥0} (hp : L < p) {s₁ s₂ : ℝ} (h12 : s₂ ≤ s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : IsCompactSVD M U ![s₁, s₂] V) {W : ℝ → Layers h} (hW : GFlow p M 0 W)
    (hs : UnitStart p (W 0)) (hf : s₁ < frob M (net (W 0))) :
    Tendsto (fun t : ℝ => (t ^ L)⁻¹ • net (W t)) atTop (𝓝 (rankTwoLimit L p s₁ s₂ U V)) := by
  have hL0 : 0 < L := by omega
  have hp1 : 1 < p := lt_trans (by exact_mod_cast hL) hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
  have hf0 : 0 < frob M (net (W 0)) := (h2.trans_le h12).trans hf
  obtain ⟨j, hj, hj1⟩ := hW.exists_align_limit hL0 (coe_gt hp1) le_rfl hf0
  have h3 : frob M (net (W 0)) ≤ align p M (W 0) := by
    have h4 := prod_schatten_pos hp0 hf0.ne'
    change _ ≤ frob M (net (W 0)) / ∏ l, schatten p (lay (W 0) l)
    rw [le_div_iff₀ h4]
    exact mul_le_of_le_one_right hf0.le (Finset.prod_le_one₀ (fun l _ => schatten_nonneg _ _) fun l _ => hs l)
  have h5 := hW.approaches hL0 (coe_gt hp1) le_rfl hf0 hj
  simp only [net_scaled]
  exact tendsto_of_approaches h5 fun y hy => ⟨continuous_net.continuousAt, level_net_two hL0 hp hp1 h12 h2 hM (hf.trans_le (h3.trans hj1)) hy⟩

end SchattenSteepestFlowDeepLinearNetworksEscapes
