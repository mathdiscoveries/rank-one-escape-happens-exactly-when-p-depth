/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SchattenSteepestFlowDeepLinearNetworksEscapes.TrapCrit

/-!
# The volume count at the second singular value

For `L ≥ 2`, hidden widths at least `2`, `1 < p ≤ L`, and a rank-two target `M = U diag(s₁, s₂) Vᵀ` with
`s₁ > s₂ > 0`, the starts admitting any early-flow solution for which `W(t) / t` approaches the critical
weights of alignment `s₂` form a Lebesgue null set.
Almost every start is regular. For each solution from a regular start that approaches these critical weights,
`ang_decay` and the estimates that replace Proposition 7.5 give eventual bounds: `ang = O(t ^ (-2 + η))` for
every `η > 0`, and `dsize = O(t ^ η)` for every `η > 0` if `p < L` (`dsize_shallow`), `dsize = O(1)` if `p = L`
(`dsize_critical`). For a fixed small `η`, common constants in these bounds and a common time from which they
hold, the weights at large time `t` lie in a union of rotated axis-aligned boxes indexed by a `δ`-net of the
product of unit spheres at the hidden layers. The orthogonal action preserves Lebesgue measure, the total volume decays
as `O(t⁻¹)`, and the volume-preserving sweep scheme pulls this bound back to the starting weights. This proves
Proposition 7.1 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenSteepestFlowDeepLinearNetworksEscapes

open Asymptotics

section Pullback
variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Pullback volume upper bound for arbitrary sets at a fixed time, extending `GoodSolution.pullback_null`
(replaces Lemma 4.1). -/
theorem pullback_measure_le {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (A : Set (Layers h)) {T : ℝ} (hT : 0 ≤ T) :
    volume {w : Layers h | (∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → Y T = Y' T) ∧
      ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ Y T ∈ A} ≤ volume A := by
  by_cases htop : volume A = ∞
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := haar_layers h
  have hreg : (volume : Measure (Layers h)).OuterRegular :=
    (Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (X := Layers h) volume).toOuterRegular
  obtain ⟨O, hAO, hO, hOε⟩ := A.exists_isOpen_lt_of_lt (μ := volume) (volume A + ε)
    (ENNReal.lt_add_right htop (ENNReal.coe_pos.2 hε).ne')
  set E : ℕ → Set (Layers h) := fun n => {w | sweepCurve p M n w T ∈ O}
  have hEm : ∀ n, volume (E n) = volume O := fun n =>
    (measurePreserving_orbit hp M (stp n) ⌊T / stp n⌋₊ (h := h)).measure_preimage hO.measurableSet.nullMeasurableSet
  have hsub : {w : Layers h | (∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → Y T = Y' T) ∧
      ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ Y T ∈ A} ⊆ ⋃ N : ℕ, ⋂ n ≥ N, E n := by
    rintro w ⟨huniq, Y, hY, hY0, hYA⟩
    have hlim : Tendsto (fun n => sweepCurve p M n w T) atTop (𝓝 (Y T)) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨φ, Y', hφ, hY', hY'0, h1⟩ := sweep_limit hp M hns w
      refine ⟨φ, ?_⟩
      rw [huniq Y Y' hY hY' hY0 hY'0]
      exact h1 T hT
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hO.mem_nhds (hAO hYA)))
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun N : ℕ => ⋂ n ≥ N, E n := fun a b hab x hx =>
    mem_iInter₂.2 fun n hn => mem_iInter₂.1 hx n (hab.trans hn)
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans ?_
  rw [hEm]; exact hOε.le

end Pullback

section OrthVolume
variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The orthogonal action `act g` as a linear equivalence on `Layers h`. -/
def actEquiv (g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ)
    (hg : ∀ j, (g j)ᵀ * g j = 1) : Layers h ≃ₗ[ℝ] Layers h where
  toFun := act g
  map_add' W W' := by
    funext l i j
    change (g l.succ * (lay W l + lay W' l) * (g l.castSucc)ᵀ) i j = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c W := by
    funext l i j
    change (g l.succ * (c • lay W l) * (g l.castSucc)ᵀ) i j = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  invFun := act (fun j => (g j)ᵀ)
  left_inv W := by
    funext l i j
    have hg' : ∀ j, g j * (g j)ᵀ = 1 := fun j => mul_eq_one_comm.1 (hg j)
    change ((g l.succ)ᵀ * (g l.succ * lay W l * (g l.castSucc)ᵀ) * g l.castSucc) i j = W l i j
    have h1 : (g l.succ)ᵀ * (g l.succ * lay W l * (g l.castSucc)ᵀ) * g l.castSucc = lay W l := by
      calc _ = ((g l.succ)ᵀ * g l.succ) * lay W l * ((g l.castSucc)ᵀ * g l.castSucc) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hg, hg, Matrix.one_mul, Matrix.mul_one]
    rw [h1]; rfl
  right_inv W := by
    funext l i j
    have hg' : ∀ j, g j * (g j)ᵀ = 1 := fun j => mul_eq_one_comm.1 (hg j)
    change (g l.succ * ((g l.succ)ᵀ * lay W l * g l.castSucc) * (g l.castSucc)ᵀ) i j = W l i j
    have h1 : g l.succ * ((g l.succ)ᵀ * lay W l * g l.castSucc) * (g l.castSucc)ᵀ = lay W l := by
      calc _ = (g l.succ * (g l.succ)ᵀ) * lay W l * (g l.castSucc * (g l.castSucc)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hg', hg', Matrix.one_mul, Matrix.mul_one]
    rw [h1]; rfl

/-- Uncurrying `Layers h` to a flat finite product `FlatIdx h → ℝ`. -/
abbrev FlatIdx (h : Fin (L + 1) → ℕ) : Type := (l : Fin L) × Fin (h l.succ) × Fin (h l.castSucc)

def flatEquiv (h : Fin (L + 1) → ℕ) : Layers h ≃ₗ[ℝ] (FlatIdx h → ℝ) where
  toFun W idx := W idx.1 idx.2.1 idx.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x l i j := x ⟨l, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flat_dot (X Y : Layers h) : flatEquiv h X ⬝ᵥ flatEquiv h Y = ipL h X Y := by
  rw [dotProduct, Fintype.sum_sigma, ipL_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type, frob_eq_sum]
  rfl

theorem det_orth_abs_one {ι : Type*} [Fintype ι] [DecidableEq ι] (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) : |LinearMap.det T| = 1 := by
  let b := Pi.basisFun ℝ ι
  set A := LinearMap.toMatrix b b T
  have hdet : LinearMap.det T = A.det := (LinearMap.det_toMatrix b T).symm
  have horth : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ k r, A r k = T (b k) r := fun k r => by
      simp [A, b]
    have h1 : ∑ r, Aᵀ i r * A r j = T (b i) ⬝ᵥ T (b j) := by
      rw [dotProduct]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.transpose_apply, hcol, hcol]
    rw [h1, hT]
    simp [b, dotProduct, Pi.single_apply, eq_comm]
  have hsq : A.det ^ 2 = 1 := by
    calc A.det ^ 2 = Aᵀ.det * A.det := by rw [sq, Matrix.det_transpose]
      _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
      _ = 1 := by rw [horth, Matrix.det_one]
  rw [hdet]
  have : |A.det| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith [abs_nonneg A.det]

/-- The orthogonal action `act g` preserves Lebesgue measure on `Layers h`. -/
theorem volume_preimage_act {g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ}
    (hg : ∀ j, (g j)ᵀ * g j = 1) (S : Set (Layers h)) :
    volume (act g ⁻¹' S) = volume S := by
  have := haar_layers h
  change volume (actEquiv g hg ⁻¹' S) = volume S
  rw [Measure.addHaar_preimage_linearEquiv volume (actEquiv g hg) S]
  have hg' : ∀ j, (g j)ᵀᵀ * (g j)ᵀ = 1 := fun j => by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (hg j)
  let e := flatEquiv h
  let T : (FlatIdx h → ℝ) →ₗ[ℝ] (FlatIdx h → ℝ) := e.toLinearMap.comp ((actEquiv g hg).symm.toLinearMap.comp e.symm.toLinearMap)
  have hdet : LinearMap.det (actEquiv g hg).symm.toLinearMap = LinearMap.det T := by
    simpa [T, LinearEquiv.conj_apply] using (LinearMap.det_conj (actEquiv g hg).symm.toLinearMap e).symm
  have horth : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y := fun x y => by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [flat_dot]
    have h1 : ∀ X Y : Layers h, ipL h (act (fun j => (g j)ᵀ) X) (act (fun j => (g j)ᵀ) Y) = ipL h X Y := fun X Y => by
      simp only [ipL_apply, lay_act]
      refine Finset.sum_congr rfl fun l _ => frob_conj (hg' _) (hg' _) _ _
    exact (h1 _ _).trans (by rw [← flat_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  rw [hdet, det_orth_abs_one T horth, ENNReal.ofReal_one, one_mul]

/-- The Lebesgue measure of an axis-aligned box in `Layers h`. -/
theorem volume_box (c r : Layers h) (hr : ∀ l i j, 0 ≤ r l i j) :
    volume {X : Layers h | ∀ l i j, X l i j ∈ Icc (c l i j - r l i j) (c l i j + r l i j)} =
      ∏ l, ∏ i, ∏ j, ENNReal.ofReal (2 * r l i j) := by
  have hset : {X : Layers h | ∀ l i j, X l i j ∈ Icc (c l i j - r l i j) (c l i j + r l i j)} =
      Set.univ.pi fun l => Set.univ.pi fun i => Set.univ.pi fun j => Icc (c l i j - r l i j) (c l i j + r l i j) := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [hset]
  change (Measure.pi fun l => Measure.pi fun i => Measure.pi fun j => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.volume_Icc]
  congr 1; ring

end OrthVolume

section SphereNet

/-- Lipschitz bound for vector normalisation, used in `exists_sphere_net`. -/
theorem nF_nrm_sub_le {d : ℕ} {y z : Col d} (hy : 1 ≤ nF y) (hz : 1 ≤ nF z) :
    nF (nrm y - nrm z) ≤ 2 * nF (y - z) := by
  have hy0 : 0 < nF y := by linarith
  have hz0 : 0 < nF z := by linarith
  have hsplit : nrm y - nrm z = (nF y)⁻¹ • (y - z) + ((nF y)⁻¹ - (nF z)⁻¹) • z := by
    rw [nrm, nrm, smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (nF_add _ _).trans ?_
  rw [nF_smul, nF_smul, abs_of_pos (inv_pos.2 hy0)]
  have h1 : (nF y)⁻¹ * nF (y - z) ≤ nF (y - z) :=
    mul_le_of_le_one_left (nF_nonneg _) (inv_le_one_of_one_le₀ hy)
  have h2 : |(nF y)⁻¹ - (nF z)⁻¹| * nF z ≤ nF (y - z) := by
    have e1 : (nF y)⁻¹ - (nF z)⁻¹ = (nF z - nF y) / (nF y * nF z) := by field_simp [hy0.ne', hz0.ne']
    rw [e1, abs_div, abs_of_pos (mul_pos hy0 hz0)]
    have e2 : |nF z - nF y| / (nF y * nF z) * nF z = |nF z - nF y| / nF y := by field_simp [hy0.ne', hz0.ne']
    rw [e2]
    have htri : |nF z - nF y| ≤ nF (y - z) := abs_le.2 ⟨by
      have := nF_add (y - z) z; rw [sub_add_cancel] at this; linarith, by
      have := nF_add (z - y) y; rw [sub_add_cancel, ← nF_neg (z - y), neg_sub] at this; linarith⟩
    exact (div_le_self (abs_nonneg _) hy).trans htri
  linarith

/-- Covering-number bound on the unit sphere, used in `volume_trapSet_tendsto_zero`. -/
theorem exists_sphere_net (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ S : Finset (Col d), (∀ q ∈ S, nF q = 1) ∧
        (S.card : ℝ) ≤ K * δ ^ (-((d - 1 : ℕ) : ℝ)) ∧
        ∀ x : Col d, nF x = 1 → ∃ q ∈ S, nF (x - q) ≤ δ := by
  classical
  refine ⟨2 * d * (4 * √d + 2) ^ (d - 1), by positivity, fun δ hδ hδ1 => ?_⟩
  set N : ℕ := Nat.ceil (4 * √d / δ) with hNdef
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have : 4 * √d / δ ≤ 0 := by rw [← Nat.cast_zero, ← h0]; exact Nat.le_ceil _
    have : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
    have : (0 : ℝ) < 4 * √d / δ := by positivity
    linarith
  have hNreal : 4 * √d / δ ≤ N := Nat.le_ceil _
  -- Index set: face `i₀ : Fin d`, sign `b : Bool`, and grid coordinates `c : Fin (d - 1) → Fin (N + 1)`
  let gval (k : Fin (N + 1)) : ℝ := -1 + 2 * (k : ℝ) / N
  let mkVec (i₀ : Fin d) (b : Bool) (c : Fin (d - 1) → Fin (N + 1)) : Col d :=
    Matrix.of fun i _ =>
      if hlt : (i : ℕ) < (i₀ : ℕ) then gval (c ⟨i, by omega⟩)
      else if heq : (i : ℕ) = (i₀ : ℕ) then (if b then 1 else -1)
      else gval (c ⟨(i : ℕ) - 1, by omega⟩)
  let F : Finset (Fin d × Bool × (Fin (d - 1) → Fin (N + 1))) := Finset.univ
  let S : Finset (Col d) := F.image fun p => nrm (mkVec p.1 p.2.1 p.2.2)
  have hmk_ge1 : ∀ i₀ b c, 1 ≤ nF (mkVec i₀ b c) := fun i₀ b c => by
    have h1 : |mkVec i₀ b c i₀ 0| ≤ nF (mkVec i₀ b c) := abs_entry_le_nF _ i₀ 0
    have h2 : mkVec i₀ b c i₀ 0 = if b then 1 else -1 := by
      simp [mkVec]
    rw [h2] at h1
    cases b <;> norm_num at h1 <;> exact h1
  refine ⟨S, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    refine nF_nrm fun h0 => ?_
    have := hmk_ge1 p.1 p.2.1 p.2.2
    rw [h0, nF_zero] at this; linarith
  · have hcard : S.card ≤ F.card := Finset.card_image_le
    have hFcard : F.card = d * (2 * (N + 1) ^ (d - 1)) := by
      simp [F, Fintype.card_prod, Fintype.card_pi]
    have hNle : (N : ℝ) + 1 ≤ (4 * √d + 2) / δ := by
      have h1 : (N : ℝ) < 4 * √d / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [add_div]; linarith
    calc (S.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      _ = 2 * d * ((N : ℝ) + 1) ^ (d - 1) := by rw [hFcard]; push_cast; ring
      _ ≤ 2 * d * ((4 * √d + 2) / δ) ^ (d - 1) := by gcongr
      _ = 2 * d * (4 * √d + 2) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by
          rw [div_pow, ← Real.rpow_natCast δ (d - 1), Real.rpow_neg hδ.le]; ring
  · intro x hx
    -- Pick a coordinate `i₀` maximizing `|x i 0|`
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |x i 0|) hne
    have hmax_pos : 0 < |x i₀ 0| := by
      by_contra h0
      have h1 : ∀ i : Fin d, x i 0 = 0 := fun i => abs_nonpos_iff.1 ((hi₀ i (Finset.mem_univ i)).trans (not_lt.1 h0))
      have h2 : x = 0 := by ext i j; fin_cases j; exact h1 i
      rw [h2, nF_zero] at hx; norm_num at hx
    set y : Col d := (|x i₀ 0|)⁻¹ • x with hydef
    have hy1 : 1 ≤ nF y := by
      have h1 : |y i₀ 0| ≤ nF y := abs_entry_le_nF _ i₀ 0
      rw [hydef, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hmax_pos), inv_mul_cancel₀ hmax_pos.ne'] at h1
      exact h1
    have hynrm : nrm y = x := by rw [hydef, nrm_smul (inv_pos.2 hmax_pos), nrm_of_unit hx]
    have hy_le : ∀ i : Fin d, |y i 0| ≤ 1 := fun i => by
      rw [hydef, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hmax_pos),
        inv_mul_eq_div, div_le_one hmax_pos]
      exact hi₀ i (Finset.mem_univ i)
    set b : Bool := decide (0 ≤ y i₀ 0)
    have hy_i0 : y i₀ 0 = if b then 1 else -1 := by
      have habs : |y i₀ 0| = 1 := by
        rw [hydef, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hmax_pos), inv_mul_cancel₀ hmax_pos.ne']
      by_cases hsign : 0 ≤ y i₀ 0
      · simp [b, hsign]; rw [abs_of_nonneg hsign] at habs; exact habs
      · simp [b, hsign]; rw [abs_of_neg (not_le.1 hsign)] at habs; linarith
    -- Quantize each coordinate `u ∈ [-1, 1]` to `gval k` within `2 / N`
    have hquant : ∀ u : ℝ, |u| ≤ 1 → ∃ k : Fin (N + 1), |u - gval k| ≤ 2 / N := fun u hu => by
      have hu1 : -1 ≤ u := (abs_le.1 hu).1
      have hu2 : u ≤ 1 := (abs_le.1 hu).2
      set t := (u + 1) / 2 * (N : ℝ) with ht
      have ht0 : 0 ≤ t := mul_nonneg (by linarith) (Nat.cast_nonneg N)
      have htN : t ≤ N := by
        have : (u + 1) / 2 ≤ 1 := by linarith
        nlinarith
      have hfloor_le : Nat.floor t ≤ N := Nat.floor_le_of_le htN
      refine ⟨⟨Nat.floor t, Nat.lt_succ_of_le hfloor_le⟩, ?_⟩
      have hf1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
      have hf2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have heq : u - gval ⟨Nat.floor t, Nat.lt_succ_of_le hfloor_le⟩ = 2 * (t - Nat.floor t) / N := by
        simp only [gval, ht]; field_simp [hN0.ne']; ring
      rw [heq, abs_div, abs_of_pos hN0, abs_mul, abs_of_pos two_pos, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hN0.le
    let idxOf (k : Fin (d - 1)) : Fin d := if hlt : (k : ℕ) < (i₀ : ℕ) then ⟨k, by omega⟩ else ⟨(k : ℕ) + 1, by omega⟩
    choose c hc using fun k : Fin (d - 1) => hquant (y (idxOf k) 0) (hy_le (idxOf k))
    refine ⟨nrm (mkVec i₀ b c), Finset.mem_image.2 ⟨⟨i₀, b, c⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [← hynrm]
    refine (nF_nrm_sub_le hy1 (hmk_ge1 i₀ b c)).trans ?_
    have hent : ∀ i : Fin d, |y i 0 - mkVec i₀ b c i 0| ≤ 2 / N := fun i => by
      simp only [mkVec, Matrix.of_apply]
      by_cases hlt : (i : ℕ) < (i₀ : ℕ)
      · rw [dite_eq_left hlt]
        have hi_lt : (i : ℕ) < d - 1 := by omega
        have hidx : idxOf ⟨i, hi_lt⟩ = i := by simp [idxOf, hlt]
        simpa [hidx] using hc ⟨i, hi_lt⟩
      · rw [dite_eq_right hlt]
        by_cases heq : (i : ℕ) = (i₀ : ℕ)
        · rw [dite_eq_left heq]
          have hi_eq : i = i₀ := Fin.ext heq
          rw [hi_eq, hy_i0, sub_self, abs_zero]; positivity
        · rw [dite_eq_right heq]
          have hi_gt : (i₀ : ℕ) < (i : ℕ) := by omega
          have hi_lt : (i : ℕ) < d := i.2
          have hm_lt : (i : ℕ) - 1 < d - 1 := by omega
          have hnot : ¬ ((i : ℕ) - 1 < (i₀ : ℕ)) := by omega
          have hidx : idxOf ⟨(i : ℕ) - 1, hm_lt⟩ = i := by
            ext; simp [idxOf, hnot]; omega
          simpa [hidx] using hc ⟨(i : ℕ) - 1, hm_lt⟩
    have hnF : nF (y - mkVec i₀ b c) ≤ √d * (2 / N) := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [frob_col, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, (y i 0 - mkVec i₀ b c i 0) ^ 2
          ≤ ∑ _i : Fin d, (2 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i) 2
        _ = d * (2 / (N : ℝ)) ^ 2 := by simp
    have hfinal : 2 * (√d * (2 / (N : ℝ))) ≤ δ := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [div_le_iff₀ hδ] at hNreal
      have : 2 * (√d * (2 / (N : ℝ))) = (4 * √d) / N := by ring
      rw [this, div_le_iff₀ hN0]; linarith
    linarith

end SphereNet

section VolumeCount
variable {L : ℕ} {h : Fin (L + 1) → ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s₁ s₂ : ℝ}
  {u₁ u₂ : Col (h (Fin.last L))} {v₁ v₂ : Col (h 0)} {p : ℝ≥0}

/-- Extending a unit column `q` to an orthogonal matrix whose first column is `q`. -/
theorem exists_orth_col {d : ℕ} (hd : 1 ≤ d) {q : Col d} (hq : nF q = 1) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ, Gᵀ * G = 1 ∧ (fun i => G i ⟨0, hd⟩) = fun i => q i 0 := by
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0
  have hA : Aᵀ * A = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, A, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d) (fun k _ hk => by
      have : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
      simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  obtain ⟨G, hG, hGA⟩ := exists_orbit_single hA (col_unit hq)
  refine ⟨G, hG, funext fun i => ?_⟩
  have h1 := congrFun (congrFun hGA i) 0
  simp only [Matrix.mul_apply, A, Matrix.of_apply] at h1
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d) (fun k _ hk => by
    have : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
    simp [this]) (fun h => absurd (Finset.mem_univ _) h)] at h1
  simpa using h1

/-- Extending an orthonormal pair `(q₀, q₁)` to an orthogonal matrix whose first two columns are `q₀, q₁`. -/
theorem exists_orth_pair {d : ℕ} (hd : 2 ≤ d) {q₀ q₁ : Col d} (h0 : nF q₀ = 1) (h1 : nF q₁ = 1) (h01 : frob q₀ q₁ = 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ, Gᵀ * G = 1 ∧ (fun i => G i ⟨0, by omega⟩) = (fun i => q₀ i 0) ∧
      (fun i => G i ⟨1, hd⟩) = (fun i => q₁ i 0) := by
  let A : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0
  let A' : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then q₀ i 0 else q₁ i 0
  have hA : Aᵀ * A = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, A, Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun k _ hk => by
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h); simp [this]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [Finset.sum_eq_zero fun k _ => by by_cases h : (k : ℕ) = 0 <;> simp [h]]; simp
    · rw [Finset.sum_eq_zero fun k _ => by by_cases h : (k : ℕ) = 0 <;> simp [h]]; simp
    · rw [Finset.sum_eq_single (⟨1, hd⟩ : Fin d) (fun k _ hk => by
        have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h); simp [this]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hA' : A'ᵀ * A' = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, A', Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · simpa [frob_eq_sum] using frob_self_one h0
    · simpa [frob_eq_sum] using h01
    · rw [frob_comm] at h01; simpa [frob_eq_sum] using h01
    · simpa [frob_eq_sum] using frob_self_one h1
  obtain ⟨G, hG, hGA⟩ := exists_orbit_single hA hA'
  refine ⟨G, hG, funext fun i => ?_, funext fun i => ?_⟩
  · have e := congrFun (congrFun hGA i) 0
    simp only [Matrix.mul_apply, A, A', Matrix.of_apply] at e
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun k _ hk => by
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h); simp [this]) (fun h => absurd (Finset.mem_univ _) h)] at e
    simpa using e
  · have e := congrFun (congrFun hGA i) 1
    simp only [Matrix.mul_apply, A, A', Matrix.of_apply] at e
    rw [Finset.sum_eq_single (⟨1, hd⟩ : Fin d) (fun k _ hk => by
      have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h); simp [this]) (fun h => absurd (Finset.mem_univ _) h)] at e
    simpa using e

/-- Polarisation identity for unit vectors, used in `volume_trapSet_tendsto_zero`. -/
theorem one_sub_frob_unit {d : ℕ} {x y : Col d} (hx : nF x = 1) (hy : nF y = 1) :
    1 - frob x y = nF (x - y) ^ 2 / 2 := by
  rw [nF_sq, frob_sub_self, frob_self_one hx, frob_self_one hy]; ring

/-- The static trapped set at time `t`, constant `C`, and exponent `η`. -/
def trapSet (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (s₂ : ℝ)
    (u₁ u₂ : Col (h (Fin.last L))) (v₁ v₂ : Col (h 0)) (C : ℕ) (η t : ℝ) : Set (Layers h) :=
  {X : Layers h | Near p M s₂ u₁ u₂ v₁ v₂ (1 / 2) (t⁻¹ • X) ∧
    ang u₁ u₂ v₁ v₂ (fun _ => t⁻¹ • X) t ≤ C * t ^ (-2 + η) ∧
    dsize u₂ v₂ (fun _ => X) t ≤ C * t ^ η}

/-- Total hidden sphere dimension `∑_{0 < j < L} (h j - 1)`. -/
def hiddenDim (h : Fin (L + 1) → ℕ) : ℕ :=
  ∑ j : Fin (L + 1), if j ≠ 0 ∧ j ≠ Fin.last L then h j - 1 else 0

/-- Total number of scalar weight entries. -/
def totalDim (h : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, h l.succ * h l.castSucc

set_option maxHeartbeats 1200000 in
/-- The volume of `trapSet` tends to `0` as `t → ∞` for the dimension-dependent value of `η` below. -/
theorem volume_trapSet_tendsto_zero (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂)
    (hw : ∀ k, 2 ≤ h k) (C : ℕ) (hC : 1 ≤ C) :
    let η : ℝ := 1 / ((2 * hiddenDim h + 4 + totalDim h + 1 : ℕ) : ℝ)
    Tendsto (fun t => volume (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t)) atTop (𝓝 0) := by
  classical
  set Nh := hiddenDim h with hNh
  set D := totalDim h with hD
  set η : ℝ := 1 / ((2 * Nh + 4 + D + 1 : ℕ) : ℝ) with hηdef
  have hηpos : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := by
    rw [hηdef, one_div_le_one_div (by positivity) (by norm_num)]
    have : (4 : ℕ) ≤ 2 * Nh + 4 + D + 1 := by omega
    exact_mod_cast this
  have hη_exp : -2 + η * (2 * Nh + 4 + D) ≤ -1 := by
    have h1 : (2 * (Nh : ℝ) + 4 + D) / (2 * Nh + 4 + D + 1 : ℕ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have h2 : η * (2 * (Nh : ℝ) + 4 + D) = (2 * (Nh : ℝ) + 4 + D) / (2 * Nh + 4 + D + 1 : ℕ) := by
      rw [hηdef]; ring
    linarith
  -- Choose `δ`-nets for each hidden layer
  choose Knet hKnet hnet using fun j : Fin (L + 1) => exists_sphere_net (h j) (by have := hw j; omega)
  -- The constant in front of `t⁻¹`
  set Kprod : ℝ := ∏ j : Fin (L + 1), if j ≠ 0 ∧ j ≠ Fin.last L then Knet j else 1 with hKprod
  have hKprod_pos : 0 < Kprod := Finset.prod_pos fun j _ => by split_ifs; exacts [hKnet j, one_pos]
  set Mbox : ℝ := 2 * ((C : ℝ) + 10) with hMbox
  have hMbox_pos : 0 < Mbox := by positivity
  set Kall : ℝ := Kprod * Mbox ^ D with hKall
  have hKall_pos : 0 < Kall := by positivity
  -- Threshold `T₀` so that `t ≥ 1` and `C * t ^ (-2 + η) ≤ t ^ (-2 + 2 * η)`
  set T₀ : ℝ := max 1 ((C : ℝ) ^ (1 / η) + 1) with hT0
  have hT0_1 : 1 ≤ T₀ := le_max_left _ _
  -- Show `volume (trapSet ... t) ≤ ENNReal.ofReal (Kall * t⁻¹)` for `t ≥ T₀`
  have hvol_le : ∀ t : ℝ, T₀ ≤ t → volume (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t) ≤ ENNReal.ofReal (Kall * t⁻¹) := by
    intro t ht
    have ht1 : 1 ≤ t := hT0_1.trans ht
    have ht0 : 0 < t := by linarith
    have hCt : (C : ℝ) ≤ t ^ η := by
      have h1 : (C : ℝ) ^ (1 / η) ≤ t := by linarith [le_max_right (1 : ℝ) ((C : ℝ) ^ (1 / η) + 1)]
      have h2 := Real.rpow_le_rpow (by positivity) h1 hηpos.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg C), one_div_mul_cancel hηpos.ne', Real.rpow_one] at h2
    set δ : ℝ := t ^ (-2 + 2 * η) with hδdef
    have hδpos : 0 < δ := Real.rpow_pos_of_pos ht0 _
    have hδle1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have hCδ : (C : ℝ) * t ^ (-2 + η) ≤ δ := by
      calc (C : ℝ) * t ^ (-2 + η) ≤ t ^ η * t ^ (-2 + η) := mul_le_mul_of_nonneg_right hCt (Real.rpow_nonneg ht0.le _)
        _ = t ^ (η + (-2 + η)) := (Real.rpow_add ht0 _ _).symm
        _ = δ := by rw [hδdef]; congr 1; ring
    have htδ2 : t * δ ^ 2 ≤ 1 := by
      have heq : t * δ ^ 2 = t ^ (1 + (-2 + 2 * η) * 2) := by
        rw [Real.rpow_add ht0, Real.rpow_one, hδdef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; push_cast; rfl
      rw [heq]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    -- Build the net `S j` for each hidden `j`, and singleton `{v₂}` at `0`, `{u₂}` at `Fin.last L`
    choose S hS_unit hS_card hS_cov using fun j : Fin (L + 1) => hnet j δ hδpos hδle1
    let Nset : (j : Fin (L + 1)) → Finset (Col (h j)) := fun j =>
      if hj0 : j = 0 then hj0 ▸ ({v₂} : Finset (Col (h 0)))
      else if hjL : j = Fin.last L then hjL ▸ ({u₂} : Finset (Col (h (Fin.last L))))
      else S j
    let Qset : Finset ((j : Fin (L + 1)) → Col (h j)) := Fintype.piFinset Nset
    -- For each `q ∈ Qset`, construct an orthogonal tuple `g q`
    have hq_unit : ∀ q ∈ Qset, ∀ j, nF (q j) = 1 := fun q hq j => by
      have hj := (Fintype.mem_piFinset.1 hq) j
      simp only [Nset] at hj
      split_ifs at hj with h0 hL'
      · subst h0; rw [Finset.mem_singleton.1 hj]; exact hT.v22
      · subst hL'; rw [Finset.mem_singleton.1 hj]; exact hT.u22
      · exact hS_unit j _ hj
    have hq_0 : ∀ q ∈ Qset, q 0 = v₂ := fun q hq => by
      have hj := (Fintype.mem_piFinset.1 hq) 0
      simpa [Nset] using hj
    have hq_L : ∀ q ∈ Qset, q (Fin.last L) = u₂ := fun q hq => by
      have hj := (Fintype.mem_piFinset.1 hq) (Fin.last L)
      have hne : (Fin.last L : Fin (L + 1)) ≠ 0 := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
      simpa [Nset, hne] using hj
    -- Construct the orthogonal frame `g q j` for each `q ∈ Qset`
    obtain ⟨G0, hG0, hG0_0, hG0_1⟩ := exists_orth_pair (hw 0) hT.v22 hT.v11 (by rw [frob_comm]; exact hT.v12)
    obtain ⟨G_L, hGL, hGL_0, hGL_1⟩ := exists_orth_pair (hw (Fin.last L)) hT.u22 hT.u11 (by rw [frob_comm]; exact hT.u12)
    -- Small coordinates predicate
    let isSmall : (l : Fin L) → Fin (h l.succ) → Fin (h l.castSucc) → Prop := fun l a b =>
      ((a : ℕ) ≠ 0 ∧ (b : ℕ) = 0 ∧ (l.succ ≠ Fin.last L ∨ (a : ℕ) = 1)) ∨
      ((a : ℕ) = 0 ∧ (b : ℕ) ≠ 0 ∧ (l.castSucc ≠ 0 ∨ (b : ℕ) = 1))
    let rad : Layers h := fun l a b =>
      if isSmall l a b then ((C : ℝ) + 10) * (t * δ) else ((C : ℝ) + 10) * t ^ η
    let ctr : Layers h := fun l a b => if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then t else 0
    let box0 : Set (Layers h) := {Y : Layers h | ∀ l a b, Y l a b ∈ Icc (ctr l a b - rad l a b) (ctr l a b + rad l a b)}
    -- For every `q : (j : Fin (L + 1)) → Col (h j)`, pick an orthogonal tuple `gOf q`
    have hex_g : ∀ q : (j : Fin (L + 1)) → Col (h j), (∀ j, nF (q j) = 1) →
        ∃ g : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ,
          (∀ j, (g j)ᵀ * g j = 1) ∧ g 0 = G0 ∧ g (Fin.last L) = G_L ∧
          ∀ j, j ≠ 0 → j ≠ Fin.last L → (fun i => g j i ⟨0, by have := hw j; omega⟩) = fun i => q j i 0 := by
      intro q hqu
      choose gj hgj1 hgj2 using fun j => exists_orth_col (by have := hw j; omega) (hqu j)
      have hneL : (Fin.last L : Fin (L + 1)) ≠ 0 := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
      refine ⟨fun j => if hj0 : j = 0 then hj0 ▸ G0 else if hjL : j = Fin.last L then hjL ▸ G_L else gj j,
        fun j => by
          by_cases hj0 : j = 0
          · subst hj0; simpa using hG0
          · by_cases hjL : j = Fin.last L
            · subst hjL; simpa [hj0] using hGL
            · simpa [hj0, hjL] using hgj1 j,
        by simp, by simp [hneL], fun j hj0 hjL => by simp [hj0, hjL]; exact hgj2 j⟩
    let gOf (q : (j : Fin (L + 1)) → Col (h j)) : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (h j)) ℝ :=
      if hqu : ∀ j, nF (q j) = 1 then (hex_g q hqu).choose else fun _ => 1
    have hgOf_orth : ∀ q ∈ Qset, ∀ j, (gOf q j)ᵀ * gOf q j = 1 := fun q hq => by
      have hqu := hq_unit q hq; simp only [gOf, dite_eq_left hqu]; exact (hex_g q hqu).choose_spec.1
    have hgOf_0 : ∀ q ∈ Qset, gOf q 0 = G0 := fun q hq => by
      have hqu := hq_unit q hq; simp only [gOf, dite_eq_left hqu]; exact (hex_g q hqu).choose_spec.2.1
    have hgOf_L : ∀ q ∈ Qset, gOf q (Fin.last L) = G_L := fun q hq => by
      have hqu := hq_unit q hq; simp only [gOf, dite_eq_left hqu]; exact (hex_g q hqu).choose_spec.2.2.1
    have hgOf_col0 : ∀ q ∈ Qset, ∀ j, (fun i => gOf q j i ⟨0, by have := hw j; omega⟩) = fun i => q j i 0 := fun q hq j => by
      by_cases hj0 : j = 0
      · subst hj0; rw [hgOf_0 q hq, hq_0 q hq]; exact hG0_0
      · by_cases hjL : j = Fin.last L
        · subst hjL; rw [hgOf_L q hq, hq_L q hq]; exact hGL_0
        · have hqu := hq_unit q hq; simp only [gOf, dite_eq_left hqu]
          exact (hex_g q hqu).choose_spec.2.2.2 j hj0 hjL
    -- Key covering inclusion: `trapSet ⊆ ⋃ q ∈ Qset, act (fun j => (gOf q j)ᵀ) ⁻¹' box0`
    have hcov : trapSet p M s₂ u₁ u₂ v₁ v₂ C η t ⊆ ⋃ q ∈ Qset, act (fun j => (gOf q j)ᵀ) ⁻¹' box0 := by
      intro X hX
      obtain ⟨hNear, hAng, hDsize⟩ := hX
      have hfw_ne : ∀ j, fw v₂ (t⁻¹ • X) j ≠ 0 := fun j h0 => by
        have := hNear.fw2 j; rw [h0, nF_zero] at this; norm_num at this
      have hbw_ne : ∀ j, bw u₂ (t⁻¹ • X) j ≠ 0 := fun j h0 => by
        have := hNear.bw2 j; rw [h0, nF_zero] at this; norm_num at this
      have huh_u : ∀ j, nF (uh v₂ (fun _ => t⁻¹ • X) j t) = 1 := fun j => nF_nrm (hfw_ne j)
      have hbh_u : ∀ j, nF (bh u₂ (fun _ => t⁻¹ • X) j t) = 1 := fun j => nF_nrm (hbw_ne j)
      have huh0 : uh v₂ (fun _ => t⁻¹ • X) 0 t = v₂ := by rw [uh, fw_zero, nrm_of_unit hT.v22]
      have hbhL : bh u₂ (fun _ => t⁻¹ • X) (Fin.last L) t = u₂ := by rw [bh, bw_last, nrm_of_unit hT.u22]
      -- Pick a net point `q ∈ Qset` close to `uh` at every hidden layer
      choose qh hqh_mem hqh_dist using fun j => hS_cov j (uh v₂ (fun _ => t⁻¹ • X) j t) (huh_u j)
      let q : (j : Fin (L + 1)) → Col (h j) := fun j =>
        if hj0 : j = 0 then hj0 ▸ v₂ else if hjL : j = Fin.last L then hjL ▸ u₂ else qh j
      have hq_mem : q ∈ Qset := Fintype.mem_piFinset.2 fun j => by
        by_cases h0 : j = 0
        · subst h0; simp [q, Nset]
        · by_cases hL' : j = Fin.last L
          · subst hL'; simp [q, Nset, h0]
          · simp [q, Nset, h0, hL']; exact hqh_mem j
      refine mem_biUnion hq_mem ?_
      -- Verify `act (fun j => (gOf q j)ᵀ) X ∈ box0`
      intro l a b
      set g := gOf q
      have hg_orth : ∀ j, (g j)ᵀ * g j = 1 := hgOf_orth q hq_mem
      have hqu : ∀ j, nF (q j) = 1 := hq_unit q hq_mem
      have h_uh_q : ∀ j, j ≠ Fin.last L → nF (uh v₂ (fun _ => t⁻¹ • X) j t - q j) ≤ δ := fun j hjL => by
        by_cases hj0 : j = 0
        · subst hj0; rw [huh0]; simp only [q, dite_eq_left rfl, sub_self, nF_zero]; exact hδpos.le
        · simp only [q, dite_eq_right hj0, dite_eq_right hjL]; exact hqh_dist j
      have h_bh_q : ∀ j, j ≠ 0 → nF (bh u₂ (fun _ => t⁻¹ • X) j t - q j) ≤ 2 * δ := fun j hj0 => by
        by_cases hjL : j = Fin.last L
        · subst hjL; rw [hbhL]
          have hqL' : q (Fin.last L) = u₂ := by simp [q, hj0]
          rw [hqL', sub_self, nF_zero]; exact mul_nonneg zero_le_two hδpos.le
        · have hth : nF (bh u₂ (fun _ => t⁻¹ • X) j t - uh v₂ (fun _ => t⁻¹ • X) j t) ≤ δ := by
            have h1 := Finset.single_le_sum (f := fun k : Fin (L + 1) => if k ≠ 0 ∧ k ≠ Fin.last L then
                nF (bh u₂ (fun _ => t⁻¹ • X) k t - uh v₂ (fun _ => t⁻¹ • X) k t) else 0)
              (fun k _ => by split_ifs; exacts [nF_nonneg _, le_rfl]) (Finset.mem_univ j)
            rw [ite_eq_left ⟨hj0, hjL⟩] at h1
            have h2 : nF (bh u₂ (fun _ => t⁻¹ • X) j t - uh v₂ (fun _ => t⁻¹ • X) j t) ≤ ang u₁ u₂ v₁ v₂ (fun _ => t⁻¹ • X) t := by
              rw [ang]; linarith [abs_nonneg (frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t)),
                abs_nonneg (frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t))]
            exact h2.trans (hAng.trans hCδ)
          have htri := nF_add (bh u₂ (fun _ => t⁻¹ • X) j t - uh v₂ (fun _ => t⁻¹ • X) j t) (uh v₂ (fun _ => t⁻¹ • X) j t - q j)
          rw [sub_add_sub_cancel] at htri
          linarith [h_uh_q j hjL]
      have hphi : |frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t)| ≤ δ := by
        have h1 : |frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t)| ≤ ang u₁ u₂ v₁ v₂ (fun _ => t⁻¹ • X) t := by
          rw [ang]; linarith [abs_nonneg (frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t)),
            sum_part_nonneg (u₂ := u₂) (v₂ := v₂) (Z := fun _ => t⁻¹ • X) t]
        exact h1.trans (hAng.trans hCδ)
      have hpsi : |frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t)| ≤ δ := by
        have h1 : |frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t)| ≤ ang u₁ u₂ v₁ v₂ (fun _ => t⁻¹ • X) t := by
          rw [ang]; linarith [abs_nonneg (frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t)),
            sum_part_nonneg (u₂ := u₂) (v₂ := v₂) (Z := fun _ => t⁻¹ • X) t]
        exact h1.trans (hAng.trans hCδ)
      have hdev : nF (dev u₂ v₂ (fun _ => X) l t) ≤ C * t ^ η := (dev_le_dsize l t).trans hDsize
      -- Express entry `(act (fun j => (g j)ᵀ) X) l a b` as `frob eL (lay X l * eR)`
      let eL : Col (h l.succ) := Matrix.of fun i _ => g l.succ i a
      let eR : Col (h l.castSucc) := Matrix.of fun j _ => g l.castSucc j b
      have hent_eq : (act (fun j => (g j)ᵀ) X) l a b = frob eL (lay X l * eR) := by
        change ((g l.succ)ᵀ * lay X l * (g l.castSucc)ᵀᵀ) a b = _
        rw [Matrix.transpose_transpose, Matrix.mul_apply, frob_eq_sum]
        simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply, eL, eR, Matrix.of_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have heL_u : nF eL = 1 := by
        refine nF_one_of ?_
        have h1 := congrFun (congrFun (hg_orth l.succ) a) a
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
        rw [frob_eq_sum]; simp only [Fin.sum_univ_one, eL, Matrix.of_apply]
        simpa [Matrix.transpose_apply] using h1
      have heR_u : nF eR = 1 := by
        refine nF_one_of ?_
        have h1 := congrFun (congrFun (hg_orth l.castSucc) b) b
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
        rw [frob_eq_sum]; simp only [Fin.sum_univ_one, eR, Matrix.of_apply]
        simpa [Matrix.transpose_apply] using h1
      have heL_0 : (a : ℕ) = 0 → eL = q l.succ := fun ha => by
        ext i k; fin_cases k
        have ha' : a = ⟨0, by have := hw l.succ; omega⟩ := Fin.ext ha
        simp only [eL, Matrix.of_apply, ha']
        exact congrFun (hgOf_col0 q hq_mem l.succ) i
      have heR_0 : (b : ℕ) = 0 → eR = q l.castSucc := fun hb => by
        ext i k; fin_cases k
        have hb' : b = ⟨0, by have := hw l.castSucc; omega⟩ := Fin.ext hb
        simp only [eR, Matrix.of_apply, hb']
        exact congrFun (hgOf_col0 q hq_mem l.castSucc) i
      have heL_orth : (a : ℕ) ≠ 0 → frob eL (q l.succ) = 0 := fun ha => by
        have ha' : a ≠ ⟨0, by have := hw l.succ; omega⟩ := fun h0 => ha (congrArg Fin.val h0)
        have h1 := congrFun (congrFun (hg_orth l.succ) a) ⟨0, by have := hw l.succ; omega⟩
        rw [Matrix.one_apply_ne ha', Matrix.mul_apply] at h1
        rw [frob_eq_sum]; simp only [Fin.sum_univ_one, eL, Matrix.of_apply]
        have hcol : ∀ i, g l.succ i ⟨0, by have := hw l.succ; omega⟩ = q l.succ i 0 :=
          fun i => congrFun (hgOf_col0 q hq_mem l.succ) i
        simpa [Matrix.transpose_apply, ← hcol] using h1
      have heR_orth : (b : ℕ) ≠ 0 → frob eR (q l.castSucc) = 0 := fun hb => by
        have hb' : b ≠ ⟨0, by have := hw l.castSucc; omega⟩ := fun h0 => hb (congrArg Fin.val h0)
        have h1 := congrFun (congrFun (hg_orth l.castSucc) b) ⟨0, by have := hw l.castSucc; omega⟩
        rw [Matrix.one_apply_ne hb', Matrix.mul_apply] at h1
        rw [frob_eq_sum]; simp only [Fin.sum_univ_one, eR, Matrix.of_apply]
        have hcol : ∀ i, g l.castSucc i ⟨0, by have := hw l.castSucc; omega⟩ = q l.castSucc i 0 :=
          fun i => congrFun (hgOf_col0 q hq_mem l.castSucc) i
        simpa [Matrix.transpose_apply, ← hcol] using h1
      -- Decomposition `lay X l = t • (bh * uhᵀ) + dev`
      set bh_s := bh u₂ (fun _ => t⁻¹ • X) l.succ t
      set uh_c := uh v₂ (fun _ => t⁻¹ • X) l.castSucc t
      have hdecomp : lay X l = t • (bh_s * uh_cᵀ) + dev u₂ v₂ (fun _ => X) l t := by
        dsimp only [dev, bh_s, uh_c, bh, uh, scaled]; abel
      have hdev_ent : |frob eL (dev u₂ v₂ (fun _ => X) l t * eR)| ≤ C * t ^ η :=
        (abs_frob_le _ _).trans (by
          rw [heL_u, one_mul]
          exact (nF_mul _ _).trans (by rw [heR_u, mul_one]; exact hdev))
      have hval_split : frob eL (lay X l * eR) =
          t * frob eL bh_s * frob uh_c eR + frob eL (dev u₂ v₂ (fun _ => X) l t * eR) := by
        conv_lhs => rw [hdecomp]
        rw [Matrix.add_mul, Matrix.smul_mul, frob_add_right, frob_smul_right, outer_mul, frob_smul_right]; ring
      have h_icc : ∀ x c r : ℝ, x ∈ Icc (c - r) (c + r) ↔ |x - c| ≤ r := fun x c r => by
        rw [mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [h_icc, hent_eq]
      -- Case split on `(a : ℕ) = 0` and `(b : ℕ) = 0`
      by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0
      · -- Case `a = 0, b = 0`
        have hnotSmall : ¬ isSmall l a b := by simp [isSmall, ha0, hb0]
        simp only [ctr, rad, ha0, hb0, and_self, ite_true, hnotSmall, ite_false]
        rw [hval_split, heL_0 ha0, heR_0 hb0]
        have hf1 : |1 - frob (q l.succ) bh_s| ≤ 2 * δ ^ 2 := by
          rw [one_sub_frob_unit (hqu l.succ) (hbh_u l.succ), abs_of_nonneg (by positivity)]
          have h1 : nF (q l.succ - bh_s) ≤ 2 * δ := by
            rw [← nF_neg, neg_sub]; exact h_bh_q l.succ (Fin.succ_ne_zero l)
          have h2 := pow_le_pow_left₀ (nF_nonneg _) h1 2
          linarith
        have hf2 : |1 - frob uh_c (q l.castSucc)| ≤ δ ^ 2 := by
          rw [one_sub_frob_unit (huh_u l.castSucc) (hqu l.castSucc), abs_of_nonneg (by positivity)]
          have h1 := pow_le_pow_left₀ (nF_nonneg _) (h_uh_q l.castSucc (Fin.castSucc_ne_last l)) 2
          linarith only [h1, sq_nonneg δ]
        have hb1 : |frob (q l.succ) bh_s| ≤ 1 := (abs_frob_le _ _).trans (by rw [hqu, hbh_u, mul_one])
        have hprod : |frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - 1| ≤ 3 * δ ^ 2 := by
          have : frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - 1 =
              -(frob (q l.succ) bh_s * (1 - frob uh_c (q l.castSucc)) + (1 - frob (q l.succ) bh_s)) := by ring
          rw [this, abs_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have : |frob (q l.succ) bh_s| * |1 - frob uh_c (q l.castSucc)| ≤ 1 * δ ^ 2 :=
            mul_le_mul hb1 hf2 (abs_nonneg _) zero_le_one
          linarith
        have h1 : |t * frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - t| ≤ 3 := by
          have : t * frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - t =
              t * (frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - 1) := by ring
          rw [this, abs_mul, abs_of_pos ht0]
          calc _ ≤ t * (3 * δ ^ 2) := mul_le_mul_of_nonneg_left hprod ht0.le
            _ = 3 * (t * δ ^ 2) := by ring
            _ ≤ 3 := by linarith
        have htη : 1 ≤ t ^ η := Real.one_le_rpow ht1 hηpos.le
        have : t * frob (q l.succ) bh_s * frob uh_c (q l.castSucc) + frob (q l.succ) (dev u₂ v₂ (fun _ => X) l t * q l.castSucc) - t =
            (t * frob (q l.succ) bh_s * frob uh_c (q l.castSucc) - t) + frob (q l.succ) (dev u₂ v₂ (fun _ => X) l t * q l.castSucc) := by ring
        rw [this]
        have hdev' : |frob (q l.succ) (dev u₂ v₂ (fun _ => X) l t * q l.castSucc)| ≤ C * t ^ η := by
          rw [← heL_0 ha0, ← heR_0 hb0]; exact hdev_ent
        exact (abs_add_le _ _).trans (by nlinarith only [h1, hdev', htη])
      · -- Case `a = 0, b ≠ 0`
        have hctr : ctr l a b = 0 := by simp [ctr, hb0]
        rw [hctr, sub_zero]
        by_cases hsm : l.castSucc ≠ 0 ∨ (b : ℕ) = 1
        · have his : isSmall l a b := Or.inr ⟨ha0, hb0, hsm⟩
          simp only [rad, his, ite_true]
          -- Use `(lay X l)ᵀ * bh_s = (t * ν') • bh_c`
          have hsc := bh_castSucc (Z := fun _ => t⁻¹ • X) (t := t) (hbw_ne l.succ)
          set bh_c := bh u₂ (fun _ => t⁻¹ • X) l.castSucc t
          set ν' := nF ((lay (t⁻¹ • X) l)ᵀ * bh_s)
          have hν'_le : ν' ≤ 3 := by
            rw [hsc.2]
            have f1 := (abs_le.1 (hNear.bw2 l.succ)).1
            have f2 := (abs_le.1 (hNear.bw2 l.castSucc)).2
            rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
          have hν'_nn : 0 ≤ ν' := nF_nonneg _
          have hmul_bh : (lay X l)ᵀ * bh_s = (t * ν') • bh_c := by
            have h1 : (lay (t⁻¹ • X) l)ᵀ * bh_s = ν' • bh_c := by
              rw [hsc.1, smul_nrm]
              intro h0; have := hsc.2; dsimp only [ν'] at this; rw [h0, nF_zero] at this
              have f1 : 0 < nF (bw u₂ (t⁻¹ • X) l.succ) := by have := (abs_le.1 (hNear.bw2 l.succ)).1; linarith
              have f2 : 0 < nF (bw u₂ (t⁻¹ • X) l.castSucc) := by have := (abs_le.1 (hNear.bw2 l.castSucc)).1; linarith
              have : 0 < (nF (bw u₂ (t⁻¹ • X) l.succ))⁻¹ * nF (bw u₂ (t⁻¹ • X) l.castSucc) := by positivity
              linarith
            have h2 : (lay X l)ᵀ = t • (lay (t⁻¹ • X) l)ᵀ := by
              show (lay X l)ᵀ = t • (t⁻¹ • lay X l)ᵀ
              rw [Matrix.transpose_smul, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
            rw [h2, Matrix.smul_mul, h1, smul_smul]
          have hsplit2 : frob eL (lay X l * eR) = t * ν' * frob eR bh_c + frob (eL - bh_s) (lay X l * eR) := by
            have e1 : frob eL (lay X l * eR) = frob bh_s (lay X l * eR) + frob (eL - bh_s) (lay X l * eR) := by
              rw [frob_sub_left]; ring
            have e2 : frob bh_s (lay X l * eR) = frob ((lay X l)ᵀ * bh_s) eR := frob_mul_left _ _ _
            rw [e1, e2, hmul_bh, frob_smul_left, frob_comm]
          rw [hsplit2]
          -- Bound `|frob eR bh_c| ≤ 2 * δ`
          have htermA : |frob eR bh_c| ≤ 2 * δ := by
            rcases hsm with hlc | hb1
            · have : frob eR bh_c = frob eR (bh_c - q l.castSucc) := by rw [frob_sub_right, heR_orth hb0, sub_zero]
              rw [this]
              exact (abs_frob_le _ _).trans (by rw [heR_u, one_mul]; exact h_bh_q l.castSucc hlc)
            · by_cases hlc : l.castSucc = 0
              · have heq_frob : frob eR bh_c = frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t) := by
                  have hstep : ∀ (j : Fin (L + 1)) (b' : Fin (h j)) (hj : j = 0), (b' : ℕ) = 1 →
                      frob (Matrix.of fun i (_ : Fin 1) => g j i b') (bh u₂ (fun _ => t⁻¹ • X) j t) =
                        frob v₁ (bh u₂ (fun _ => t⁻¹ • X) 0 t) := by
                    rintro _ b' rfl hb'
                    congr 1; ext i k; fin_cases k
                    have hb'' : b' = ⟨1, hw 0⟩ := Fin.ext hb'
                    simp only [Matrix.of_apply, hb'', g, hgOf_0 q hq_mem]
                    exact congrFun hG0_1 i
                  exact hstep l.castSucc b hlc hb1
                rw [heq_frob]
                linarith [hpsi]
              · have : frob eR bh_c = frob eR (bh_c - q l.castSucc) := by rw [frob_sub_right, heR_orth hb0, sub_zero]
                rw [this]
                exact (abs_frob_le _ _).trans (by rw [heR_u, one_mul]; exact h_bh_q l.castSucc hlc)
          have heL_bh : nF (eL - bh_s) ≤ 2 * δ := by rw [heL_0 ha0, ← nF_neg, neg_sub]; exact h_bh_q l.succ (Fin.succ_ne_zero l)
          have htermB_tight : |frob (eL - bh_s) (lay X l * eR)| ≤ 4 * (t * δ) := by
            have e1 : frob (eL - bh_s) (lay X l * eR) =
                t * frob (eL - bh_s) bh_s * frob uh_c eR + frob (eL - bh_s) (dev u₂ v₂ (fun _ => X) l t * eR) := by
              conv_lhs => rw [hdecomp]
              rw [Matrix.add_mul, Matrix.smul_mul, frob_add_right, frob_smul_right, outer_mul, frob_smul_right]; ring
            rw [e1]
            have f1 : |frob (eL - bh_s) bh_s| ≤ 2 * δ ^ 2 := by
              rw [frob_sub_left, frob_self_one (hbh_u l.succ), ← neg_sub 1, abs_neg,
                one_sub_frob_unit heL_u (hbh_u l.succ), abs_of_nonneg (by positivity)]
              have := pow_le_pow_left₀ (nF_nonneg _) heL_bh 2; linarith
            have f2 : |frob uh_c eR| ≤ δ := by
              rw [frob_comm, show frob eR uh_c = frob eR (uh_c - q l.castSucc) by rw [frob_sub_right, heR_orth hb0, sub_zero]]
              exact (abs_frob_le _ _).trans (by rw [heR_u, one_mul]; exact h_uh_q l.castSucc (Fin.castSucc_ne_last l))
            have f3 : |t * frob (eL - bh_s) bh_s * frob uh_c eR| ≤ 2 * (t * δ) := by
              rw [abs_mul, abs_mul, abs_of_pos ht0]
              calc _ ≤ t * (2 * δ ^ 2) * δ := mul_le_mul (mul_le_mul_of_nonneg_left f1 ht0.le) f2 (abs_nonneg _) (by positivity)
                _ = 2 * (t * δ) * δ ^ 2 := by ring
                _ ≤ 2 * (t * δ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδpos.le hδle1) (by positivity)
                _ = 2 * (t * δ) := mul_one _
            have f4 : |frob (eL - bh_s) (dev u₂ v₂ (fun _ => X) l t * eR)| ≤ 2 * (t * δ) := by
              have hdev_eR : nF (dev u₂ v₂ (fun _ => X) l t * eR) ≤ C * t ^ η :=
                (nF_mul _ _).trans (by rw [heR_u, mul_one]; exact hdev)
              have h1 : |frob (eL - bh_s) (dev u₂ v₂ (fun _ => X) l t * eR)| ≤ 2 * δ * (C * t ^ η) :=
                (abs_frob_le (eL - bh_s) (dev u₂ v₂ (fun _ => X) l t * eR)).trans
                  (mul_le_mul heL_bh hdev_eR (nF_nonneg _) (by positivity))
              have ht2η : (C : ℝ) * t ^ η ≤ t := by
                calc (C : ℝ) * t ^ η ≤ t ^ η * t ^ η := mul_le_mul_of_nonneg_right hCt (Real.rpow_nonneg ht0.le _)
                  _ = t ^ (η + η) := (Real.rpow_add ht0 _ _).symm
                  _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
                  _ = t := Real.rpow_one t
              calc _ ≤ 2 * δ * (C * t ^ η) := h1
                _ ≤ 2 * δ * t := mul_le_mul_of_nonneg_left ht2η (by positivity)
                _ = 2 * (t * δ) := by ring
            exact (abs_add_le _ _).trans (by linarith)
          have htermA' : |t * ν' * frob eR bh_c| ≤ 6 * (t * δ) := by
            rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg hν'_nn]
            calc _ ≤ t * 3 * (2 * δ) := mul_le_mul (mul_le_mul_of_nonneg_left hν'_le ht0.le) htermA (abs_nonneg _) (by positivity)
              _ = 6 * (t * δ) := by ring
          exact (abs_add_le _ _).trans (by nlinarith only [htermA', htermB_tight, Nat.cast_nonneg (α := ℝ) C, mul_pos ht0 hδpos])
        · -- Not small: `l.castSucc = 0` and `b ≠ 1` (and `b ≠ 0`)
          have hlc0 : l.castSucc = 0 := not_ne_iff.1 (not_or.1 hsm).1
          have hnotSmall : ¬ isSmall l a b := by simp [isSmall, ha0, hb0, hsm]
          simp only [rad, hnotSmall, ite_false]
          rw [hval_split]
          have huh_eq : uh_c = q l.castSucc := by dsimp only [uh_c]; rw [hlc0, huh0]; simp [q]
          have horth0 : frob uh_c eR = 0 := by rw [huh_eq, frob_comm]; exact heR_orth hb0
          rw [horth0, mul_zero, zero_add]
          have htη : 0 ≤ t ^ η := Real.rpow_nonneg ht0.le _
          exact hdev_ent.trans (by nlinarith only [htη])
      · -- Case `a ≠ 0, b = 0`: symmetric to `a = 0, b ≠ 0`
        have hctr : ctr l a b = 0 := by simp [ctr, ha0]
        rw [hctr, sub_zero]
        by_cases hsm : l.succ ≠ Fin.last L ∨ (a : ℕ) = 1
        · have his : isSmall l a b := Or.inl ⟨ha0, hb0, hsm⟩
          simp only [rad, his, ite_true]
          have hsc := uh_succ (Z := fun _ => t⁻¹ • X) (t := t) (hfw_ne l.castSucc)
          set uh_s := uh v₂ (fun _ => t⁻¹ • X) l.succ t
          set ν := nF (lay (t⁻¹ • X) l * uh_c)
          have hν_le : ν ≤ 3 := by
            rw [hsc.2]
            have f1 := (abs_le.1 (hNear.fw2 l.castSucc)).1
            have f2 := (abs_le.1 (hNear.fw2 l.succ)).2
            rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
          have hν_nn : 0 ≤ ν := nF_nonneg _
          have hmul_uh : lay X l * uh_c = (t * ν) • uh_s := by
            have h1 : lay (t⁻¹ • X) l * uh_c = ν • uh_s := by
              rw [hsc.1, smul_nrm]
              intro h0; have := hsc.2; dsimp only [ν] at this; rw [h0, nF_zero] at this
              have f1 : 0 < nF (fw v₂ (t⁻¹ • X) l.castSucc) := by have := (abs_le.1 (hNear.fw2 l.castSucc)).1; linarith
              have f2 : 0 < nF (fw v₂ (t⁻¹ • X) l.succ) := by have := (abs_le.1 (hNear.fw2 l.succ)).1; linarith
              have : 0 < (nF (fw v₂ (t⁻¹ • X) l.castSucc))⁻¹ * nF (fw v₂ (t⁻¹ • X) l.succ) := by positivity
              linarith
            have h2 : lay X l = t • lay (t⁻¹ • X) l := by
              show lay X l = t • (t⁻¹ • lay X l)
              rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
            rw [h2, Matrix.smul_mul, h1, smul_smul]
          have hsplit2 : frob eL (lay X l * eR) = t * ν * frob eL uh_s + frob eL (lay X l * (eR - uh_c)) := by
            have e1 : lay X l * eR = lay X l * uh_c + lay X l * (eR - uh_c) := by rw [← Matrix.mul_add]; congr 1; abel
            rw [e1, frob_add_right, hmul_uh, frob_smul_right]
          rw [hsplit2]
          have htermA : |frob eL uh_s| ≤ δ := by
            rcases hsm with hls | ha1
            · have : frob eL uh_s = frob eL (uh_s - q l.succ) := by rw [frob_sub_right, heL_orth ha0, sub_zero]
              rw [this]
              exact (abs_frob_le _ _).trans (by rw [heL_u, one_mul]; exact h_uh_q l.succ hls)
            · by_cases hls : l.succ = Fin.last L
              · have heq_frob : frob eL uh_s = frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t) := by
                  have hstep : ∀ (j : Fin (L + 1)) (a' : Fin (h j)) (hj : j = Fin.last L), (a' : ℕ) = 1 →
                      frob (Matrix.of fun i (_ : Fin 1) => g j i a') (uh v₂ (fun _ => t⁻¹ • X) j t) =
                        frob u₁ (uh v₂ (fun _ => t⁻¹ • X) (Fin.last L) t) := by
                    rintro _ a' rfl ha'
                    congr 1; ext i k; fin_cases k
                    have ha'' : a' = ⟨1, hw (Fin.last L)⟩ := Fin.ext ha'
                    simp only [Matrix.of_apply, ha'', g, hgOf_L q hq_mem]
                    exact congrFun hGL_1 i
                  exact hstep l.succ a hls ha1
                rw [heq_frob]
                exact hphi
              · have : frob eL uh_s = frob eL (uh_s - q l.succ) := by rw [frob_sub_right, heL_orth ha0, sub_zero]
                rw [this]
                exact (abs_frob_le _ _).trans (by rw [heL_u, one_mul]; exact h_uh_q l.succ hls)
          have heR_uh : nF (eR - uh_c) ≤ δ := by rw [heR_0 hb0, ← nF_neg, neg_sub]; exact h_uh_q l.castSucc (Fin.castSucc_ne_last l)
          have htermB : |frob eL (lay X l * (eR - uh_c))| ≤ 3 * (t * δ) := by
            have e1 : frob eL (lay X l * (eR - uh_c)) =
                t * frob eL bh_s * frob uh_c (eR - uh_c) + frob eL (dev u₂ v₂ (fun _ => X) l t * (eR - uh_c)) := by
              conv_lhs => rw [hdecomp]
              rw [Matrix.add_mul, Matrix.smul_mul, frob_add_right, frob_smul_right, outer_mul, frob_smul_right]; ring
            rw [e1]
            have f1 : |frob eL bh_s| ≤ 2 * δ := by
              rw [show frob eL bh_s = frob eL (bh_s - q l.succ) by rw [frob_sub_right, heL_orth ha0, sub_zero]]
              exact (abs_frob_le _ _).trans (by rw [heL_u, one_mul]; exact h_bh_q l.succ (Fin.succ_ne_zero l))
            have f2 : |frob uh_c (eR - uh_c)| ≤ δ ^ 2 := by
              rw [frob_sub_right, frob_self_one (huh_u l.castSucc), ← neg_sub 1, abs_neg,
                one_sub_frob_unit (huh_u l.castSucc) heR_u, abs_of_nonneg (by positivity)]
              have h1 : nF (uh_c - eR) ≤ δ := by rw [← nF_neg, neg_sub]; exact heR_uh
              have h2 := pow_le_pow_left₀ (nF_nonneg _) h1 2
              change nF (uh_c - eR) ^ 2 / 2 ≤ δ ^ 2
              linarith only [h2, sq_nonneg δ]
            have f3 : |t * frob eL bh_s * frob uh_c (eR - uh_c)| ≤ 2 * (t * δ) := by
              rw [abs_mul, abs_mul, abs_of_pos ht0]
              calc _ ≤ t * (2 * δ) * δ ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left f1 ht0.le) f2 (abs_nonneg _) (by positivity)
                _ = 2 * (t * δ) * δ ^ 2 := by ring
                _ ≤ 2 * (t * δ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδpos.le hδle1) (by positivity)
                _ = 2 * (t * δ) := mul_one _
            have f4 : |frob eL (dev u₂ v₂ (fun _ => X) l t * (eR - uh_c))| ≤ t * δ := by
              have hprod_le : nF (dev u₂ v₂ (fun _ => X) l t * (eR - uh_c)) ≤ C * t ^ η * δ :=
                (nF_mul _ _).trans (mul_le_mul hdev heR_uh (nF_nonneg _) (by positivity))
              have h1 : |frob eL (dev u₂ v₂ (fun _ => X) l t * (eR - uh_c))| ≤ C * t ^ η * δ :=
                (abs_frob_le eL (dev u₂ v₂ (fun _ => X) l t * (eR - uh_c))).trans (by rw [heL_u, one_mul]; exact hprod_le)
              have ht2η : (C : ℝ) * t ^ η ≤ t := by
                calc (C : ℝ) * t ^ η ≤ t ^ η * t ^ η := mul_le_mul_of_nonneg_right hCt (Real.rpow_nonneg ht0.le _)
                  _ = t ^ (η + η) := (Real.rpow_add ht0 _ _).symm
                  _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
                  _ = t := Real.rpow_one t
              calc _ ≤ C * t ^ η * δ := h1
                _ ≤ t * δ := mul_le_mul_of_nonneg_right ht2η hδpos.le
            exact (abs_add_le _ _).trans (by linarith)
          have htermA' : |t * ν * frob eL uh_s| ≤ 3 * (t * δ) := by
            rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg hν_nn]
            calc _ ≤ t * 3 * δ := mul_le_mul (mul_le_mul_of_nonneg_left hν_le ht0.le) htermA (abs_nonneg _) (by positivity)
              _ = 3 * (t * δ) := by ring
          exact (abs_add_le _ _).trans (by nlinarith only [htermA', htermB, Nat.cast_nonneg (α := ℝ) C, mul_pos ht0 hδpos])
        · -- Not small: `l.succ = Fin.last L` and `a ≠ 1` (and `a ≠ 0`)
          have hlsL : l.succ = Fin.last L := not_ne_iff.1 (not_or.1 hsm).1
          have hnotSmall : ¬ isSmall l a b := by simp [isSmall, ha0, hb0, hsm]
          simp only [rad, hnotSmall, ite_false]
          rw [hval_split]
          have hneL : (Fin.last L : Fin (L + 1)) ≠ 0 := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
          have hbh_eq : bh_s = q l.succ := by dsimp only [bh_s]; rw [hlsL, hbhL]; simp [q, hneL]
          have horth0 : frob eL bh_s = 0 := by rw [hbh_eq]; exact heL_orth ha0
          rw [horth0, mul_zero, zero_mul, zero_add]
          have htη : 0 ≤ t ^ η := Real.rpow_nonneg ht0.le _
          exact hdev_ent.trans (by nlinarith only [htη])
      · -- Case `a ≠ 0, b ≠ 0`
        have hnotSmall : ¬ isSmall l a b := by simp [isSmall, ha0, hb0]
        simp only [ctr, rad, ha0, hb0, and_self, ite_false, hnotSmall, sub_zero]
        rw [hval_split]
        have hf1 : |frob eL bh_s| ≤ 2 * δ := by
          rw [show frob eL bh_s = frob eL (bh_s - q l.succ) by rw [frob_sub_right, heL_orth ha0, sub_zero]]
          exact (abs_frob_le _ _).trans (by rw [heL_u, one_mul]; exact h_bh_q l.succ (Fin.succ_ne_zero l))
        have hf2 : |frob uh_c eR| ≤ δ := by
          rw [frob_comm, show frob eR uh_c = frob eR (uh_c - q l.castSucc) by rw [frob_sub_right, heR_orth hb0, sub_zero]]
          exact (abs_frob_le _ _).trans (by rw [heR_u, one_mul]; exact h_uh_q l.castSucc (Fin.castSucc_ne_last l))
        have h1 : |t * frob eL bh_s * frob uh_c eR| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos ht0]
          calc _ ≤ t * (2 * δ) * δ := mul_le_mul (mul_le_mul_of_nonneg_left hf1 ht0.le) hf2 (abs_nonneg _) (by positivity)
            _ = 2 * (t * δ ^ 2) := by ring
            _ ≤ 2 := by linarith
        have htη : 1 ≤ t ^ η := Real.one_le_rpow ht1 hηpos.le
        exact (abs_add_le _ _).trans (by nlinarith only [h1, hdev_ent, htη])
    -- Count of small coordinates = `2 * Nh + 2`, total coordinates = `D`
    have hbox_vol : volume box0 ≤ ENNReal.ofReal (Mbox ^ D * (t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D) := by
      have hrad_nn : ∀ l a b, 0 ≤ rad l a b := fun l a b => by
        simp only [rad]; split_ifs
        · exact mul_nonneg (by positivity) (mul_nonneg ht0.le hδpos.le)
        · exact mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _)
      rw [volume_box ctr rad hrad_nn]
      -- Each factor `2 * rad l a b` is `Mbox * (t * δ)` if `isSmall` else `Mbox * t ^ η`
      have hprod_ofReal : (∏ l, ∏ a, ∏ b, ENNReal.ofReal (2 * rad l a b)) =
          ENNReal.ofReal (∏ l, ∏ a, ∏ b, (2 * rad l a b)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun l _ => Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => by linarith [hrad_nn l a b]]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [ENNReal.ofReal_prod_of_nonneg fun a _ => Finset.prod_nonneg fun b _ => by linarith [hrad_nn l a b]]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_prod_of_nonneg fun b _ => by linarith [hrad_nn l a b]]
      rw [hprod_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have htη1 : 1 ≤ t ^ η := Real.one_le_rpow ht1 hηpos.le
      -- Separate the `Mbox` factor from the `(t * δ)` / `t ^ η` factors
      have hfac : ∀ l a b, 2 * rad l a b = Mbox * (if isSmall l a b then t * δ else t ^ η) := fun l a b => by
        simp only [rad, hMbox]; split_ifs <;> ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hMpow : (∏ l : Fin L, (Mbox ^ h l.castSucc) ^ h l.succ) = Mbox ^ D := by
        calc (∏ l : Fin L, (Mbox ^ h l.castSucc) ^ h l.succ)
            = ∏ l : Fin L, Mbox ^ (h l.succ * h l.castSucc) :=
              Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
          _ = Mbox ^ D := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      rw [hMpow]
      have hprod_split : (∏ l : Fin L, ∏ a : Fin (h l.succ), ∏ b : Fin (h l.castSucc),
          if isSmall l a b then t * δ else t ^ η) ≤ (t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D := by
        -- Let `nSmall` be the count of triples `(l, a, b)` with `isSmall l a b`
        let Ssmall : Finset (FlatIdx h) := Finset.univ.filter fun idx => isSmall idx.1 idx.2.1 idx.2.2
        have hflat : (∏ l : Fin L, ∏ a : Fin (h l.succ), ∏ b : Fin (h l.castSucc),
            if isSmall l a b then t * δ else t ^ η) =
            ∏ idx : FlatIdx h, if isSmall idx.1 idx.2.1 idx.2.2 then t * δ else t ^ η := by
          rw [Fintype.prod_sigma]
          refine Finset.prod_congr rfl fun l _ =>
            (Fintype.prod_prod_type (fun ab : Fin (h l.succ) × Fin (h l.castSucc) => if isSmall l ab.1 ab.2 then t * δ else t ^ η)).symm
        rw [hflat, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx : FlatIdx h => isSmall idx.1 idx.2.1 idx.2.2)]
        have h1 : (∏ idx ∈ Ssmall, if isSmall idx.1 idx.2.1 idx.2.2 then t * δ else t ^ η) = (t * δ) ^ Ssmall.card := by
          rw [Finset.prod_congr rfl fun idx hidx => ite_eq_left (Finset.mem_filter.1 hidx).2, Finset.prod_const]
        have h2 : (∏ idx ∈ Finset.univ.filter (fun idx : FlatIdx h => ¬ isSmall idx.1 idx.2.1 idx.2.2),
            if isSmall idx.1 idx.2.1 idx.2.2 then t * δ else t ^ η) ≤ (t ^ η) ^ D := by
          rw [Finset.prod_congr rfl fun idx hidx => ite_eq_right (Finset.mem_filter.1 hidx).2, Finset.prod_const]
          refine pow_le_pow_right₀ htη1 ?_
          have hcard_univ : (Finset.univ : Finset (FlatIdx h)).card = D := by
            simp [D, totalDim, Fintype.card_sigma, Fintype.card_prod]
          exact (Finset.card_filter_le _ _).trans_eq hcard_univ
        -- Show `Ssmall.card = 2 * Nh + 2`
        have hcard_small : Ssmall.card = 2 * Nh + 2 := by
          -- Split into the two disjoint halves `S₁` (`a ≠ 0, b = 0`) and `S₂` (`a = 0, b ≠ 0`)
          let S₁ := Finset.univ.filter fun idx : FlatIdx h => (idx.2.1 : ℕ) ≠ 0 ∧ (idx.2.2 : ℕ) = 0 ∧ (idx.1.succ ≠ Fin.last L ∨ (idx.2.1 : ℕ) = 1)
          let S₂ := Finset.univ.filter fun idx : FlatIdx h => (idx.2.1 : ℕ) = 0 ∧ (idx.2.2 : ℕ) ≠ 0 ∧ (idx.1.castSucc ≠ 0 ∨ (idx.2.2 : ℕ) = 1)
          have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun idx _ h1 h2 => h1.1 h2.1
          have hunion : Ssmall = S₁ ∪ S₂ := by ext idx; simp [Ssmall, S₁, S₂, isSmall]
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          -- Compute `S₁.card = Nh + 1`
          have hS1 : S₁.card = Nh + 1 := by
            have hsum1 : S₁.card = ∑ l : Fin L, (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                (ab.1 : ℕ) ≠ 0 ∧ (ab.2 : ℕ) = 0 ∧ (l.succ ≠ Fin.last L ∨ (ab.1 : ℕ) = 1)).card := by
              rw [Finset.card_filter, Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun l _ => (Finset.card_filter _ _).symm
            rw [hsum1]
            have hterm : ∀ l : Fin L, (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                (ab.1 : ℕ) ≠ 0 ∧ (ab.2 : ℕ) = 0 ∧ (l.succ ≠ Fin.last L ∨ (ab.1 : ℕ) = 1)).card =
                if l.succ ≠ Fin.last L then h l.succ - 1 else 1 := fun l => by
              by_cases hls : l.succ ≠ Fin.last L
              · rw [ite_eq_left hls]
                have hbij : (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                    (ab.1 : ℕ) ≠ 0 ∧ (ab.2 : ℕ) = 0 ∧ (l.succ ≠ Fin.last L ∨ (ab.1 : ℕ) = 1)) =
                    (Finset.univ.filter fun a : Fin (h l.succ) => (a : ℕ) ≠ 0).image (fun a => (a, ⟨0, by have := hw l.castSucc; omega⟩)) := by
                  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
                  constructor
                  · rintro ⟨ha, hb, -⟩; exact ⟨a, ha, rfl, Fin.ext hb.symm⟩
                  · rintro ⟨a', ha', rfl, rfl⟩; exact ⟨ha', rfl, Or.inl hls⟩
                rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1)]
                have : (Finset.univ.filter fun a : Fin (h l.succ) => (a : ℕ) ≠ 0) =
                    Finset.univ.erase ⟨0, by have := hw l.succ; omega⟩ := by
                  ext a; simp [Fin.ext_iff]
                rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              · rw [ite_eq_right hls]
                have hsing : (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                    (ab.1 : ℕ) ≠ 0 ∧ (ab.2 : ℕ) = 0 ∧ (l.succ ≠ Fin.last L ∨ (ab.1 : ℕ) = 1)) =
                    {(⟨1, hw l.succ⟩, ⟨0, by have := hw l.castSucc; omega⟩)} := by
                  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hls, false_or, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
                  constructor
                  · rintro ⟨-, hb, ha1⟩; exact ⟨ha1, hb⟩
                  · rintro ⟨ha1, hb⟩; exact ⟨by omega, hb, ha1⟩
                rw [hsing, Finset.card_singleton]
            simp_rw [hterm]
            -- Sum over `l : Fin L` equals `Nh + 1`
            have hsplit : ∑ l : Fin L, (if l.succ ≠ Fin.last L then h l.succ - 1 else 1) =
                (∑ l : Fin L, if l.succ ≠ Fin.last L then h l.succ - 1 else 0) +
                (∑ l : Fin L, if l.succ ≠ Fin.last L then 0 else 1) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
            rw [hsplit]
            congr 1
            · rw [hNh, hiddenDim, Fin.sum_univ_succ]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun l _ => by simp [Fin.succ_ne_zero l]
            · rw [Finset.sum_eq_single (⟨L - 1, by omega⟩ : Fin L)]
              · have : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
                simp [this]
              · intro l _ hl
                have : l.succ ≠ Fin.last L := fun h0 => by
                  have h1 : (l : ℕ) + 1 = L := by simpa using congrArg Fin.val h0
                  exact hl (Fin.ext (by simp; omega))
                simp [this]
              · intro h0; exact absurd (Finset.mem_univ _) h0
          -- Compute `S₂.card = Nh + 1`
          have hS2 : S₂.card = Nh + 1 := by
            have hsum2 : S₂.card = ∑ l : Fin L, (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) ≠ 0 ∧ (l.castSucc ≠ 0 ∨ (ab.2 : ℕ) = 1)).card := by
              rw [Finset.card_filter, Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun l _ => (Finset.card_filter _ _).symm
            rw [hsum2]
            have hterm : ∀ l : Fin L, (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) ≠ 0 ∧ (l.castSucc ≠ 0 ∨ (ab.2 : ℕ) = 1)).card =
                if l.castSucc ≠ 0 then h l.castSucc - 1 else 1 := fun l => by
              by_cases hlc : l.castSucc ≠ 0
              · rw [ite_eq_left hlc]
                have hbij : (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                    (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) ≠ 0 ∧ (l.castSucc ≠ 0 ∨ (ab.2 : ℕ) = 1)) =
                    (Finset.univ.filter fun b : Fin (h l.castSucc) => (b : ℕ) ≠ 0).image (fun b => (⟨0, by have := hw l.succ; omega⟩, b)) := by
                  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
                  constructor
                  · rintro ⟨ha, hb, -⟩; exact ⟨b, hb, Fin.ext ha.symm, rfl⟩
                  · rintro ⟨b', hb', rfl, rfl⟩; exact ⟨rfl, hb', Or.inl hlc⟩
                rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).2)]
                have : (Finset.univ.filter fun b : Fin (h l.castSucc) => (b : ℕ) ≠ 0) =
                    Finset.univ.erase ⟨0, by have := hw l.castSucc; omega⟩ := by
                  ext b; simp [Fin.ext_iff]
                rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              · rw [ite_eq_right hlc]
                have hsing : (Finset.univ.filter fun ab : Fin (h l.succ) × Fin (h l.castSucc) =>
                    (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) ≠ 0 ∧ (l.castSucc ≠ 0 ∨ (ab.2 : ℕ) = 1)) =
                    {(⟨0, by have := hw l.succ; omega⟩, ⟨1, hw l.castSucc⟩)} := by
                  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlc, false_or, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
                  constructor
                  · rintro ⟨ha, -, hb1⟩; exact ⟨ha, hb1⟩
                  · rintro ⟨ha, hb1⟩; exact ⟨ha, by omega, hb1⟩
                rw [hsing, Finset.card_singleton]
            simp_rw [hterm]
            have hsplit : ∑ l : Fin L, (if l.castSucc ≠ 0 then h l.castSucc - 1 else 1) =
                (∑ l : Fin L, if l.castSucc ≠ 0 then h l.castSucc - 1 else 0) +
                (∑ l : Fin L, if l.castSucc ≠ 0 then 0 else 1) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
            rw [hsplit]
            congr 1
            · rw [hNh, hiddenDim, Fin.sum_univ_castSucc]
              simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun l _ => by simp [Fin.castSucc_ne_last l]
            · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin L)]
              · have : (⟨0, by omega⟩ : Fin L).castSucc = 0 := Fin.ext rfl
                simp [this]
              · intro l _ hl
                have : l.castSucc ≠ 0 := fun h0 => hl (Fin.ext (by have := congrArg Fin.val h0; simpa using this))
                simp [this]
              · intro h0; exact absurd (Finset.mem_univ _) h0
          omega
        rw [h1, hcard_small]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_split (by positivity)
    -- Cardinality of `Qset`: `Qset.card ≤ Kprod * δ ^ (-Nh)`
    have hQcard : (Qset.card : ℝ) ≤ Kprod * δ ^ (-(Nh : ℝ)) := by
      have hcard : Qset.card = ∏ j : Fin (L + 1), (Nset j).card := Fintype.card_piFinset Nset
      rw [hcard, Nat.cast_prod]
      have hfac : ∀ j : Fin (L + 1), ((Nset j).card : ℝ) ≤
          (if j ≠ 0 ∧ j ≠ Fin.last L then Knet j else 1) * δ ^ (-(if j ≠ 0 ∧ j ≠ Fin.last L then (h j - 1 : ℕ) else 0 : ℝ)) := fun j => by
        by_cases hj0 : j = 0
        · subst hj0; simp [Nset]
        · by_cases hjL : j = Fin.last L
          · subst hjL; simp [Nset, hj0]
          · simp only [Nset, dite_eq_right hj0, dite_eq_right hjL, ite_eq_left (show j ≠ 0 ∧ j ≠ Fin.last L from ⟨hj0, hjL⟩)]
            exact hS_card j
      calc ∏ j, ((Nset j).card : ℝ)
          ≤ ∏ j, ((if j ≠ 0 ∧ j ≠ Fin.last L then Knet j else 1) *
              δ ^ (-(if j ≠ 0 ∧ j ≠ Fin.last L then (h j - 1 : ℕ) else 0 : ℝ))) :=
            Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => hfac j
        _ = Kprod * ∏ j, δ ^ (-(if j ≠ 0 ∧ j ≠ Fin.last L then (h j - 1 : ℕ) else 0 : ℝ)) := by
            rw [Finset.prod_mul_distrib, hKprod]
        _ = Kprod * δ ^ (-(Nh : ℝ)) := by
            congr 1
            rw [← Real.rpow_sum_of_pos hδpos]
            congr 1
            rw [hNh, hiddenDim, Nat.cast_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    -- Combine covering + orthogonal invariance + box volume + `Qset.card`
    have hpre_vol : ∀ q ∈ Qset, volume (act (fun j => (gOf q j)ᵀ) ⁻¹' box0) = volume box0 := fun q hq =>
      volume_preimage_act (fun j => by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (hgOf_orth q hq j)) box0
    have hvol_union : volume (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t) ≤ (Qset.card : ℝ≥0∞) * volume box0 := by
      calc volume (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t)
          ≤ volume (⋃ q ∈ Qset, act (fun j => (gOf q j)ᵀ) ⁻¹' box0) := measure_mono hcov
        _ ≤ ∑ q ∈ Qset, volume (act (fun j => (gOf q j)ᵀ) ⁻¹' box0) := measure_biUnion_finset_le _ _
        _ = ∑ _q ∈ Qset, volume box0 := Finset.sum_congr rfl fun q hq => hpre_vol q hq
        _ = (Qset.card : ℝ≥0∞) * volume box0 := by rw [Finset.sum_const, nsmul_eq_mul]
    refine hvol_union.trans ?_
    have hQcard_e : (Qset.card : ℝ≥0∞) ≤ ENNReal.ofReal (Kprod * δ ^ (-(Nh : ℝ))) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hQcard
    refine (mul_le_mul hQcard_e hbox_vol bot_le bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Simplify powers of `t`: `δ ^ (-Nh) * (t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D ≤ t⁻¹`
    have hpow : δ ^ (-(Nh : ℝ)) * ((t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D) ≤ t⁻¹ := by
      have e1 : δ ^ (-(Nh : ℝ)) = t ^ ((-2 + 2 * η) * (-(Nh : ℝ))) := by rw [hδdef, ← Real.rpow_mul ht0.le]
      have e2 : (t * δ) ^ (2 * Nh + 2) = t ^ (((2 * Nh + 2 : ℕ) : ℝ) + (-2 + 2 * η) * ((2 * Nh + 2 : ℕ) : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast t, ← Real.rpow_natCast δ, hδdef, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      have e3 : (t ^ η) ^ D = t ^ (η * (D : ℝ)) := by rw [← Real.rpow_natCast (t ^ η), ← Real.rpow_mul ht0.le]
      rw [e1, e2, e3, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_neg_one t]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      push_cast
      linarith
    calc Kprod * δ ^ (-(Nh : ℝ)) * (Mbox ^ D * (t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D)
        = Kall * (δ ^ (-(Nh : ℝ)) * ((t * δ) ^ (2 * Nh + 2) * (t ^ η) ^ D)) := by rw [hKall]; ring
      _ ≤ Kall * t⁻¹ := mul_le_mul_of_nonneg_left hpow hKall_pos.le
  -- Conclude `Tendsto ... atTop (𝓝 0)` by squeeze
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (Kall * t⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Kall * t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul Kall
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop T₀] with t ht using hvol_le t ht

/-- **Proposition 7.1** of the written proof: exclusion of the second singular level, used in `Main.rank_one_escape`. -/
theorem second_level_null (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L)
    {s₁ s₂ : ℝ} (h12 : s₂ < s₁) (h2 : 0 < s₂)
    {U : Matrix (Fin (h (Fin.last L))) (Fin 2) ℝ} {V : Matrix (Fin (h 0)) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M = U * Matrix.diagonal ![s₁, s₂] * Vᵀ)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → 2 ≤ h k) :
    ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      ¬ Approaches (fun t => t⁻¹ • W t) (levelSet p M s₂) := by
  have hw_all : ∀ k, 2 ≤ h k := pair_widths hw hU hV
  have hSVD : IsCompactSVD M U ![s₁, s₂] V := compactSVD_pair h12.le h2 hU hV hM
  have hkM : svdK M = 2 := by rw [← svdK_eq_rank, hSVD.rank_eq]
  have hs1 : sval M 0 = s₁ := by have := hSVD.sval_eq 0; simpa using this
  have hs2 : sval M 1 = s₂ := by have := hSVD.sval_eq 1; simpa using this
  let u₁ : Col (h (Fin.last L)) := Matrix.of fun i _ => U i 0
  let u₂ : Col (h (Fin.last L)) := Matrix.of fun i _ => U i 1
  let v₁ : Col (h 0) := Matrix.of fun i _ => V i 0
  let v₂ : Col (h 0) := Matrix.of fun i _ => V i 1
  have hT : PairTarget M s₁ s₂ u₁ u₂ v₁ v₂ := by
    have hcol : ∀ {m : ℕ} (Q : Matrix (Fin m) (Fin 2) ℝ), Qᵀ * Q = 1 →
        ∀ a b : Fin 2, frob (Matrix.of fun i (_ : Fin 1) => Q i a) (Matrix.of fun i (_ : Fin 1) => Q i b) = if a = b then 1 else 0 := fun Q hQ a b => by
      have h1 := congrFun (congrFun hQ a) b
      rw [Matrix.one_apply, Matrix.mul_apply] at h1
      rw [frob_eq_sum]; simpa [Matrix.transpose_apply] using h1
    refine ⟨h2, h12, ?_, nF_one_of (by simpa using hcol U hU 0 0), nF_one_of (by simpa using hcol U hU 1 1),
      by simpa using hcol U hU 0 1, nF_one_of (by simpa using hcol V hV 0 0), nF_one_of (by simpa using hcol V hV 1 1),
      by simpa using hcol V hV 0 1⟩
    ext i j
    rw [hM]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, u₁, u₂, v₁, v₂, Matrix.of_apply]
    ring
  set η : ℝ := 1 / ((2 * hiddenDim h + 4 + totalDim h + 1 : ℕ) : ℝ) with hηdef
  have hηpos : 0 < η := by positivity
  -- For each `C ≥ 1` and `N : ℕ`, the set of regular starts whose solution enters `trapSet C η t` for all `t ≥ N` has measure 0
  let Bad (C N : ℕ) : Set (Layers h) :=
    {w : Layers h | (∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → ∀ t, 0 ≤ t → Y t = Y' t) ∧
      ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ ∀ t : ℝ, (N : ℝ) ≤ t → Y t ∈ trapSet p M s₂ u₁ u₂ v₁ v₂ C η t}
  have hBad_null : ∀ C N : ℕ, 1 ≤ C → volume (Bad C N) = 0 := fun C N hC => by
    have hle : ∀ t : ℝ, (N : ℝ) ≤ t → volume (Bad C N) ≤ volume (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t) := fun t ht => by
      have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
      refine le_trans (measure_mono ?_) (pullback_measure_le hp M (trapSet p M s₂ u₁ u₂ v₁ v₂ C η t) ht0)
      rintro w ⟨huniq, Y, hY, hY0, hYt⟩
      exact ⟨fun Y₁ Y₂ h1 h2 e1 e2 => huniq Y₁ Y₂ h1 h2 e1 e2 t ht0, Y, hY, hY0, hYt t ht⟩
    have hlim := volume_trapSet_tendsto_zero hL hp hT hw_all C hC
    exact le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop (N : ℝ)).mono fun t ht => hle t ht)) bot_le
  have hunion_null : volume (⋃ C : ℕ, ⋃ N : ℕ, Bad (C + 1) N) = 0 :=
    measure_iUnion_null fun C => measure_iUnion_null fun N => hBad_null (C + 1) N (Nat.succ_pos C)
  have hnot_bad : ∀ᵐ w : Layers h, w ∉ ⋃ C : ℕ, ⋃ N : ℕ, Bad (C + 1) N := by
    rw [ae_iff]
    convert hunion_null using 2
    ext w; simp
  filter_upwards [regular_ae hL hp le_rfl hSVD hw_all, hnot_bad] with w hreg hnb W hW hW0 hApp
  have hG : ∀ t, 0 ≤ t → ∀ l, grad M (W t) l ≠ 0 := (hreg.2 W hW hW0).1
  have hZ : Trapped p M s₂ u₁ u₂ v₁ v₂ (scaled W) := trapped_of_approaches hL hp hT hApp hkM hs1 hs2 hpL
  obtain ⟨Ca, hCa, hang⟩ := (ang_decay hL hp hT hW hG hZ hηpos).exists_pos
  have hdsize_bo : dsize u₂ v₂ W =O[atTop] fun t => t ^ η := by
    rcases hpL.lt_or_eq with hlt | heq
    · exact dsize_shallow hL hp hT hW hG hZ (by exact_mod_cast hlt) hηpos
    · have hpEq : (p : ℝ) = L := by exact_mod_cast heq
      have h1 := dsize_critical hL hp hT hApp hkM hs1 hs2 U V hSVD hpL hpEq hW hG
      refine h1.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.one_le_rpow ht hηpos.le
  obtain ⟨Cd, hCd, hdsize⟩ := hdsize_bo.exists_pos
  obtain ⟨C, hC⟩ := exists_nat_ge (max Ca Cd)
  have hC1 : max Ca Cd ≤ ((C + 1 : ℕ) : ℝ) := hC.trans (by push_cast; linarith)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hZ (1 / 2) (by norm_num)).and (hang.bound.and (hdsize.bound.and (eventually_ge_atTop (1 : ℝ)))))
  obtain ⟨N, hN⟩ := exists_nat_ge T₀
  refine hnb (mem_iUnion.2 ⟨C, mem_iUnion.2 ⟨N, hreg.1, W, hW, hW0, fun t ht => ?_⟩⟩)
  obtain ⟨hNear, h1, h2, ht1⟩ := hT₀ t (hN.trans ht)
  have ht0 : 0 < t := by linarith
  rw [Real.norm_of_nonneg (ang_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_dsize t)), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h2
  refine ⟨hNear, ?_, ?_⟩
  · have hCa_le : Ca ≤ ((C + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hC1
    exact h1.trans (mul_le_mul_of_nonneg_right hCa_le (Real.rpow_nonneg ht0.le _))
  · have hCd_le : Cd ≤ ((C + 1 : ℕ) : ℝ) := (le_max_right _ _).trans hC1
    exact h2.trans (mul_le_mul_of_nonneg_right hCd_le (Real.rpow_nonneg ht0.le _))

end VolumeCount

end SchattenSteepestFlowDeepLinearNetworksEscapes
