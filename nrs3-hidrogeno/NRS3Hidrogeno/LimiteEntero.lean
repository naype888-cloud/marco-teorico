import Mathlib
import NRS3Hidrogeno.CuboEntero

/-!
# The ground energy of the integer boxes decreases and converges, and is never reached

A unit state of the box of half-side `M` is a unit state of the box of half-side `M + 1`, with the
same energy: growing the box can only lower the ground energy. The sequence is bounded below by
`-2 k²` (Hardy's inequality on the integer sites, `le_groundE_hardy`), so it converges to its
infimum `E∞`, and every finite box lies above it. The bound does not depend on the box: a box of
`10⁹` sites per axis is covered as much as a small one. That `E∞` is the Rydberg level is not
proved here.
-/

namespace NRS3Hidrogeno

open Finset Filter
open scoped Topology

noncomputable section

lemma cuboE_subset_succ (M : ℕ) : cuboE M ⊆ cuboE (M + 1) := by
  intro p hp
  simp only [cuboE, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hp
  push_cast
  omega

lemma edgeBase_mono {S S' : Finset (ℤ × ℤ × ℤ)} (h : S ⊆ S') (i : Fin 3) :
    edgeBase S i ⊆ edgeBase S' i :=
  Finset.union_subset_union h (Finset.image_subset_image h)

/-- Enlarging the support does not change the kinetic form of a state that vanishes outside it. -/
lemma kineticFull_congr (a : ℝ) {S S' : Finset (ℤ × ℤ × ℤ)} (h : S ⊆ S')
    (ψ : ℤ × ℤ × ℤ → ℝ) (hS : ∀ p ∉ S, ψ p = 0) :
    kineticFull a S' ψ = kineticFull a S ψ := by
  unfold kineticFull
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine Finset.sum_subset (edgeBase_mono h i) fun p _ hp => ?_
  have h1 : p ∉ S := fun hh => hp (Finset.mem_union_left _ hh)
  have h2 : p + axis i ∉ S := fun hh =>
    hp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p + axis i, hh, by simp⟩))
  simp [hS p h1, hS _ h2]

lemma coulombE_congr (k a w : ℝ) {S S' : Finset (ℤ × ℤ × ℤ)} (h : S ⊆ S')
    (ψ : ℤ × ℤ × ℤ → ℝ) (hS : ∀ p ∉ S, ψ p = 0) :
    coulombE k a w S' ψ = coulombE k a w S ψ := by
  unfold coulombE
  congr 1
  symm
  exact Finset.sum_subset h fun p _ hp => by simp [hS p hp]

lemma unitE_succ {M : ℕ} {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ψ ∈ UnitE M) : ψ ∈ UnitE (M + 1) := by
  refine ⟨fun p hp => hψ.1 p fun hh => hp (cuboE_subset_succ M hh), ?_⟩
  rw [← hψ.2]
  exact (Finset.sum_subset (cuboE_subset_succ M) fun p _ hp => by
    simp [hψ.1 p hp]).symm

/-- A larger box has a lower (or equal) ground energy. -/
theorem groundE_succ_le {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    groundE k a w (M + 1) ≤ groundE k a w M := by
  have : Nonempty (UnitE M) := ⟨⟨trialE, trialE_unit hM⟩⟩
  refine le_ciInf fun ψ => ?_
  have h := groundE_le hk ha (w := w) (M + 1) (unitE_succ ψ.2)
  have e : energyE k a w (cuboE (M + 1)) ψ = energyE k a w (cuboE M) ψ := by
    unfold energyE
    rw [kineticFull_congr a (cuboE_subset_succ M) ψ ψ.2.1,
      coulombE_congr k a w (cuboE_subset_succ M) ψ ψ.2.1]
  rwa [e] at h

/-- The ground energies of the boxes of half-side `n + 1`. -/
def levelsE (k a w : ℝ) (n : ℕ) : ℝ := groundE k a w (n + 1)

/-- The limit of the finite boxes: the infimum of their ground energies. -/
def limitE (k a w : ℝ) : ℝ := ⨅ n, levelsE k a w n

lemma levelsE_antitone {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) : Antitone (levelsE k a w) :=
  antitone_nat_of_succ_le fun n => groundE_succ_le hk ha (by omega)

lemma levelsE_bddBelow {k a w : ℝ} (ha : 0 < a) : BddBelow (Set.range (levelsE k a w)) := by
  refine ⟨-(k ^ 2 / (2 * (1 / 4)) * max 1 (25 * w ^ 2 / 108)), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_groundE_hardy ha (M := n + 1) (by omega)

/-- **The boxes converge**: the ground energy of the box of half-side `n + 1` tends to
`limitE`, from above. -/
theorem tendsto_levelsE {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    Tendsto (levelsE k a w) atTop (𝓝 (limitE k a w)) :=
  tendsto_atTop_ciInf (levelsE_antitone hk ha) (levelsE_bddBelow ha)

/-- Every finite box lies above the limit. -/
theorem limitE_le_levels {k a w : ℝ} (ha : 0 < a) (n : ℕ) : limitE k a w ≤ levelsE k a w n :=
  ciInf_le (levelsE_bddBelow ha) n

/-- **The limit lies below the trial site and above both lower bounds**: `-2 k²`, which does not
depend on `a`, and `-k / a`, which does. -/
theorem limitE_bounds {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    max (-(k ^ 2 / (2 * (1 / 4)) * max 1 (25 * w ^ 2 / 108))) (-(k / a) * max 1 w) ≤
        limitE k a w ∧
      limitE k a w ≤ 3 / a ^ 2 - k / a := by
  refine ⟨max_le (le_ciInf fun n => le_groundE_hardy ha (M := n + 1) (by omega))
    (le_ciInf fun n => ?_), (limitE_le_levels ha 0).trans ?_⟩
  · have : Nonempty (UnitE (n + 1)) := ⟨⟨trialE, trialE_unit (by omega)⟩⟩
    exact le_groundE hk ha (n + 1)
  · exact groundE_le_trial hk ha (M := 0 + 1) (by omega)

/-! ## The weight `w` of the nucleus cell is fixed by one datum

The energy depends on `w` only through the term `-(k / a) w ψ(0)²`, and `ψ(0)² ≤ 1` for a unit
state. So `w ↦ groundE` is Lipschitz with constant `k / a`; the same holds for the limit of the
boxes. A continuous function takes every value between two of its values: whatever level one asks
of the limit, between the values at `w = 0` and at some `w₁`, a weight `w` reaches it. -/

lemma energyE_w_sub {k a w w' : ℝ} {M : ℕ} (ψ : ℤ × ℤ × ℤ → ℝ) :
    energyE k a w (cuboE M) ψ - energyE k a w' (cuboE M) ψ = -(k / a) * (w - w') * ψ 0 ^ 2 := by
  unfold energyE coulombE
  have h : ∑ p ∈ cuboE M, coulW w p * ψ p ^ 2 - ∑ p ∈ cuboE M, coulW w' p * ψ p ^ 2 =
      (w - w') * ψ 0 ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : ℤ × ℤ × ℤ)]
    · rw [coulW_zero, coulW_zero]; ring
    · intro p _ hp
      rw [coulW_of_ne hp, coulW_of_ne hp]; ring
    · intro h0; exact absurd (zero_mem_cuboE M) h0
  have h2 : -(k / a) * ∑ p ∈ cuboE M, coulW w p * ψ p ^ 2 -
      -(k / a) * ∑ p ∈ cuboE M, coulW w' p * ψ p ^ 2 = -(k / a) * (w - w') * ψ 0 ^ 2 := by
    have e : -(k / a) * (w - w') * ψ 0 ^ 2 = -(k / a) * ((w - w') * ψ 0 ^ 2) := by ring
    rw [e, ← h]; ring
  linarith [h2]

lemma abs_energyE_w_sub_le {k a w w' : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ}
    {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ψ ∈ UnitE M) :
    |energyE k a w (cuboE M) ψ - energyE k a w' (cuboE M) ψ| ≤ (k / a) * |w - w'| := by
  have hk' : 0 ≤ k / a := div_nonneg hk ha.le
  have h0 : ψ 0 ^ 2 ≤ 1 := by
    rw [← hψ.2]
    exact Finset.single_le_sum (f := fun p => ψ p ^ 2) (fun p _ => sq_nonneg _) (zero_mem_cuboE M)
  rw [energyE_w_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hk',
    abs_of_nonneg (sq_nonneg (ψ 0))]
  calc k / a * |w - w'| * ψ 0 ^ 2 ≤ k / a * |w - w'| * 1 :=
        mul_le_mul_of_nonneg_left h0 (mul_nonneg hk' (abs_nonneg _))
    _ = k / a * |w - w'| := by ring

lemma groundE_w_le {k a w w' : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    groundE k a w M ≤ groundE k a w' M + (k / a) * |w - w'| := by
  have : Nonempty (UnitE M) := ⟨⟨trialE, trialE_unit hM⟩⟩
  have h : groundE k a w M - (k / a) * |w - w'| ≤ groundE k a w' M := by
    refine le_ciInf fun ψ => ?_
    have h1 := groundE_le hk ha (w := w) M ψ.2
    have h2 := (abs_le.1 (abs_energyE_w_sub_le (w := w) (w' := w') hk ha ψ.2)).2
    linarith
  linarith

lemma limitE_w_le {k a w w' : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    limitE k a w ≤ limitE k a w' + (k / a) * |w - w'| := by
  have h : limitE k a w - (k / a) * |w - w'| ≤ limitE k a w' := by
    refine le_ciInf fun n => ?_
    have h1 := limitE_le_levels (k := k) (a := a) (w := w) ha n
    have h2 : levelsE k a w n ≤ levelsE k a w' n + (k / a) * |w - w'| :=
      groundE_w_le hk ha (by omega)
    linarith
  linarith

/-- **`w ↦ limitE` is Lipschitz with constant `k / a`**, hence continuous. -/
theorem continuous_limitE_w {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    Continuous fun w : ℝ => limitE k a w := by
  have hL : LipschitzWith (k / a).toNNReal (fun w : ℝ => limitE k a w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := limitE_w_le (k := k) (a := a) (w := x) (w' := y) hk ha
    have h2 := limitE_w_le (k := k) (a := a) (w := y) (w' := x) hk ha
    rw [abs_sub_comm y x] at h2
    rw [Real.coe_toNNReal _ (div_nonneg hk ha.le)]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  exact hL.continuous

/-- **One datum fixes the weight of the nucleus cell.** Any level `E₀` between the limits at
`w = 0` and at `w = w₁` is the limit for some weight `w` between them. -/
theorem exists_w_limitE {k a w₁ E₀ : ℝ} (hk : 0 ≤ k) (ha : 0 < a)
    (hE : E₀ ∈ Set.uIcc (limitE k a 0) (limitE k a w₁)) :
    ∃ w ∈ Set.uIcc 0 w₁, limitE k a w = E₀ :=
  intermediate_value_uIcc (continuous_limitE_w hk ha).continuousOn hE

end

end NRS3Hidrogeno
