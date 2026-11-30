import Mathlib
import NRS3Hidrogeno.LimiteEntero

/-!
# An upper bound for the energy from a pointwise inequality

For a state `ψ` supported in a finite set `S`, the energy form is
`Σ_p ψ(p) (H ψ)(p)`, where `(H ψ)(p) = (6 ψ(p) - Σ neighbours) / (2 a²) - (k / a) c_p ψ(p)`
(`energyE_eq_sum`, summation by parts on the axis edges). If `ψ(p) (H ψ)(p) ≤ λ ψ(p)²` at every
site of `S`, then the energy form is at most `λ Σ ψ²`, and the normalised state has energy at most
`λ` (`groundE_le_of_pointwise`): an upper bound for the ground energy of the box, and for the limit
of the boxes (`limitE_le_of_pointwise`). No positivity of `ψ` is needed.
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

/-- The sum of the values of `ψ` on the six neighbours of `p`. -/
def nbrSum (ψ : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  ∑ i : Fin 3, (ψ (p + axis i) + ψ (p - axis i))

/-- The hop form `⟨ψ, A ψ⟩` is `Σ_p ψ(p) (Σ neighbours)`. -/
lemma adjForm_eq_sum (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ) (hψ : ∀ p ∉ S, ψ p = 0) :
    adjForm S ψ = ∑ p ∈ S, ψ p * nbrSum ψ p := by
  have per : ∀ i : Fin 3, ∑ p ∈ edgeBase S i, 2 * (ψ p * ψ (p + axis i)) =
      ∑ p ∈ S, ψ p * (ψ (p + axis i) + ψ (p - axis i)) := by
    intro i
    have e1 : ∑ p ∈ edgeBase S i, ψ p * ψ (p + axis i) = ∑ p ∈ S, ψ p * ψ (p + axis i) :=
      sum_edgeBase_self S (fun p => ψ p * ψ (p + axis i)) (fun p hp => by simp [hψ p hp]) i
    have e2 : ∑ p ∈ edgeBase S i, ψ p * ψ (p + axis i) = ∑ p ∈ S, ψ (p - axis i) * ψ p := by
      have := sum_edgeBase_shift S (fun q => ψ (q - axis i) * ψ q)
        (fun p hp => by simp [hψ p hp]) i
      simpa only [add_sub_cancel_right] using this
    rw [← Finset.mul_sum, two_mul]
    nth_rewrite 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold adjForm nbrSum
  rw [Finset.sum_congr rfl fun i _ => per i]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **The energy form as a sum of `ψ (H ψ)`.** -/
theorem energyE_eq_sum (k a w : ℝ) (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ)
    (hψ : ∀ p ∉ S, ψ p = 0) :
    energyE k a w S ψ = ∑ p ∈ S, ψ p *
      ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p) := by
  unfold energyE coulombE
  rw [kineticFull_eq a S ψ hψ, adjForm_eq_sum S ψ hψ]
  have : ∑ p ∈ S, ψ p * ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p) =
      ∑ p ∈ S, (1 / (2 * a ^ 2) * (6 * ψ p ^ 2 - ψ p * nbrSum ψ p) -
        k / a * (coulW w p * ψ p ^ 2)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- The energy form is quadratic. -/
lemma energyE_smul (k a w c : ℝ) (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ) :
    energyE k a w S (c • ψ) = c ^ 2 * energyE k a w S ψ := by
  unfold energyE kineticFull coulombE
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ (i : Fin 3) (p : ℤ × ℤ × ℤ),
      (c * ψ (p + axis i) - c * ψ p) ^ 2 = c ^ 2 * (ψ (p + axis i) - ψ p) ^ 2 :=
    fun i p => by ring
  have h2 : ∀ p : ℤ × ℤ × ℤ, coulW w p * (c * ψ p) ^ 2 = c ^ 2 * (coulW w p * ψ p ^ 2) :=
    fun p => by ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

/-- **An upper bound for the ground energy of a box from a pointwise inequality.** -/
theorem groundE_le_of_pointwise {k a w l : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ}
    {S : Finset (ℤ × ℤ × ℤ)} (hS : S ⊆ cuboE M) {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ∀ p ∉ S, ψ p = 0)
    (hN : 0 < ∑ p ∈ S, ψ p ^ 2)
    (h : ∀ p ∈ S, ψ p * ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p) ≤
      l * ψ p ^ 2) :
    groundE k a w M ≤ l := by
  set N := ∑ p ∈ S, ψ p ^ 2 with hNdef
  set c : ℝ := 1 / √N with hc
  have hcpos : 0 < c := by positivity
  have hc2 : c ^ 2 * N = 1 := by
    rw [hc, div_pow, Real.sq_sqrt hN.le]
    field_simp
  have hunit : (c • ψ) ∈ UnitE M := by
    refine ⟨fun p hp => ?_, ?_⟩
    · have : p ∉ S := fun hh => hp (hS hh)
      simp [hψ p this]
    · rw [← Finset.sum_subset hS (fun p _ hp => by simp [hψ p hp])]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, hc2]
  refine le_trans (groundE_le hk ha M hunit) ?_
  rw [energyE_smul]
  have e1 : energyE k a w (cuboE M) ψ = energyE k a w S ψ := by
    unfold energyE
    rw [kineticFull_congr a hS ψ hψ, coulombE_congr k a w hS ψ hψ]
  rw [e1, energyE_eq_sum k a w S ψ hψ]
  have hle : ∑ p ∈ S, ψ p * ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p) ≤
      l * N := by
    rw [hNdef, Finset.mul_sum]
    exact Finset.sum_le_sum h
  calc c ^ 2 * ∑ p ∈ S, ψ p * ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p)
      ≤ c ^ 2 * (l * N) := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    _ = l := by rw [show c ^ 2 * (l * N) = l * (c ^ 2 * N) by ring, hc2, mul_one]

/-- **An upper bound for the limit of the boxes**, from a pointwise inequality on a finite set of
sites contained in the box of half-side `M`. -/
theorem limitE_le_of_pointwise {k a w l : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M)
    {S : Finset (ℤ × ℤ × ℤ)} (hS : S ⊆ cuboE M) {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ∀ p ∉ S, ψ p = 0)
    (hN : 0 < ∑ p ∈ S, ψ p ^ 2)
    (h : ∀ p ∈ S, ψ p * ((6 * ψ p - nbrSum ψ p) / (2 * a ^ 2) - k / a * coulW w p * ψ p) ≤
      l * ψ p ^ 2) :
    limitE k a w ≤ l := by
  have h1 := limitE_le_levels (k := k) (a := a) (w := w) ha (M - 1)
  have h2 : levelsE k a w (M - 1) = groundE k a w M := by
    unfold levelsE
    congr 1
    omega
  rw [h2] at h1
  exact h1.trans (groundE_le_of_pointwise hk ha hS hψ hN h)

end

end NRS3Hidrogeno
