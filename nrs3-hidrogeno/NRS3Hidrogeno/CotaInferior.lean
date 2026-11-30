import Mathlib
import NRS3Hidrogeno.LimiteEntero

/-!
# A lower bound for the energy from a positive supersolution

For a positive function `φ` on `ℤ³` and every state `ψ` supported in a finite set,

`Σ_p ((−Δφ)(p) / φ(p)) ψ(p)² ≤ Σ over the axis edges of (ψ(p + e_i) − ψ(p))²`

(`hardy_phi`), where `(−Δφ)(p) = Σ_i (2 φ(p) − φ(p + e_i) − φ(p − e_i))` is the lattice
Laplacian. On one edge this is `(b − a)² ≥ (y − x)(b²/y − a²/x)` (`edge_phi`), whose difference
is `x y (b/y − a/x)²`, so the inequality is an equality for `ψ ∝ φ`: unlike the field of
`HardyCampo`, nothing is lost.

If the local energy `(−Δφ)/(2a² φ) − (k/a) c_p` is at least `λ` on every site, the energy of every
unit state of every box is at least `λ` (`energyE_ge_of_phi`), hence `limitE ≥ λ`
(`limitE_ge_of_phi`). The datum of the lower bound is a positive function and a pointwise check.
-/

namespace NRS3Hidrogeno

open Finset Filter

noncomputable section

/-- **The edge inequality of the ground-state representation.** -/
lemma edge_phi {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * (b ^ 2 / y - a ^ 2 / x) ≤ (b - a) ^ 2 := by
  have h : (b - a) ^ 2 - (y - x) * (b ^ 2 / y - a ^ 2 / x) = x * y * (b / y - a / x) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ x * y * (b / y - a / x) ^ 2 := by positivity
  linarith

/-- The local coefficient `(−Δφ)(p) / φ(p)`: the lattice Laplacian over `φ`. -/
def lapW (φ : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  ∑ i : Fin 3, ((φ p - φ (p + axis i)) + (φ p - φ (p - axis i))) / φ p

/-- **Hardy's inequality from a positive function `φ`**, for every finite support. -/
theorem hardy_phi (S : Finset (ℤ × ℤ × ℤ)) {φ : ℤ × ℤ × ℤ → ℝ} (hφ : ∀ p, 0 < φ p)
    (ψ : ℤ × ℤ × ℤ → ℝ) (hψ : ∀ p ∉ S, ψ p = 0) :
    ∑ p ∈ S, lapW φ p * ψ p ^ 2 ≤
      ∑ i : Fin 3, ∑ p ∈ edgeBase S i, (ψ (p + axis i) - ψ p) ^ 2 := by
  have per : ∀ i : Fin 3,
      ∑ p ∈ S, ((φ p - φ (p + axis i)) + (φ p - φ (p - axis i))) / φ p * ψ p ^ 2 ≤
        ∑ p ∈ edgeBase S i, (ψ (p + axis i) - ψ p) ^ 2 := by
    intro i
    have e1 : ∑ p ∈ edgeBase S i, (φ (p + axis i) - φ p) * (ψ p ^ 2 / φ p) =
        ∑ p ∈ S, (φ (p + axis i) - φ p) * (ψ p ^ 2 / φ p) :=
      sum_edgeBase_self S (fun p => (φ (p + axis i) - φ p) * (ψ p ^ 2 / φ p))
        (fun p hp => by simp [hψ p hp]) i
    have e2 : ∑ p ∈ edgeBase S i, (φ (p + axis i) - φ p) * (ψ (p + axis i) ^ 2 / φ (p + axis i)) =
        ∑ p ∈ S, (φ p - φ (p - axis i)) * (ψ p ^ 2 / φ p) := by
      have := sum_edgeBase_shift S
        (fun q => (φ q - φ (q - axis i)) * (ψ q ^ 2 / φ q))
        (fun p hp => by simp [hψ p hp]) i
      simpa only [add_sub_cancel_right] using this
    calc ∑ p ∈ S, ((φ p - φ (p + axis i)) + (φ p - φ (p - axis i))) / φ p * ψ p ^ 2
        = ∑ p ∈ edgeBase S i, (φ (p + axis i) - φ p) * (ψ (p + axis i) ^ 2 / φ (p + axis i)) -
          ∑ p ∈ edgeBase S i, (φ (p + axis i) - φ p) * (ψ p ^ 2 / φ p) := by
          rw [e1, e2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          have := (hφ p).ne'
          field_simp
          ring
      _ = ∑ p ∈ edgeBase S i, (φ (p + axis i) - φ p) *
            (ψ (p + axis i) ^ 2 / φ (p + axis i) - ψ p ^ 2 / φ p) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun p _ => edge_phi (hφ p) (hφ (p + axis i))
  calc ∑ p ∈ S, lapW φ p * ψ p ^ 2
      = ∑ i : Fin 3, ∑ p ∈ S,
          ((φ p - φ (p + axis i)) + (φ p - φ (p - axis i))) / φ p * ψ p ^ 2 := by
        unfold lapW
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => per i

/-- **A lower bound for the energy of every unit state of every box**, from a positive `φ` whose
local energy is at least `λ` on every site. -/
theorem energyE_ge_of_phi {k a w l : ℝ} (ha : 0 < a) {φ : ℤ × ℤ × ℤ → ℝ} (hφ : ∀ p, 0 < φ p)
    (hl : ∀ p, l ≤ lapW φ p / (2 * a ^ 2) - k / a * coulW w p) {M : ℕ} {ψ : ℤ × ℤ × ℤ → ℝ}
    (hψ : ψ ∈ UnitE M) : l ≤ energyE k a w (cuboE M) ψ := by
  have hH := hardy_phi (cuboE M) hφ ψ hψ.1
  have h2a : 0 < 2 * a ^ 2 := by positivity
  have hk : kineticFull a (cuboE M) ψ =
      1 / (2 * a ^ 2) * ∑ i : Fin 3, ∑ p ∈ edgeBase (cuboE M) i, (ψ (p + axis i) - ψ p) ^ 2 := rfl
  have hT : 1 / (2 * a ^ 2) * ∑ p ∈ cuboE M, lapW φ p * ψ p ^ 2 ≤ kineticFull a (cuboE M) ψ := by
    rw [hk]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum : l = ∑ p ∈ cuboE M, l * ψ p ^ 2 := by rw [← Finset.mul_sum, hψ.2, mul_one]
  have hpt : ∑ p ∈ cuboE M, l * ψ p ^ 2 ≤
      ∑ p ∈ cuboE M, (lapW φ p / (2 * a ^ 2) - k / a * coulW w p) * ψ p ^ 2 :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hl p) (sq_nonneg _)
  have hexp : ∑ p ∈ cuboE M, (lapW φ p / (2 * a ^ 2) - k / a * coulW w p) * ψ p ^ 2 =
      1 / (2 * a ^ 2) * ∑ p ∈ cuboE M, lapW φ p * ψ p ^ 2 -
        k / a * ∑ p ∈ cuboE M, coulW w p * ψ p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold energyE coulombE
  linarith [hT, hsum, hpt, hexp]

/-- The ground energy of a box is at least `λ`. -/
theorem le_groundE_of_phi {k a w l : ℝ} (ha : 0 < a) {φ : ℤ × ℤ × ℤ → ℝ} (hφ : ∀ p, 0 < φ p)
    (hl : ∀ p, l ≤ lapW φ p / (2 * a ^ 2) - k / a * coulW w p) {M : ℕ} (hM : 1 ≤ M) :
    l ≤ groundE k a w M := by
  have : Nonempty (UnitE M) := ⟨⟨trialE, trialE_unit hM⟩⟩
  exact le_ciInf fun ψ => energyE_ge_of_phi ha hφ hl ψ.2

/-- **The limit of the boxes is at least `λ`**, whatever the size of the box. -/
theorem limitE_ge_of_phi {k a w l : ℝ} (ha : 0 < a) {φ : ℤ × ℤ × ℤ → ℝ} (hφ : ∀ p, 0 < φ p)
    (hl : ∀ p, l ≤ lapW φ p / (2 * a ^ 2) - k / a * coulW w p) : l ≤ limitE k a w :=
  le_ciInf fun n => le_groundE_of_phi ha hφ hl (M := n + 1) (by omega)

end

end NRS3Hidrogeno
