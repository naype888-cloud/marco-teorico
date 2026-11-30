import Mathlib
import NRS3Hidrogeno.LimiteEntero

/-!
# Blocks of the cube: when the energies add, and what the seam costs

A block is a finite set of sites with a state supported on it. Two blocks are *connected* when an
axis step joins a site of one to a site of the other. The energy form `energyE` is quadratic, so
for two blocks with disjoint supports

`E(ψ₁ + ψ₂) = E(ψ₁) + E(ψ₂) + seam`,

where the seam is a sum over the axis edges that join the two blocks, and nothing else
(`energyE_add_of_disjoint`). If no axis step joins them, the seam is `0` and the energies add
exactly (`energyE_add_of_not_connected`): `2 + 2 = 4`. Blocks that touch pay only along the
common edges.

This is the single-electron form of the rule. The Pauli exclusion between electrons (the Slater
determinant vanishes on a shared site) and the electron-electron Coulomb term are not here.
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

/-- Two blocks are connected when an axis step joins a site of one to a site of the other. -/
def Connected (S₁ S₂ : Finset (ℤ × ℤ × ℤ)) : Prop :=
  ∃ (i : Fin 3) (p : ℤ × ℤ × ℤ), (p ∈ S₁ ∧ p + axis i ∈ S₂) ∨ (p ∈ S₂ ∧ p + axis i ∈ S₁)

variable {S₁ S₂ : Finset (ℤ × ℤ × ℤ)} {ψ₁ ψ₂ : ℤ × ℤ × ℤ → ℝ}

/-- Disjoint supports: the product of the two states vanishes at every site. -/
lemma mul_eq_zero_of_disjoint (hd : Disjoint S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) (q : ℤ × ℤ × ℤ) : ψ₁ q * ψ₂ q = 0 := by
  by_cases hq : q ∈ S₁
  · have : q ∉ S₂ := Finset.disjoint_left.1 hd hq
    rw [h₂ q this, mul_zero]
  · rw [h₁ q hq, zero_mul]

/-- The seam: minus the sum, over the axis edges, of the products of the two states across the
edge, divided by `a²`. -/
def seam (a : ℝ) (U : Finset (ℤ × ℤ × ℤ)) (ψ₁ ψ₂ : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  -(1 / a ^ 2) * ∑ i : Fin 3, ∑ p ∈ edgeBase U i,
    (ψ₁ (p + axis i) * ψ₂ p + ψ₁ p * ψ₂ (p + axis i))

/-- On an edge, the product of the differences of two states with disjoint supports is minus the
products across the edge. -/
lemma diff_mul_of_disjoint (hd : Disjoint S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) (i : Fin 3) (p : ℤ × ℤ × ℤ) :
    (ψ₁ (p + axis i) - ψ₁ p) * (ψ₂ (p + axis i) - ψ₂ p) =
      -(ψ₁ (p + axis i) * ψ₂ p + ψ₁ p * ψ₂ (p + axis i)) := by
  have e1 := mul_eq_zero_of_disjoint hd h₁ h₂ (p + axis i)
  have e2 := mul_eq_zero_of_disjoint hd h₁ h₂ p
  linarith [show (ψ₁ (p + axis i) - ψ₁ p) * (ψ₂ (p + axis i) - ψ₂ p) =
    ψ₁ (p + axis i) * ψ₂ (p + axis i) - (ψ₁ (p + axis i) * ψ₂ p + ψ₁ p * ψ₂ (p + axis i)) +
      ψ₁ p * ψ₂ p by ring]

/-- **The kinetic form of two blocks with disjoint supports** is the sum of their kinetic forms
plus the seam. -/
theorem kineticFull_add_of_disjoint (a : ℝ) (hd : Disjoint S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) :
    kineticFull a (S₁ ∪ S₂) (ψ₁ + ψ₂) =
      kineticFull a S₁ ψ₁ + kineticFull a S₂ ψ₂ + seam a (S₁ ∪ S₂) ψ₁ ψ₂ := by
  rw [← kineticFull_congr a Finset.subset_union_left ψ₁ h₁,
    ← kineticFull_congr a Finset.subset_union_right ψ₂ h₂]
  have key : ∀ (i : Fin 3) (p : ℤ × ℤ × ℤ),
      ((ψ₁ + ψ₂) (p + axis i) - (ψ₁ + ψ₂) p) ^ 2 =
        (ψ₁ (p + axis i) - ψ₁ p) ^ 2 + (ψ₂ (p + axis i) - ψ₂ p) ^ 2 +
          -2 * (ψ₁ (p + axis i) * ψ₂ p + ψ₁ p * ψ₂ (p + axis i)) := by
    intro i p
    have h := diff_mul_of_disjoint hd h₁ h₂ i p
    have e : (ψ₁ + ψ₂) (p + axis i) - (ψ₁ + ψ₂) p =
        (ψ₁ (p + axis i) - ψ₁ p) + (ψ₂ (p + axis i) - ψ₂ p) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    nlinarith [h]
  unfold kineticFull seam
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The Coulomb form of two blocks with disjoint supports** is the sum of the two. -/
theorem coulombE_add_of_disjoint (k a w : ℝ) (hd : Disjoint S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) :
    coulombE k a w (S₁ ∪ S₂) (ψ₁ + ψ₂) = coulombE k a w S₁ ψ₁ + coulombE k a w S₂ ψ₂ := by
  rw [← coulombE_congr k a w Finset.subset_union_left ψ₁ h₁,
    ← coulombE_congr k a w Finset.subset_union_right ψ₂ h₂]
  unfold coulombE
  have key : ∀ p, coulW w p * (ψ₁ + ψ₂) p ^ 2 =
      coulW w p * ψ₁ p ^ 2 + coulW w p * ψ₂ p ^ 2 := by
    intro p
    have h := mul_eq_zero_of_disjoint hd h₁ h₂ p
    have e : (ψ₁ p + ψ₂ p) ^ 2 = ψ₁ p ^ 2 + ψ₂ p ^ 2 + 2 * (ψ₁ p * ψ₂ p) := by ring
    simp only [Pi.add_apply]
    rw [e, h]; ring
  simp only [key, Finset.sum_add_distrib]
  ring

/-- **The energy form of two blocks with disjoint supports**: the sum of the energies plus the
seam, which lives only on the edges that join the two blocks. -/
theorem energyE_add_of_disjoint (k a w : ℝ) (hd : Disjoint S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) :
    energyE k a w (S₁ ∪ S₂) (ψ₁ + ψ₂) =
      energyE k a w S₁ ψ₁ + energyE k a w S₂ ψ₂ + seam a (S₁ ∪ S₂) ψ₁ ψ₂ := by
  unfold energyE
  rw [kineticFull_add_of_disjoint a hd h₁ h₂, coulombE_add_of_disjoint k a w hd h₁ h₂]
  ring

/-- If no axis step joins the blocks, every term of the seam vanishes. -/
lemma seam_eq_zero_of_not_connected (a : ℝ) (hc : ¬ Connected S₁ S₂) (h₁ : ∀ p ∉ S₁, ψ₁ p = 0)
    (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) (U : Finset (ℤ × ℤ × ℤ)) : seam a U ψ₁ ψ₂ = 0 := by
  unfold seam
  have : ∀ (i : Fin 3) (p : ℤ × ℤ × ℤ),
      ψ₁ (p + axis i) * ψ₂ p + ψ₁ p * ψ₂ (p + axis i) = 0 := by
    intro i p
    have a1 : ψ₁ (p + axis i) * ψ₂ p = 0 := by
      by_contra h
      have h1 : ψ₁ (p + axis i) ≠ 0 := left_ne_zero_of_mul h
      have h2 : ψ₂ p ≠ 0 := right_ne_zero_of_mul h
      exact hc ⟨i, p, Or.inr ⟨by_contra fun hp => h2 (h₂ p hp),
        by_contra fun hp => h1 (h₁ _ hp)⟩⟩
    have a2 : ψ₁ p * ψ₂ (p + axis i) = 0 := by
      by_contra h
      have h1 : ψ₁ p ≠ 0 := left_ne_zero_of_mul h
      have h2 : ψ₂ (p + axis i) ≠ 0 := right_ne_zero_of_mul h
      exact hc ⟨i, p, Or.inl ⟨by_contra fun hp => h1 (h₁ p hp),
        by_contra fun hp => h2 (h₂ _ hp)⟩⟩
    rw [a1, a2]; ring
  simp [this]

/-- **`2 + 2 = 4`**: two blocks with disjoint supports that no axis step joins have exactly the
sum of their energies. -/
theorem energyE_add_of_not_connected (k a w : ℝ) (hd : Disjoint S₁ S₂) (hc : ¬ Connected S₁ S₂)
    (h₁ : ∀ p ∉ S₁, ψ₁ p = 0) (h₂ : ∀ p ∉ S₂, ψ₂ p = 0) :
    energyE k a w (S₁ ∪ S₂) (ψ₁ + ψ₂) = energyE k a w S₁ ψ₁ + energyE k a w S₂ ψ₂ := by
  rw [energyE_add_of_disjoint k a w hd h₁ h₂, seam_eq_zero_of_not_connected a hc h₁ h₂]
  ring

end

end NRS3Hidrogeno
