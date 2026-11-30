import Mathlib
import NRS3Hidrogeno.CotaInferior

/-!
# The local energy of a symmetric `φ` depends only on the sorted absolute coordinates

If `φ` on `ℤ³` is invariant under the sign change of each coordinate and under the swaps of two
coordinates, the local energy `lapW φ / (2 a²) - (k / a) c` at a site is the same at every site of
its orbit under the group of the cube. Hence a pointwise inequality needs to be checked only on the
triples `x ≥ y ≥ z ≥ 0` (`loc_eq_sorted`).
-/

namespace NRS3Hidrogeno

noncomputable section

namespace Simetria

/-- The local energy at a site. -/
def Loc (φ : ℤ × ℤ × ℤ → ℝ) (a k w : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  lapW φ p / (2 * a ^ 2) - k / a * coulW w p

/-- `φ` is invariant under the sign change of each coordinate and the swaps of two coordinates. -/
structure Symm (φ : ℤ × ℤ × ℤ → ℝ) : Prop where
  hx : ∀ x y z : ℤ, φ (-x, y, z) = φ (x, y, z)
  hy : ∀ x y z : ℤ, φ (x, -y, z) = φ (x, y, z)
  hz : ∀ x y z : ℤ, φ (x, y, -z) = φ (x, y, z)
  h01 : ∀ x y z : ℤ, φ (y, x, z) = φ (x, y, z)
  h12 : ∀ x y z : ℤ, φ (x, z, y) = φ (x, y, z)

lemma lapW_mk (φ : ℤ × ℤ × ℤ → ℝ) (x y z : ℤ) :
    lapW φ (x, y, z) =
      (6 * φ (x, y, z) - (φ (x + 1, y, z) + φ (x - 1, y, z) + φ (x, y + 1, z) +
        φ (x, y - 1, z) + φ (x, y, z + 1) + φ (x, y, z - 1))) / φ (x, y, z) := by
  unfold lapW
  simp only [Fin.sum_univ_three, axis, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  have h : φ (x, y, z) ≠ 0 ∨ φ (x, y, z) = 0 := by tauto
  rcases h with h | h
  · field_simp
    ring
  · simp [h]

lemma RN_mk (x y z : ℤ) : RN ((x, y, z) : ℤ × ℤ × ℤ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
  rw [RN_eq]
  simp [xi]

lemma coulW_congr {w : ℝ} {p q : ℤ × ℤ × ℤ} (h : RN p = RN q) (h0 : p = 0 ↔ q = 0) :
    coulW w p = coulW w q := by
  unfold coulW
  by_cases hp : p = 0
  · have hq : q = 0 := h0.1 hp
    simp [hp, hq]
  · have hq : q ≠ 0 := fun hq => hp (h0.2 hq)
    simp [hp, hq, h]

variable {φ : ℤ × ℤ × ℤ → ℝ} {a k w : ℝ}

lemma loc_neg_x (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (-x, y, z) = Loc φ a k w (x, y, z) := by
  unfold Loc
  rw [lapW_mk, lapW_mk, coulW_congr (q := (x, y, z)) (by rw [RN_mk, RN_mk]; push_cast; ring)
    (by simp)]
  have e1 : φ (-x + 1, y, z) = φ (x - 1, y, z) := by
    have := hφ.hx (x - 1) y z; rwa [show -(x - 1) = -x + 1 by ring] at this
  have e2 : φ (-x - 1, y, z) = φ (x + 1, y, z) := by
    have := hφ.hx (x + 1) y z; rwa [show -(x + 1) = -x - 1 by ring] at this
  rw [hφ.hx x y z, e1, e2, hφ.hx x (y + 1) z, hφ.hx x (y - 1) z, hφ.hx x y (z + 1),
    hφ.hx x y (z - 1)]
  ring

lemma loc_neg_y (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (x, -y, z) = Loc φ a k w (x, y, z) := by
  unfold Loc
  rw [lapW_mk, lapW_mk, coulW_congr (q := (x, y, z)) (by rw [RN_mk, RN_mk]; push_cast; ring)
    (by simp)]
  have e1 : φ (x, -y + 1, z) = φ (x, y - 1, z) := by
    have := hφ.hy x (y - 1) z; rwa [show -(y - 1) = -y + 1 by ring] at this
  have e2 : φ (x, -y - 1, z) = φ (x, y + 1, z) := by
    have := hφ.hy x (y + 1) z; rwa [show -(y + 1) = -y - 1 by ring] at this
  rw [hφ.hy x y z, e1, e2, hφ.hy (x + 1) y z, hφ.hy (x - 1) y z, hφ.hy x y (z + 1),
    hφ.hy x y (z - 1)]
  ring

lemma loc_neg_z (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (x, y, -z) = Loc φ a k w (x, y, z) := by
  unfold Loc
  rw [lapW_mk, lapW_mk, coulW_congr (q := (x, y, z)) (by rw [RN_mk, RN_mk]; push_cast; ring)
    (by simp)]
  have e1 : φ (x, y, -z + 1) = φ (x, y, z - 1) := by
    have := hφ.hz x y (z - 1); rwa [show -(z - 1) = -z + 1 by ring] at this
  have e2 : φ (x, y, -z - 1) = φ (x, y, z + 1) := by
    have := hφ.hz x y (z + 1); rwa [show -(z + 1) = -z - 1 by ring] at this
  rw [hφ.hz x y z, e1, e2, hφ.hz (x + 1) y z, hφ.hz (x - 1) y z, hφ.hz x (y + 1) z,
    hφ.hz x (y - 1) z]
  ring

lemma loc_swap01 (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (y, x, z) = Loc φ a k w (x, y, z) := by
  unfold Loc
  rw [lapW_mk, lapW_mk, coulW_congr (q := (x, y, z)) (by rw [RN_mk, RN_mk]; ring)
    (by simp [Prod.ext_iff, and_left_comm])]
  rw [hφ.h01 x y z, hφ.h01 x (y + 1) z, hφ.h01 x (y - 1) z, hφ.h01 (x + 1) y z,
    hφ.h01 (x - 1) y z, hφ.h01 x y (z + 1), hφ.h01 x y (z - 1)]
  ring

lemma loc_swap12 (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (x, z, y) = Loc φ a k w (x, y, z) := by
  unfold Loc
  rw [lapW_mk, lapW_mk, coulW_congr (q := (x, y, z)) (by rw [RN_mk, RN_mk]; ring)
    (by simp [Prod.ext_iff]; try tauto)]
  rw [hφ.h12 x y z, hφ.h12 x y (z + 1), hφ.h12 x y (z - 1), hφ.h12 x (y + 1) z,
    hφ.h12 x (y - 1) z, hφ.h12 (x + 1) y z, hφ.h12 (x - 1) y z]
  ring

/-- The local energy at `(|x|, y, z)` equals the one at `(x, y, z)`. -/
lemma loc_abs_x (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (|x|, y, z) = Loc φ a k w (x, y, z) := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, loc_neg_x hφ]

lemma loc_abs_y (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (x, |y|, z) = Loc φ a k w (x, y, z) := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, loc_neg_y hφ]

lemma loc_abs_z (hφ : Symm φ) (x y z : ℤ) : Loc φ a k w (x, y, |z|) = Loc φ a k w (x, y, z) := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, loc_neg_z hφ]

/-- The local energy at `(|x|, |y|, |z|)` equals the one at `(x, y, z)`. -/
lemma loc_abs (hφ : Symm φ) (x y z : ℤ) :
    Loc φ a k w (|x|, |y|, |z|) = Loc φ a k w (x, y, z) := by
  rw [loc_abs_z hφ, loc_abs_y hφ, loc_abs_x hφ]

/-- Permutations of three integers: all six orderings reduce to swaps of two coordinates. -/
lemma loc_perm (hφ : Symm φ) (x y z : ℤ) :
    Loc φ a k w (y, x, z) = Loc φ a k w (x, y, z) ∧ Loc φ a k w (x, z, y) = Loc φ a k w (x, y, z) ∧
    Loc φ a k w (y, z, x) = Loc φ a k w (x, y, z) ∧ Loc φ a k w (z, x, y) = Loc φ a k w (x, y, z) ∧
    Loc φ a k w (z, y, x) = Loc φ a k w (x, y, z) := by
  have h3 : Loc φ a k w (y, z, x) = Loc φ a k w (x, y, z) := by
    rw [← loc_swap12 hφ y z x, loc_swap01 hφ x y z]
  refine ⟨loc_swap01 hφ x y z, loc_swap12 hφ x y z, h3, ?_, ?_⟩
  · rw [loc_swap01 hφ x z y, loc_swap12 hφ x y z]
  · rw [loc_swap01 hφ y z x, h3]

/-- **The local energy at any site equals the one at a sorted triple of naturals.** -/
lemma loc_sorted (hφ : Symm φ) (a' b' c' : ℕ) :
    ∃ x y z : ℕ, y ≤ x ∧ z ≤ y ∧ x * x + y * y + z * z = a' * a' + b' * b' + c' * c' ∧
      Loc φ a k w ((a' : ℤ), (b' : ℤ), (c' : ℤ)) = Loc φ a k w ((x : ℤ), (y : ℤ), (z : ℤ)) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := loc_perm (a := a) (k := k) (w := w) hφ (a' : ℤ) (b' : ℤ) (c' : ℤ)
  rcases le_total a' b' with h1 | h1 <;> rcases le_total b' c' with h2 | h2 <;>
    rcases le_total a' c' with h3 | h3
  · exact ⟨c', b', a', h2, h1, by ring, p5.symm⟩
  · exact ⟨c', b', a', h2, h1, by ring, p5.symm⟩
  · exact ⟨b', c', a', h2, h3, by ring, p3.symm⟩
  · exact ⟨b', a', c', h1, h3, by ring, p1.symm⟩
  · exact ⟨c', a', b', h3, h1, by ring, p4.symm⟩
  · exact ⟨a', c', b', h3, h2, by ring, p2.symm⟩
  · exact ⟨c', a', b', h3, h1, by ring, p4.symm⟩
  · exact ⟨a', b', c', h1, h2, rfl, rfl⟩

end Simetria

end

end NRS3Hidrogeno
