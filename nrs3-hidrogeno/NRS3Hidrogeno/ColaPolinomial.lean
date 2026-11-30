import Mathlib
import NRS3Hidrogeno.CotaInferior

/-!
# The polynomial tail: `φ = 1 / RN` is a supersolution far from the nucleus

For `φ q = 1 / RN q` the lattice Laplacian over `φ` is, on one axis with coordinate `x` and
`R = RN p`,

`2 − R / (R + 2x + 1) − R / (R − 2x + 1)`.

On `0 ≤ x² ≤ R` this is bounded below by the chord `2 / (R + 1) − 8 R x² / ((R − 1)² (R + 1))`
(`axis_term_ge`); the three chords add up, since `x₀² + x₁² + x₂² = R`, to
`4 / (R + 1) + 2 (1 − 3R) / (R − 1)²`, which is at least `−3 / R` for `R ≥ 25`
(`chord_sum_ge`). This gives `lapW_inv_RN_ge`, and with the Coulomb weight
`1 / √(RN p) ≤ 1 / √N₀` the local energy of the tail is bounded below (`cola_local_ge`).
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

lemma xi_add_axis (p : ℤ × ℤ × ℤ) (i j : Fin 3) :
    xi (p + axis i) j = xi p j + if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [xi, axis]

lemma xi_sub_axis (p : ℤ × ℤ × ℤ) (i j : Fin 3) :
    xi (p - axis i) j = xi p j - if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [xi, axis]

lemma RN_add_axis (p : ℤ × ℤ × ℤ) (i : Fin 3) :
    RN (p + axis i) = RN p + 2 * xi p i + 1 := by
  simp only [RN, Fin.sum_univ_three, xi_add_axis]
  fin_cases i <;> simp <;> ring

lemma RN_sub_axis (p : ℤ × ℤ × ℤ) (i : Fin 3) :
    RN (p - axis i) = RN p - 2 * xi p i + 1 := by
  simp only [RN, Fin.sum_univ_three, xi_sub_axis]
  fin_cases i <;> simp <;> ring

lemma xi_sq_le_RN (p : ℤ × ℤ × ℤ) (i : Fin 3) : xi p i ^ 2 ≤ RN p := by
  rw [RN_eq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (xi p 0), sq_nonneg (xi p 1), sq_nonneg (xi p 2)]

/-- **One axis of the tail**: the term of `lapW (1 / RN)` is above a chord in `x²`. -/
lemma axis_term_ge {R x : ℝ} (hR : 1 < R) (hx : x ^ 2 ≤ R) :
    2 / (R + 1) - 8 * R * x ^ 2 / ((R - 1) ^ 2 * (R + 1)) ≤
      (1 / R - 1 / (R + 2 * x + 1) + (1 / R - 1 / (R - 2 * x + 1))) / (1 / R) := by
  have hR0 : 0 < R := by linarith
  have hA : 0 < R + 1 := by linarith
  have hp : 0 < R + 2 * x + 1 := by nlinarith [sq_nonneg (x + 1)]
  have hm : 0 < R - 2 * x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hd : (R - 1) ^ 2 ≤ (R + 2 * x + 1) * (R - 2 * x + 1) := by nlinarith
  have hd0 : 0 < (R + 2 * x + 1) * (R - 2 * x + 1) := mul_pos hp hm
  have hR1 : 0 < (R - 1) ^ 2 := by nlinarith
  have key : (1 / R - 1 / (R + 2 * x + 1) + (1 / R - 1 / (R - 2 * x + 1))) / (1 / R) -
      (2 / (R + 1) - 8 * R * x ^ 2 / ((R - 1) ^ 2 * (R + 1))) =
      8 * R * x ^ 2 / (R + 1) *
        (1 / (R - 1) ^ 2 - 1 / ((R + 2 * x + 1) * (R - 2 * x + 1))) := by
    field_simp
    ring
  have : 0 ≤ 8 * R * x ^ 2 / (R + 1) *
        (1 / (R - 1) ^ 2 - 1 / ((R + 2 * x + 1) * (R - 2 * x + 1))) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hR1 hd
  linarith

/-- The sum of the three chords is at least `−3 / R` for `R ≥ 25`. -/
lemma chord_sum_ge {R : ℝ} (hR : 25 ≤ R) :
    -(3 / R) ≤ 4 / (R + 1) + 2 * (1 - 3 * R) / (R - 1) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hA : 0 < R + 1 := by linarith
  have hB : 0 < (R - 1) ^ 2 := by nlinarith
  have : 0 ≤ 4 / (R + 1) + 2 * (1 - 3 * R) / (R - 1) ^ 2 + 3 / R := by
    have e : 4 / (R + 1) + 2 * (1 - 3 * R) / (R - 1) ^ 2 + 3 / R =
        (4 * R * (R - 1) ^ 2 + 2 * (1 - 3 * R) * R * (R + 1) + 3 * (R + 1) * (R - 1) ^ 2) /
          ((R + 1) * (R - 1) ^ 2 * R) := by
      have hB' : R - 1 ≠ 0 := by intro h; nlinarith
      have hA' : R + 1 ≠ 0 := hA.ne'
      have hR' : R ≠ 0 := hR0.ne'
      field_simp
    rw [e]
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hR) (sq_nonneg R), sq_nonneg R]
  linarith

lemma lapW_inv_RN_ge {p : ℤ × ℤ × ℤ} (hp : (25 : ℝ) ≤ RN p) :
    -(3 / RN p) ≤ lapW (fun q => 1 / RN q) p := by
  have hR : 1 < RN p := by linarith
  unfold lapW
  simp only [RN_add_axis, RN_sub_axis]
  have h := fun i : Fin 3 => axis_term_ge hR (xi_sq_le_RN p i)
  have hsum : ∑ i : Fin 3, xi p i ^ 2 = RN p := rfl
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) => h i)
  have e : ∑ i : Fin 3, (2 / (RN p + 1) - 8 * RN p * xi p i ^ 2 / ((RN p - 1) ^ 2 * (RN p + 1)))
      = 4 / (RN p + 1) + 2 * (1 - 3 * RN p) / (RN p - 1) ^ 2 := by
    have hA : RN p + 1 ≠ 0 := by linarith
    have hB : (RN p - 1) ^ 2 ≠ 0 := by nlinarith
    simp only [Fin.sum_univ_three]
    have h3 : xi p 0 ^ 2 + xi p 1 ^ 2 + xi p 2 ^ 2 = RN p := (RN_eq p).symm
    have : xi p 0 ^ 2 = RN p - xi p 1 ^ 2 - xi p 2 ^ 2 := by linarith
    rw [this]
    field_simp
    ring
  rw [e] at hs
  exact le_trans (chord_sum_ge hp) hs

theorem cola_local_ge {k a w N0 : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hN0 : (25 : ℝ) ≤ N0)
    {p : ℤ × ℤ × ℤ} (hp : N0 ≤ RN p) :
    -(3 / (2 * a ^ 2 * N0)) - k / a * (1 / √N0) ≤
      lapW (fun q => 1 / RN q) p / (2 * a ^ 2) - k / a * coulW w p := by
  have hN : 0 < N0 := by linarith
  have hRp : (25 : ℝ) ≤ RN p := le_trans hN0 hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [RN_zero] at hRp
    linarith
  have h1 := lapW_inv_RN_ge hRp
  have h2 : 3 / RN p ≤ 3 / N0 := div_le_div_of_nonneg_left (by norm_num) hN hp
  have h3 : -(3 / (2 * a ^ 2 * N0)) ≤ lapW (fun q => 1 / RN q) p / (2 * a ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : -(3 / (2 * a ^ 2 * N0)) * (2 * a ^ 2) = -(3 / N0) := by
      field_simp
    rw [this]
    linarith
  have h4 : coulW w p ≤ 1 / √N0 := by
    rw [coulW_of_ne hp0]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hN) (Real.sqrt_le_sqrt hp)
  have h5 : k / a * coulW w p ≤ k / a * (1 / √N0) :=
    mul_le_mul_of_nonneg_left h4 (div_nonneg hk ha.le)
  linarith

end

end NRS3Hidrogeno
