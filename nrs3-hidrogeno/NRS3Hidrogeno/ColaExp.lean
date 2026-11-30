import Mathlib
import NRS3Hidrogeno.ColaExpAlgebra

/-!
# The exponential tail `exp (-a √RN)` is a supersolution far from the nucleus

For `φ q = exp (-a √(RN q))` the ratio of `φ` at a neighbour to `φ` at the site is
`exp (-a δ)`, with `δ = √RN(p ± e_i) - √RN(p)` and `|δ| ≤ 1` (`rr_diff_abs_le`). The estimate
`exp (-t) ≤ 1 - t + t² / 2 + (2 / 9) |t|³` (`Real.exp_bound`, `n = 3`) turns the Laplacian over `φ`
into the sums of `δ` and `δ²` bounded in `ColaExpAlgebra`, and gives `exp_tail_local_ge`.
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

/-- The exponential profile. -/
def expPhi (a : ℝ) (q : ℤ × ℤ × ℤ) : ℝ := Real.exp (-a * √(RN q))

lemma expPhi_pos (a : ℝ) (q : ℤ × ℤ × ℤ) : 0 < expPhi a q := Real.exp_pos _

/-- `1 - exp (-t) ≥ t - t² / 2 - (2 / 9) |t|³` for `|t| ≤ 1`. -/
lemma one_sub_exp_ge {t : ℝ} (ht : |t| ≤ 1) :
    t - t ^ 2 / 2 - 2 / 9 * |t| ^ 3 ≤ 1 - Real.exp (-t) := by
  have h := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h
  have h2 := (abs_le.1 h).2
  norm_num at h2
  nlinarith [h2]

/-- The ratio of `φ` at a neighbour to `φ` at the site. -/
lemma expPhi_ratio (a : ℝ) (q p : ℤ × ℤ × ℤ) :
    expPhi a q / expPhi a p = Real.exp (-(a * (√(RN q) - √(RN p)))) := by
  unfold expPhi
  rw [← Real.exp_sub]
  congr 1
  ring

/-- One side of an axis: a lower bound for `1 - φ(q) / φ(p)`. -/
lemma side_ge {a d : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 100) (hd : |d| ≤ 1) :
    a * d - a ^ 2 / 2 * d ^ 2 - 2 / 9 * a ^ 3 * d ^ 2 ≤ 1 - Real.exp (-(a * d)) := by
  have hat : |a * d| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    nlinarith [abs_nonneg d]
  have h := one_sub_exp_ge hat
  have h3 : |a * d| ^ 3 ≤ a ^ 3 * d ^ 2 := by
    rw [abs_mul, abs_of_pos ha, mul_pow]
    have : |d| ^ 3 ≤ d ^ 2 := by
      have h0 := abs_nonneg d
      have : |d| ^ 3 = |d| * |d| ^ 2 := by ring
      rw [this, ← sq_abs d]
      nlinarith [sq_nonneg |d|]
    have hp : 0 < a ^ 3 := by positivity
    nlinarith
  nlinarith [h, h3]

/-- **The exponential tail is a supersolution** far from the nucleus. -/
theorem exp_tail_local_ge {a N0 : ℝ} {p : ℤ × ℤ × ℤ} (ha : 0 < a) (ha1 : a ≤ 1 / 100)
    (hN0 : (25 : ℝ) ≤ N0) (hp : N0 ≤ RN p) :
    -(1 / 2) - 1 / (2 * a * N0 * √N0) - 1 / (2 * N0) - 2 * a / 9 * (1 + 1 / N0) ≤
      lapW (expPhi a) p / (2 * a ^ 2) - 1 / a * (1 / √(RN p)) := by
  have hN : 0 < N0 := by linarith
  have hRp : (25 : ℝ) ≤ RN p := le_trans hN0 hp
  have hR0 : 0 < RN p := by linarith
  set R := RN p with hR_def
  set r := √R with hr_def
  have hrp : 0 < r := Real.sqrt_pos.2 hR0
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  -- the Laplacian over `φ` as a sum of exponentials
  have hterm : ∀ i : Fin 3,
      ((expPhi a p - expPhi a (p + axis i)) + (expPhi a p - expPhi a (p - axis i))) / expPhi a p
        = (1 - Real.exp (-(a * (√(RN (p + axis i)) - r)))) +
          (1 - Real.exp (-(a * (√(RN (p - axis i)) - r)))) := by
    intro i
    have hne := (expPhi_pos a p).ne'
    rw [add_div, sub_div, sub_div, div_self hne, expPhi_ratio, expPhi_ratio]
  have hlap : lapW (expPhi a) p =
      ∑ i : Fin 3, ((1 - Real.exp (-(a * (√(RN (p + axis i)) - r)))) +
        (1 - Real.exp (-(a * (√(RN (p - axis i)) - r))))) := by
    unfold lapW
    exact Finset.sum_congr rfl fun i _ => hterm i
  -- the lower bound, axis by axis
  have hax : ∀ i : Fin 3,
      a * ((√(RN (p + axis i)) - r) + (√(RN (p - axis i)) - r))
        - (a ^ 2 / 2 + 2 / 9 * a ^ 3) *
          ((√(RN (p + axis i)) - r) ^ 2 + (√(RN (p - axis i)) - r) ^ 2)
        ≤ (1 - Real.exp (-(a * (√(RN (p + axis i)) - r)))) +
          (1 - Real.exp (-(a * (√(RN (p - axis i)) - r)))) := by
    intro i
    have h1 := side_ge ha ha1 (rr_diff_abs_le p i).1
    have h2 := side_ge ha ha1 (rr_diff_abs_le p i).2
    nlinarith [h1, h2]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) => hax i)
  rw [← hlap] at hsum
  have e1 : ∑ i : Fin 3, (a * ((√(RN (p + axis i)) - r) + (√(RN (p - axis i)) - r))
        - (a ^ 2 / 2 + 2 / 9 * a ^ 3) *
          ((√(RN (p + axis i)) - r) ^ 2 + (√(RN (p - axis i)) - r) ^ 2)) =
      a * ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i)) - 2 * r)
        - (a ^ 2 / 2 + 2 / 9 * a ^ 3) *
          ∑ i : Fin 3, ((√(RN (p + axis i)) - r) ^ 2 + (√(RN (p - axis i)) - r) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at hsum
  have hS1 := rr_sum_ge hRp
  have hS2 := rr_sq_sum_le hRp
  set S1 := ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i)) - 2 * r) with hS1_def
  set S2 := ∑ i : Fin 3, ((√(RN (p + axis i)) - r) ^ 2 + (√(RN (p - axis i)) - r) ^ 2)
    with hS2_def
  -- the constants
  have hc : 0 < a ^ 2 / 2 + 2 / 9 * a ^ 3 := by positivity
  have hlow : a * (2 / r - 1 / r ^ 3) - (a ^ 2 / 2 + 2 / 9 * a ^ 3) * (2 + 2 / R)
      ≤ lapW (expPhi a) p := by
    have := mul_le_mul_of_nonneg_left hS1 ha.le
    have := mul_le_mul_of_nonneg_left hS2 hc.le
    linarith
  -- divide by `2 a²`
  have hdiv : (a * (2 / r - 1 / r ^ 3) - (a ^ 2 / 2 + 2 / 9 * a ^ 3) * (2 + 2 / R)) /
      (2 * a ^ 2) ≤ lapW (expPhi a) p / (2 * a ^ 2) :=
    div_le_div_of_nonneg_right hlow (by positivity)
  have e2 : (a * (2 / r - 1 / r ^ 3) - (a ^ 2 / 2 + 2 / 9 * a ^ 3) * (2 + 2 / R)) /
      (2 * a ^ 2) - 1 / a * (1 / r) =
      -(1 / (2 * a * r ^ 3)) - 1 / 2 - 1 / (2 * R) - 2 * a / 9 * (1 + 1 / R) := by
    field_simp
    ring
  -- compare `R` with `N0`
  have hr3 : N0 * √N0 ≤ r ^ 3 := by
    have h1 : √N0 ≤ r := Real.sqrt_le_sqrt hp
    have h2 : r ^ 2 = R := hr2
    have hs0 : 0 ≤ √N0 := Real.sqrt_nonneg _
    have : r ^ 3 = R * r := by rw [pow_succ, h2]
    rw [this]
    exact mul_le_mul hp h1 hs0 hR0.le
  have hsN : 0 < √N0 := Real.sqrt_pos.2 hN
  have b1 : 1 / (2 * a * r ^ 3) ≤ 1 / (2 * a * N0 * √N0) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have b2 : 1 / (2 * R) ≤ 1 / (2 * N0) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have b3 : 1 / R ≤ 1 / N0 := one_div_le_one_div_of_le hN hp
  have b4 : 2 * a / 9 * (1 + 1 / R) ≤ 2 * a / 9 * (1 + 1 / N0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : 1 / a * (1 / r) = 1 / a * (1 / √R) := rfl
  linarith [hdiv, e2, b1, b2, b4]

end

end NRS3Hidrogeno
