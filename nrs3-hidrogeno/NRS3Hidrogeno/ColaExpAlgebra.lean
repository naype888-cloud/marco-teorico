import Mathlib
import NRS3Hidrogeno.ColaPolinomial

/-!
# The algebra of the exponential tail

For `R = RN p`, `r = √R` and `x = xi p i`, the neighbours along one axis are at distances
`√(R + 2x + 1)` and `√(R − 2x + 1)`. The sum of the two is concave in `x²`, so it lies above the
chord between `x² = 0` and `x² = R` (`axis_pair_ge`); the three chords add up, since
`x₀² + x₁² + x₂² = R`, to `4 √(R + 1) + 2 r` (`sum_pair_ge`). From it:

* `rr_diff_abs_le`: each neighbour distance differs from `r` by at most `1`;
* `rr_sum_ge`: the second difference of `r` is at least `2 / r − 1 / r³`;
* `rr_sq_sum_le`: the sum of the squared differences is at most `2 + 2 / R`.
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

/-- **One axis**: the two neighbour distances lie above the chord in `x²`. -/
lemma axis_pair_ge {R x : ℝ} (hR : 1 ≤ R) (hx : x ^ 2 ≤ R) :
    2 * √(R + 1) - 2 * (√(R + 1) - √R) * (x ^ 2 / R) ≤ √(R + 2 * x + 1) + √(R - 2 * x + 1) := by
  have hR0 : 0 < R := by linarith
  set r := √R with hr_def
  set s := √(R + 1) with hs_def
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  have hs2 : s ^ 2 = R + 1 := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hpa : 0 ≤ R + 2 * x + 1 := by nlinarith [sq_nonneg (x + 1)]
  have hpb : 0 ≤ R - 2 * x + 1 := by nlinarith [sq_nonneg (x - 1)]
  set a := √(R + 2 * x + 1) with ha_def
  set b := √(R - 2 * x + 1) with hb_def
  have ha2 : a ^ 2 = R + 2 * x + 1 := Real.sq_sqrt hpa
  have hb2 : b ^ 2 = R - 2 * x + 1 := Real.sq_sqrt hpb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  set t := x ^ 2 / R with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht_def, div_le_one hR0]; exact hx
  have htR : x ^ 2 = t * R := by rw [ht_def]; field_simp
  -- the chord for the product `a b`
  have hab2 : (a * b) ^ 2 = (R + 1) ^ 2 - 4 * x ^ 2 := by
    rw [mul_pow, ha2, hb2]; ring
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hq : (R + 1) - 2 * t ≤ a * b := by
    by_contra h
    rw [not_le] at h
    have hpos : 0 ≤ a * b := hab0
    have h1 : (a * b) ^ 2 < ((R + 1) - 2 * t) ^ 2 := by nlinarith
    rw [hab2, htR] at h1
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  have hsum2 : (a + b) ^ 2 ≥ 4 * (R + 1) - 4 * t := by
    have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    rw [this, ha2, hb2]; linarith
  -- the chord value
  set m := s - r with hm_def
  have hm : 2 * s * m = m ^ 2 + 1 := by
    rw [hm_def]; nlinarith
  have hL0 : 0 ≤ 2 * s - 2 * m * t := by
    have : m ≤ s := by rw [hm_def]; linarith
    nlinarith
  have hL2 : (2 * s - 2 * m * t) ^ 2 ≤ 4 * (R + 1) - 4 * t := by
    have e : 4 * (R + 1) - 4 * t - (2 * s - 2 * m * t) ^ 2 = 4 * m ^ 2 * t * (1 - t) := by
      linear_combination (-4) * hs2 + (4 * t) * hm
    nlinarith [mul_nonneg (sq_nonneg m) (mul_nonneg ht0 (sub_nonneg.2 ht1))]
  have hfin : 2 * s - 2 * m * t ≤ a + b := by
    by_contra h
    rw [not_le] at h
    have hpos : 0 ≤ a + b := by positivity
    have hp2 : 0 < (2 * s - 2 * m * t) + (a + b) := by linarith
    have h7 := mul_pos (sub_pos.2 h) hp2
    have e7 : ((2 * s - 2 * m * t) - (a + b)) * ((2 * s - 2 * m * t) + (a + b)) =
        (2 * s - 2 * m * t) ^ 2 - (a + b) ^ 2 := by ring
    rw [e7] at h7
    linarith
  calc 2 * s - 2 * (s - r) * t = 2 * s - 2 * m * t := by rw [hm_def]
    _ ≤ a + b := hfin

/-- The three chords add up to `4 √(R + 1) + 2 √R`. -/
lemma sum_pair_ge {p : ℤ × ℤ × ℤ} (hp : 1 ≤ RN p) :
    4 * √(RN p + 1) + 2 * √(RN p) ≤
      ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i))) := by
  have hR0 : 0 < RN p := by linarith
  have h := fun i : Fin 3 => axis_pair_ge hp (xi_sq_le_RN p i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) => h i)
  simp only [RN_add_axis, RN_sub_axis]
  have hsum : ∑ i : Fin 3, xi p i ^ 2 = RN p := rfl
  have e : ∑ i : Fin 3, (2 * √(RN p + 1) - 2 * (√(RN p + 1) - √(RN p)) * (xi p i ^ 2 / RN p))
      = 6 * √(RN p + 1) - 2 * (√(RN p + 1) - √(RN p)) := by
    simp only [Fin.sum_univ_three]
    have h3 : xi p 0 ^ 2 + xi p 1 ^ 2 + xi p 2 ^ 2 = RN p := (RN_eq p).symm
    have : (xi p 0 ^ 2 / RN p + xi p 1 ^ 2 / RN p + xi p 2 ^ 2 / RN p) = 1 := by
      rw [← add_div, ← add_div, h3, div_self hR0.ne']
    linear_combination (-2 * (√(RN p + 1) - √(RN p))) * this
  rw [e] at hs
  linarith

/-- Each neighbour distance differs from the distance of the site by at most `1`. -/
lemma rr_diff_abs_le (p : ℤ × ℤ × ℤ) (i : Fin 3) :
    |√(RN (p + axis i)) - √(RN p)| ≤ 1 ∧ |√(RN (p - axis i)) - √(RN p)| ≤ 1 := by
  have hx := xi_sq_le_RN p i
  have hR0 : 0 ≤ RN p := by rw [RN_eq]; positivity
  set r := √(RN p) with hr_def
  have hr2 : r ^ 2 = RN p := Real.sq_sqrt hR0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hxr : |xi p i| ≤ r := by
    exact Real.abs_le_sqrt hx
  have hxl := (abs_le.1 hxr)
  have key : ∀ u : ℝ, 0 ≤ RN p + u + 1 → |u| ≤ 2 * r → |√(RN p + u + 1) - r| ≤ 1 := by
    intro u hu hur
    have hu' := abs_le.1 hur
    have hq0 := Real.sqrt_nonneg (RN p + u + 1)
    have hq2 : √(RN p + u + 1) ^ 2 = RN p + u + 1 := Real.sq_sqrt hu
    rw [abs_le]
    constructor
    · by_contra h
      rw [not_le] at h
      nlinarith
    · by_contra h
      rw [not_le] at h
      nlinarith
  rw [RN_add_axis, RN_sub_axis]
  constructor
  · have := key (2 * xi p i) (by nlinarith [sq_nonneg (xi p i + 1)])
      (by rw [abs_mul]; norm_num; linarith)
    simpa [add_assoc] using this
  · have := key (-(2 * xi p i)) (by nlinarith [sq_nonneg (xi p i - 1)])
      (by rw [abs_neg, abs_mul]; norm_num; linarith)
    simpa [sub_eq_add_neg, add_assoc] using this

/-- **The second difference of the distance**. -/
lemma rr_sum_ge {p : ℤ × ℤ × ℤ} (hp : (25 : ℝ) ≤ RN p) :
    2 / √(RN p) - 1 / √(RN p) ^ 3 ≤
      ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i)) - 2 * √(RN p)) := by
  have hR1 : 1 ≤ RN p := by linarith
  have hR0 : 0 < RN p := by linarith
  have h := sum_pair_ge hR1
  have e : ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i)) - 2 * √(RN p)) =
      ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i))) - 6 * √(RN p) := by
    simp [Finset.sum_sub_distrib]; ring
  rw [e]
  set r := √(RN p) with hr_def
  set s := √(RN p + 1) with hs_def
  have hr2 : r ^ 2 = RN p := Real.sq_sqrt hR0.le
  have hs2 : s ^ 2 = RN p + 1 := Real.sq_sqrt (by linarith)
  have hr5 : 5 ≤ r := by nlinarith [Real.sqrt_nonneg (RN p)]
  have hrp : 0 < r := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsr : s ≤ r + 1 / (2 * r) := by
    by_contra hc
    rw [not_le] at hc
    have : (r + 1 / (2 * r)) ^ 2 < s ^ 2 := by nlinarith [one_div_pos.2 (by linarith : 0 < 2 * r)]
    have e2 : (r + 1 / (2 * r)) ^ 2 = r ^ 2 + 1 + 1 / (4 * r ^ 2) := by
      field_simp; ring
    rw [e2, hs2, ← hr2] at this
    have : 0 < 1 / (4 * r ^ 2) := by positivity
    linarith
  have hd : (s - r) * (s + r) = 1 := by nlinarith
  have hsr' : 8 * r / (4 * r ^ 2 + 1) ≤ 4 * (s - r) := by
    have hpos : 0 < s + r := by linarith
    have h1 : s + r ≤ 2 * r + 1 / (2 * r) := by linarith
    have : 4 * (s - r) = 4 / (s + r) := by field_simp; nlinarith
    rw [this]
    have e3 : 8 * r / (4 * r ^ 2 + 1) = 4 / (2 * r + 1 / (2 * r)) := by
      field_simp; ring
    rw [e3]
    exact div_le_div_of_nonneg_left (by norm_num) hpos h1
  have hfin : 2 / r - 1 / r ^ 3 ≤ 8 * r / (4 * r ^ 2 + 1) := by
    rw [div_sub_div _ _ hrp.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hrp 3, pow_pos hrp 4, pow_pos hrp 5, pow_pos hrp 6]
  linarith

/-- **The squared differences**. -/
lemma rr_sq_sum_le {p : ℤ × ℤ × ℤ} (hp : (25 : ℝ) ≤ RN p) :
    ∑ i : Fin 3, ((√(RN (p + axis i)) - √(RN p)) ^ 2 + (√(RN (p - axis i)) - √(RN p)) ^ 2) ≤
      2 + 2 / RN p := by
  have hR1 : 1 ≤ RN p := by linarith
  have hR0 : 0 < RN p := by linarith
  have h := sum_pair_ge hR1
  have hsq : ∀ i : Fin 3, (√(RN (p + axis i)) - √(RN p)) ^ 2 + (√(RN (p - axis i)) - √(RN p)) ^ 2
      = 4 * RN p + 2 - 2 * √(RN p) * (√(RN (p + axis i)) + √(RN (p - axis i))) := by
    intro i
    have h1 := xi_sq_le_RN p i
    have hpa : 0 ≤ RN (p + axis i) := by rw [RN_eq]; positivity
    have hpb : 0 ≤ RN (p - axis i) := by rw [RN_eq]; positivity
    have e1 := Real.sq_sqrt hpa
    have e2 := Real.sq_sqrt hpb
    have e3 := Real.sq_sqrt hR0.le
    have hA := RN_add_axis p i
    have hB := RN_sub_axis p i
    linear_combination e1 + e2 + 2 * e3 + hA + hB
  simp only [hsq]
  set r := √(RN p) with hr_def
  set s := √(RN p + 1) with hs_def
  have hr2 : r ^ 2 = RN p := Real.sq_sqrt hR0.le
  have hs2 : s ^ 2 = RN p + 1 := Real.sq_sqrt (by linarith)
  have hrp : 0 < r := Real.sqrt_pos.2 hR0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hrs : RN p + 1 / 2 - 1 / (4 * RN p) ≤ r * s := by
    have hprod : r * s = √(RN p * (RN p + 1)) := by
      rw [hr_def, hs_def, ← Real.sqrt_mul hR0.le]
    rw [hprod]
    apply Real.le_sqrt_of_sq_le
    have : (RN p + 1 / 2 - 1 / (4 * RN p)) ^ 2 =
        RN p * (RN p + 1) - 1 / 4 - 1 / (4 * RN p) + 1 / (16 * RN p ^ 2) := by
      field_simp; ring
    rw [this]
    have h1 : 1 / (16 * RN p ^ 2) ≤ 1 / (4 * RN p) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  have e : ∑ i : Fin 3, (4 * RN p + 2 - 2 * r * (√(RN (p + axis i)) + √(RN (p - axis i)))) =
      12 * RN p + 6 - 2 * r * ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp; ring
  rw [e]
  have h2 : 2 * r * (4 * s + 2 * r) ≤
      2 * r * ∑ i : Fin 3, (√(RN (p + axis i)) + √(RN (p - axis i))) := by
    apply mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : 2 / RN p = 8 * (1 / (4 * RN p)) := by field_simp; ring
  have h6 : 2 * r * (4 * s + 2 * r) = 8 * (r * s) + 4 * r ^ 2 := by ring
  linarith

end

end NRS3Hidrogeno
