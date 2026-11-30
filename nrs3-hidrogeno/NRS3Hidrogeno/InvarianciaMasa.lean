import Mathlib

/-!
# The mass defect is invariant under boosts: a massive state never reaches `c`

Units of the lattice are those of the Robertson–Schrödinger bound: saturation is `C_N = 1`, and the
defect `C_M = C_N² - 1` is a dimensionless number, with `c = 1`. A two-momentum is a pair
`k = (E, p)` in `1 + 1` dimensions and its squared mass is `E² - p²`.

* `masaSq_boost`: the squared mass does not change under a boost of any rapidity `φ`;
* `abs_vel_lt_one`: positive squared mass gives `|v| < 1`, with `v = p / E`;
* `abs_vel_eq_one`: zero squared mass (and `E ≠ 0`) gives `|v| = 1`;
* `nunca_llega_a_c`: a state with positive squared mass stays strictly below `c` after every boost;
* `luminal_siempre`: a state with zero squared mass is at `c` after every boost.

So changing the velocity never moves the defect: the passage from `C_M > 0` to `C_M = 0` cannot be
made by a boost. The relativistic facts are standard; what is added here is only their statement
for an arbitrary value `M` of the defect, to be instantiated with `C_M(d)`.
-/

namespace NRS3Hidrogeno.InvarianciaMasa

open Real

/-- The boost of rapidity `φ` acting on the two-momentum `(E, p)`, with `c = 1`. -/
noncomputable def boost (φ : ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  (k.1 * cosh φ - k.2 * sinh φ, k.2 * cosh φ - k.1 * sinh φ)

/-- The squared mass `E² - p²` of the two-momentum. -/
def masaSq (k : ℝ × ℝ) : ℝ := k.1 ^ 2 - k.2 ^ 2

/-- The velocity `v = p / E`. -/
noncomputable def vel (k : ℝ × ℝ) : ℝ := k.2 / k.1

/-- **The squared mass is invariant under every boost.** -/
theorem masaSq_boost (φ : ℝ) (k : ℝ × ℝ) : masaSq (boost φ k) = masaSq k := by
  have h := cosh_sq_sub_sinh_sq φ
  simp only [masaSq, boost]
  linear_combination (k.1 ^ 2 - k.2 ^ 2) * h

/-- Positive squared mass: strictly below `c`. -/
theorem abs_vel_lt_one {k : ℝ × ℝ} (hM : 0 < masaSq k) : |vel k| < 1 := by
  unfold masaSq at hM
  have hlt : |k.2| < |k.1| := sq_lt_sq.mp (by linarith)
  have hE : 0 < |k.1| := lt_of_le_of_lt (abs_nonneg _) hlt
  rw [vel, abs_div, div_lt_one hE]
  exact hlt

/-- Zero squared mass: exactly at `c`. -/
theorem abs_vel_eq_one {k : ℝ × ℝ} (hE : k.1 ≠ 0) (hM : masaSq k = 0) : |vel k| = 1 := by
  unfold masaSq at hM
  have heq : |k.2| = |k.1| := sq_eq_sq_iff_abs_eq_abs _ _ |>.mp (by linarith)
  rw [vel, abs_div, heq, div_self (abs_ne_zero.mpr hE)]

/-- For `E ≠ 0` the speed of light is reached exactly at zero squared mass. -/
theorem abs_vel_eq_one_iff {k : ℝ × ℝ} (hE : k.1 ≠ 0) (hM : 0 ≤ masaSq k) :
    |vel k| = 1 ↔ masaSq k = 0 := by
  refine ⟨fun h => ?_, abs_vel_eq_one hE⟩
  by_contra hne
  exact absurd h (abs_vel_lt_one (lt_of_le_of_ne hM (Ne.symm hne))).ne

/-- **A massive state never reaches `c`, whatever the boost.** -/
theorem nunca_llega_a_c {k : ℝ × ℝ} (hM : 0 < masaSq k) (φ : ℝ) : |vel (boost φ k)| < 1 :=
  abs_vel_lt_one (by rw [masaSq_boost]; exact hM)

/-- A boost of a nonzero luminal state keeps its energy nonzero. -/
lemma boost_fst_ne_zero {k : ℝ × ℝ} (hE : k.1 ≠ 0) (hM : masaSq k = 0) (φ : ℝ) :
    (boost φ k).1 ≠ 0 := by
  unfold masaSq at hM
  have hp : k.2 = k.1 ∨ k.2 = -k.1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  simp only [boost]
  rcases hp with hp | hp
  · rw [hp, ← mul_sub, cosh_sub_sinh]
    exact mul_ne_zero hE (exp_pos _).ne'
  · rw [hp, neg_mul, sub_neg_eq_add, ← mul_add, cosh_add_sinh]
    exact mul_ne_zero hE (exp_pos _).ne'

/-- **A luminal state stays at `c` after every boost.** -/
theorem luminal_siempre {k : ℝ × ℝ} (hE : k.1 ≠ 0) (hM : masaSq k = 0) (φ : ℝ) :
    |vel (boost φ k)| = 1 :=
  abs_vel_eq_one (boost_fst_ne_zero hE hM φ) (by rw [masaSq_boost]; exact hM)

end NRS3Hidrogeno.InvarianciaMasa
