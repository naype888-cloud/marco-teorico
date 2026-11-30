import Mathlib
import NRS3Hidrogeno.CertificadoUpFinal
import NRS3Hidrogeno.CertificadoComptonC

/-!
# The weight of the nucleus cell, derived

In the cube of step `a`, the nucleus lies inside the cell `0` (at the step of Compton it is `~460`
times smaller than the cell). If the state of the cell is uniform on it, its Coulomb potential is
`-(k / a)` times the mean of `1 / |x|` over the unit cell, and that mean is

`wCell = 3 log (2 + √3) - π / 2 = 2.380077…`.

This file encloses `wCell` between the rationals `119/50` and `29751/12500` (`wCell_bounds`),
proves that the limit of the ground energies of the boxes is non-increasing in `w`
(`limitE_anti_w`) and Lipschitz in `w` (`limitE_w_le`), and transfers the certified bounds to
`w = wCell` (`limitE_wCell_a5`, `limitE_ge_compton_wCell`).

The closed form is the value of the mean over the cell, checked numerically (quadrature
`2.3800773639795…`); the identity of the mean with this closed form is not proved here.
-/

namespace NRS3Hidrogeno

noncomputable section

/-- The mean of `1 / |x|` over the unit cell: `3 log (2 + √3) - π / 2`. -/
def wCell : ℝ := 3 * Real.log (2 + √3) - Real.pi / 2

/-- `exp x` is enclosed by the Taylor polynomial of degree `11` and the remainder of
`Real.exp_bound`, for `0 ≤ x ≤ 1`. -/
lemma exp_taylor12 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ) -
        x ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) ≤
        Real.exp x ∧
      Real.exp x ≤ ∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ) +
        x ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) := by
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h := Real.exp_bound hx (n := 12) (by norm_num)
  rw [abs_of_nonneg hx0] at h
  have hh : ((Nat.succ 12 : ℕ) : ℝ) = 13 := by norm_num
  rw [hh] at h
  have h' : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [h'] at h
  have hf : (((12 : ℕ).factorial : ℕ) : ℝ) = (12).factorial := rfl
  exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

lemma sqrt3_bounds : (17320508 / 10000000 : ℝ) < √3 ∧ √3 < 17320509 / 10000000 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- `exp (1.316958) > 2 + √3`. -/
lemma two_add_sqrt3_lt_exp : 2 + √3 < Real.exp (1316958 / 1000000) := by
  have hy : Real.exp (1316958 / 1000000) = Real.exp (1316958 / 4000000) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h := (exp_taylor12 (1316958 / 4000000) (by norm_num) (by norm_num)).1
  have hlow : (3732051 / 1000000 : ℝ) < Real.exp (1316958 / 4000000) ^ 4 := by
    have hp : (0 : ℝ) ≤ ∑ m ∈ Finset.range 12, (1316958 / 4000000 : ℝ) ^ m / (m.factorial : ℝ) -
        (1316958 / 4000000 : ℝ) ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq : (1 : ℝ) < ∑ m ∈ Finset.range 12, (1316958 / 4000000 : ℝ) ^ m / (m.factorial : ℝ) -
        (1316958 / 4000000 : ℝ) ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h4 : (3732051 / 1000000 : ℝ) <
        (∑ m ∈ Finset.range 12, (1316958 / 4000000 : ℝ) ^ m / (m.factorial : ℝ) -
        (1316958 / 4000000 : ℝ) ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12))) ^ 4 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le h4 (pow_le_pow_left₀ hp h 4)
  rw [hy]
  have := sqrt3_bounds.2
  linarith

/-- `exp (1.316933) < 2 + √3`. -/
lemma exp_lt_two_add_sqrt3 : Real.exp (1316933 / 1000000) < 2 + √3 := by
  have hy : Real.exp (1316933 / 1000000) = Real.exp (1316933 / 4000000) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h := (exp_taylor12 (1316933 / 4000000) (by norm_num) (by norm_num)).2
  have hpos : (0 : ℝ) ≤ Real.exp (1316933 / 4000000) := (Real.exp_pos _).le
  have h4 : (∑ m ∈ Finset.range 12, (1316933 / 4000000 : ℝ) ^ m / (m.factorial : ℝ) +
        (1316933 / 4000000 : ℝ) ^ 12 * ((13 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12))) ^ 4 <
        3732050 / 1000000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hy]
  have := sqrt3_bounds.1
  have hle := pow_le_pow_left₀ hpos h 4
  linarith

lemma wCell_bounds : (119 / 50 : ℝ) ≤ wCell ∧ wCell ≤ 29751 / 12500 := by
  have hL1 : (1316933 / 1000000 : ℝ) < Real.log (2 + √3) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 exp_lt_two_add_sqrt3
  have hL2 : Real.log (2 + √3) < 1316958 / 1000000 :=
    (Real.log_lt_iff_lt_exp (by positivity)).2 two_add_sqrt3_lt_exp
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < 3.141593 := Real.pi_lt_d6
  unfold wCell
  constructor <;> linarith

/-- **The limit of the boxes is non-increasing in the weight `w`**: more attraction at the nucleus
cell lowers the energy. -/
theorem limitE_anti_w {k a w w' : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hw : w ≤ w') :
    limitE k a w' ≤ limitE k a w := by
  have hk' : 0 ≤ k / a := div_nonneg hk ha.le
  have hg : ∀ M : ℕ, 1 ≤ M → groundE k a w' M ≤ groundE k a w M := by
    intro M hM
    have : Nonempty (UnitE M) := ⟨⟨trialE, trialE_unit hM⟩⟩
    refine le_ciInf fun ψ => ?_
    have h1 := groundE_le hk ha (w := w') M ψ.2
    have h0 : ψ.1 0 ^ 2 ≥ 0 := sq_nonneg _
    have h2 := energyE_w_sub (k := k) (a := a) (w := w') (w' := w) (M := M) ψ.1
    have h3 : -(k / a) * (w' - w) * ψ.1 0 ^ 2 ≤ 0 := by
      have : 0 ≤ (k / a) * (w' - w) * ψ.1 0 ^ 2 :=
        mul_nonneg (mul_nonneg hk' (by linarith)) h0
      linarith
    linarith
  refine le_ciInf fun n => ?_
  exact (limitE_le_levels ha n).trans (hg (n + 1) (by omega))

/-- **The weight is `wCell`, and `limitE` for `a = 1/5` lies in a band.** The upper bound follows
from `119/50 ≤ wCell` and the monotonicity; the lower one from the Lipschitz bound with
`wCell - 119/50 ≤ 8·10⁻⁵`. -/
theorem limitE_wCell_a5 :
    -(1 / 2 : ℝ) - 17 / 1000 ≤ limitE 1 (1 / 5) wCell ∧ limitE 1 (1 / 5) wCell ≤ -(499 / 1000) := by
  obtain ⟨hlo, hhi⟩ := wCell_bounds
  obtain ⟨hL, hU⟩ := CertUp.limitE_sandwich
  constructor
  · have h := limitE_w_le (k := 1) (a := 1 / 5) (w := 119 / 50) (w' := wCell) (by norm_num)
      (by norm_num)
    rw [abs_of_nonpos (by linarith)] at h
    norm_num at h ⊢
    linarith
  · exact (limitE_anti_w (k := 1) (a := 1 / 5) (by norm_num) (by norm_num) hlo).trans hU

/-- **The lower bound at the step `a = 1/137`, for `w = wCell`.** -/
theorem limitE_ge_compton_wCell :
    -(101 / 200 : ℝ) - 137 * (8 / 100000) ≤ limitE 1 (1 / 137) wCell := by
  obtain ⟨hlo, hhi⟩ := wCell_bounds
  have h := limitE_w_le (k := 1) (a := 1 / 137) (w := 119 / 50) (w' := wCell) (by norm_num)
    (by norm_num)
  rw [abs_of_nonpos (by linarith)] at h
  have hc := CertC.limitE_ge_compton
  norm_num at h hc ⊢
  linarith

end

end NRS3Hidrogeno
