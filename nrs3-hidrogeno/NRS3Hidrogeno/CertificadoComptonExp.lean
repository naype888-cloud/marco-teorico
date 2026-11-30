import Mathlib
import NRS3Hidrogeno.CertificadoCompton

/-!
# The rational enclosure of `exp (-a √n)` used by the checker

For `n = S1 + 1, …, Wmax` and `a = 1/137`, `expLo n ≤ exp (-a √n) ≤ expHi n` (`exp_encl`).
With `s = ⌊10^12 · a √n⌋` (checked by `sOk_true`),
`y = a √n` lies in `[s / 10^12, (s + 1) / 10^12]`;
`exp (-y)` is decreasing in `y`, and the Taylor polynomial of degree `13` with the remainder of
`Real.exp_bound` encloses `exp (-y)` at the two endpoints.
-/

set_option maxRecDepth 20000

namespace NRS3Hidrogeno

namespace CertC

attribute [local irreducible] sTab tabTree cuTab

noncomputable section

lemma list_sum_range_map (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
    Finset.sum_range_succ]; simp

lemma taylorP_cast (y : ℚ) :
    (taylorP y : ℝ) = ∑ m ∈ Finset.range 14, (-(y : ℝ)) ^ m / (m.factorial : ℝ) := by
  unfold taylorP
  rw [list_sum_range_map]
  push_cast
  rfl

/-- `exp (-y)` is enclosed by the Taylor polynomial and the remainder, for `0 ≤ y ≤ 1`. -/
lemma exp_neg_taylor (y : ℚ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (taylorP y : ℝ) - taylorE y ≤ Real.exp (-(y : ℝ)) ∧
      Real.exp (-(y : ℝ)) ≤ (taylorP y : ℝ) + taylorE y := by
  have hy0R : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hy1R : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have habs : |(-(y : ℝ))| = y := by rw [abs_neg, abs_of_nonneg hy0R]
  have hx : |(-(y : ℝ))| ≤ 1 := by rw [habs]; exact hy1R
  have h := Real.exp_bound hx (n := 14) (by norm_num)
  rw [habs, ← taylorP_cast] at h
  have hE : ((taylorE y : ℚ) : ℝ) = (y : ℝ) ^ 14 * (((Nat.succ 14 : ℕ) : ℝ) /
      (((Nat.factorial 14 : ℕ) : ℝ) * ((14 : ℕ) : ℝ))) := by
    unfold taylorE
    push_cast
    simp only [Nat.factorial, Nat.succ_eq_add_one]
    norm_num
    ring
  rw [← hE] at h
  exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

/-- The enclosure of `exp (-a √n)` by the two rationals of the checker. -/
lemma exp_encl (n : ℕ) (h1 : S1 < n) (h2 : n ≤ Wmax) :
    (expLo n : ℝ) ≤ Real.exp (-(1 / 137 : ℝ) * √(n : ℝ)) ∧
      Real.exp (-(1 / 137 : ℝ) * √(n : ℝ)) ≤ (expHi n : ℝ) := by
  have hs := sOk_true
  simp only [sOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hj : n - S1 - 1 < Wmax - S1 := by unfold S1 Wmax at *; omega
  obtain ⟨hs1, hs2⟩ := hs (n - S1 - 1) hj
  have hn : S1 + 1 + (n - S1 - 1) = n := by omega
  rw [hn] at hs1 hs2
  set s : ℕ := sTab.getD (n - S1 - 1) 0 with hs_def
  have hsR1 : ((s : ℝ) * 137) ^ 2 ≤ 10 ^ 24 * (n : ℝ) := by
    have : ((s ^ 2 * 137 ^ 2 : ℕ) : ℝ) ≤ ((10 ^ 24 * n : ℕ) : ℝ) := by exact_mod_cast hs1
    push_cast at this
    nlinarith
  have hsR2 : 10 ^ 24 * (n : ℝ) < (((s : ℝ) + 1) * 137) ^ 2 := by
    have : ((10 ^ 24 * n : ℕ) : ℝ) < (((s + 1) ^ 2 * 137 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hs2
    push_cast at this
    nlinarith
  have hnle : (n : ℝ) ≤ 1089 := by
    have : n ≤ 1089 := by unfold Wmax at h2; exact h2
    exact_mod_cast this
  have hsqrt : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  -- y = √n / 137 lies between s/10^12 and (s+1)/10^12
  set y : ℝ := (1 / 137 : ℝ) * √(n : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyLo : (yLo n : ℝ) ≤ y := by
    unfold yLo
    push_cast
    rw [← hs_def]
    have : (s : ℝ) * 137 ≤ 10 ^ 12 * √(n : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith
    rw [hy]
    have h12 : (0 : ℝ) < 10 ^ 12 := by norm_num
    rw [div_le_iff₀ h12]
    nlinarith
  have hyHi : y ≤ (yHi n : ℝ) := by
    unfold yHi
    push_cast
    rw [← hs_def]
    have : 10 ^ 12 * √(n : ℝ) ≤ ((s : ℝ) + 1) * 137 := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith
    rw [hy]
    have h12 : (0 : ℝ) < 10 ^ 12 := by norm_num
    rw [le_div_iff₀ h12]
    nlinarith
  have hsle : (s : ℝ) + 1 ≤ 10 ^ 12 := by
    nlinarith
  have hyHi1 : yHi n ≤ 1 := by
    have : (yHi n : ℝ) ≤ 1 := by
      unfold yHi
      push_cast
      rw [← hs_def, div_le_one (by norm_num)]
      exact hsle
    exact_mod_cast this
  have hyLo1 : yLo n ≤ 1 := by
    have : (yLo n : ℝ) ≤ 1 := by
      have : (yLo n : ℝ) ≤ (yHi n : ℝ) := by
        unfold yLo yHi; push_cast; rw [← hs_def]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      have h1' : (yHi n : ℝ) ≤ 1 := by exact_mod_cast hyHi1
      linarith
    exact_mod_cast this
  have hyLo0 : 0 ≤ yLo n := by unfold yLo; positivity
  have hyHi0 : 0 ≤ yHi n := by unfold yHi; positivity
  have e : -(1 / 137 : ℝ) * √(n : ℝ) = -y := by rw [hy]; ring
  have eLo : (expLo n : ℝ) = (taylorP (yHi n) : ℝ) - (taylorE (yHi n) : ℝ) := by
    unfold expLo
    exact Rat.cast_sub _ _
  have eHi : (expHi n : ℝ) = (taylorP (yLo n) : ℝ) + (taylorE (yLo n) : ℝ) := by
    unfold expHi
    exact Rat.cast_add _ _
  have a1 := (exp_neg_taylor (yHi n) hyHi0 hyHi1).1
  have a2 := (exp_neg_taylor (yLo n) hyLo0 hyLo1).2
  have b1 : Real.exp (-(yHi n : ℝ)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have b2 : Real.exp (-y) ≤ Real.exp (-(yLo n : ℝ)) := Real.exp_le_exp.2 (by linarith)
  rw [e, eLo, eHi]
  exact ⟨le_trans a1 b1, le_trans b2 a2⟩

end

end CertC

end NRS3Hidrogeno
