import Mathlib
import NRS3Hidrogeno.CertificadoComptonExp
import NRS3Hidrogeno.CertificadoPhiFinal

/-!
# The certificate at the step `a = 1/137`: the interior

The real function `phiCR` is the table on the sorted triples with `RN ≤ S1` and
`(cAmp / D) · exp (-a √RN)` beyond. It is invariant under the sign changes and the permutations of
the coordinates (`symm_phiCR`) and positive (`phiCR_pos`). For `RN ≤ Wmax` it lies between the
rationals `phiLoZ` and `phiHiZ` of the checker (`phiCR_encl`). On every sorted triple with `RN ≤ N1`
the checked inequality gives `Loc phiCR ≥ -101/200` (`loc_ge_sorted`), and the symmetry of the cube
brings it to every site with `RN ≤ N1` (`loc_ge_inside`).
-/

set_option maxRecDepth 20000

namespace NRS3Hidrogeno

namespace CertC

open Simetria

attribute [local irreducible] sTab tabTree cuTab

noncomputable section

/-- The certificate function at the point with absolute coordinates `x, y, z`. -/
def phiCN (x y z : ℕ) : ℝ :=
  let t := CertPhi.sort3 x y z
  let rn := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  if rn ≤ S1 then (tabVal t : ℝ) / D else (cAmp : ℝ) / D * Real.exp (-(1 / 137 : ℝ) * √(rn : ℝ))

/-- The certificate function on `ℤ³`. -/
def phiCR (p : ℤ × ℤ × ℤ) : ℝ := phiCN p.1.natAbs p.2.1.natAbs p.2.2.natAbs

lemma phiCN_swap01 (a b c : ℕ) : phiCN b a c = phiCN a b c := by
  unfold phiCN
  rw [CertPhi.sort3_swap01 a b c]

lemma phiCN_swap12 (a b c : ℕ) : phiCN a c b = phiCN a b c := by
  unfold phiCN
  rw [CertPhi.sort3_swap12 a b c]

lemma symm_phiCR : Symm phiCR where
  hx x y z := by
    show phiCN (-x).natAbs y.natAbs z.natAbs = phiCN x.natAbs y.natAbs z.natAbs
    rw [Int.natAbs_neg]
  hy x y z := by
    show phiCN x.natAbs (-y).natAbs z.natAbs = phiCN x.natAbs y.natAbs z.natAbs
    rw [Int.natAbs_neg]
  hz x y z := by
    show phiCN x.natAbs y.natAbs (-z).natAbs = phiCN x.natAbs y.natAbs z.natAbs
    rw [Int.natAbs_neg]
  h01 x y z := by
    show phiCN y.natAbs x.natAbs z.natAbs = phiCN x.natAbs y.natAbs z.natAbs
    rw [phiCN_swap01]
  h12 x y z := by
    show phiCN x.natAbs z.natAbs y.natAbs = phiCN x.natAbs y.natAbs z.natAbs
    rw [phiCN_swap12]

lemma allPos_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ S1) :
    0 < tabVal (x, y, z) := by
  have h1 := allPos_true
  simp only [allPos, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h1
  have hx : x < 31 := by
    unfold S1 at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

lemma phiCN_pos (x y z : ℕ) : 0 < phiCN x y z := by
  have hs := CertPhi.sort3_ord x y z
  have hq := CertPhi.sort3_sq x y z
  unfold phiCN
  simp only []
  split_ifs with h
  · have h' : (CertPhi.sort3 x y z).1 * (CertPhi.sort3 x y z).1 +
        (CertPhi.sort3 x y z).2.1 * (CertPhi.sort3 x y z).2.1 +
        (CertPhi.sort3 x y z).2.2 * (CertPhi.sort3 x y z).2.2 ≤ S1 := by
      have : (CertPhi.sort3 x y z).1 ^ 2 + (CertPhi.sort3 x y z).2.1 ^ 2 +
          (CertPhi.sort3 x y z).2.2 ^ 2 ≤ S1 := h
      nlinarith
    have := allPos_spec _ _ _ hs.1 hs.2 h'
    refine div_pos (by exact_mod_cast this) ?_
    norm_num [D]
  · have hA : (0 : ℝ) < cAmp := by exact_mod_cast cAmp_pos
    have hD : (0 : ℝ) < D := by norm_num [D]
    positivity

lemma phiCR_pos (p : ℤ × ℤ × ℤ) : 0 < phiCR p := phiCN_pos _ _ _


/-- The sum of squares of the sorted triple is the one of the arguments. -/
lemma rn_sorted (x y z : ℕ) :
    (CertPhi.sort3 x y z).1 ^ 2 + (CertPhi.sort3 x y z).2.1 ^ 2 + (CertPhi.sort3 x y z).2.2 ^ 2 =
      x * x + y * y + z * z := by
  rw [← CertPhi.sort3_sq]; ring

/-- `φ` lies between the two rationals of the checker, for `RN ≤ Wmax`. -/
lemma phiCN_encl (x y z : ℕ) (hW : x * x + y * y + z * z ≤ Wmax) :
    (phiLo x y z : ℝ) ≤ phiCN x y z ∧ phiCN x y z ≤ (phiHi x y z : ℝ) := by
  have hr := rn_sorted x y z
  unfold phiLo phiHi phiCN
  simp only []
  split_ifs with h
  · constructor <;> simp
  · push Not at h
    have hW' : (CertPhi.sort3 x y z).1 ^ 2 + (CertPhi.sort3 x y z).2.1 ^ 2 +
        (CertPhi.sort3 x y z).2.2 ^ 2 ≤ Wmax := by rw [hr]; exact hW
    obtain ⟨e1, e2⟩ := exp_encl _ h hW'
    have hA : (0 : ℝ) ≤ (cAmp : ℝ) / D := by positivity
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
    exact ⟨mul_le_mul_of_nonneg_left e1 hA, mul_le_mul_of_nonneg_left e2 hA⟩

lemma phiCR_nat (x y z : ℕ) : phiCR ((x : ℤ), (y : ℤ), (z : ℤ)) = phiCN x y z := by
  simp [phiCR]

lemma cuTab_le : ∀ n ≤ N1, cuTab.getD n 0 ≤ 2000000 := by decide +kernel

lemma cuTab_eq : cuTab = CertPhi.cuTab := by decide +kernel

lemma cuQ_eq (n : ℕ) : cuQ n = CertPhi.cuQ n := by
  unfold cuQ CertPhi.cuQ
  rw [cuTab_eq]

lemma cuQ_le (n : ℕ) (hn : n ≤ N1) : cuQ n ≤ 2000000 / 1000000 + 119 / 50 := by
  unfold cuQ
  split_ifs with h
  · norm_num
  · have := cuTab_le n hn
    have : ((cuTab.getD n 0 : ℕ) : ℚ) ≤ 2000000 := by exact_mod_cast this
    have h0 : (0 : ℚ) ≤ 119 / 50 := by norm_num
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℚ) ≤ 1000000)]

lemma natAbs_add_one_sq (u : ℤ) (rest : ℕ) (h : u.natAbs * u.natAbs + rest ≤ N1) :
    (u + 1).natAbs * (u + 1).natAbs + rest ≤ Wmax := by
  have h1 : (u + 1).natAbs ≤ u.natAbs + 1 := by omega
  have h2 : u.natAbs ≤ 31 := by unfold N1 at h; nlinarith [Nat.zero_le rest]
  have h3 := Nat.mul_le_mul h1 h1
  unfold N1 at h
  unfold Wmax
  nlinarith [h3, h2]

lemma natAbs_sub_one_sq (u : ℤ) (rest : ℕ) (h : u.natAbs * u.natAbs + rest ≤ N1) :
    (u - 1).natAbs * (u - 1).natAbs + rest ≤ Wmax := by
  have h1 : (u - 1).natAbs ≤ u.natAbs + 1 := by omega
  have h2 : u.natAbs ≤ 31 := by unfold N1 at h; nlinarith [Nat.zero_le rest]
  have h3 := Nat.mul_le_mul h1 h1
  unfold N1 at h
  unfold Wmax
  nlinarith [h3, h2]

lemma phiCR_le_hi (p : ℤ × ℤ × ℤ)
    (hW : p.1.natAbs * p.1.natAbs + p.2.1.natAbs * p.2.1.natAbs + p.2.2.natAbs * p.2.2.natAbs ≤
      Wmax) : phiCR p ≤ (phiHiZ p : ℝ) :=
  (phiCN_encl _ _ _ hW).2

lemma algebra_C (P Plo N Nhi c C : ℝ) (hP0 : 0 < P) (hP : Plo ≤ P) (hN : N ≤ Nhi) (hc : c ≤ C)
    (hK : 0 ≤ 6 * (18769 / 2) - 137 * C + 101 / 200)
    (h : 18769 / 2 * Nhi ≤ (6 * (18769 / 2) - 137 * C + 101 / 200) * Plo) :
    -(101 / 200) ≤ (6 * P - N) / P / (2 * (1 / 137) ^ 2) - 1 / (1 / 137) * c := by
  have e : (6 * P - N) / P / (2 * (1 / 137 : ℝ) ^ 2) = 18769 / 2 * (6 * P - N) / P := by
    field_simp
    norm_num
  have h1 : 18769 / 2 * N / P ≤ 6 * (18769 / 2) - 137 * C + 101 / 200 := by
    rw [div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hK]
  have e2 : 18769 / 2 * (6 * P - N) / P = 6 * (18769 / 2) - 18769 / 2 * N / P := by
    field_simp
  have h5 : 1 / (1 / 137 : ℝ) = 137 := by norm_num
  rw [e, e2, h5]
  nlinarith [h1]


lemma okSite_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ N1) :
    okSite x y z = true := by
  have h1 := allOk_true
  simp only [allOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  have hx : x < 32 := by
    unfold N1 at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

lemma nbr_x_add (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    (x + 1).natAbs * (x + 1).natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ Wmax := by
  have := natAbs_add_one_sq x (y.natAbs * y.natAbs + z.natAbs * z.natAbs) (by linarith)
  linarith

lemma nbr_x_sub (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    (x - 1).natAbs * (x - 1).natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ Wmax := by
  have := natAbs_sub_one_sq x (y.natAbs * y.natAbs + z.natAbs * z.natAbs) (by linarith)
  linarith

lemma nbr_y_add (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    x.natAbs * x.natAbs + (y + 1).natAbs * (y + 1).natAbs + z.natAbs * z.natAbs ≤ Wmax := by
  have := natAbs_add_one_sq y (x.natAbs * x.natAbs + z.natAbs * z.natAbs) (by linarith)
  linarith

lemma nbr_y_sub (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    x.natAbs * x.natAbs + (y - 1).natAbs * (y - 1).natAbs + z.natAbs * z.natAbs ≤ Wmax := by
  have := natAbs_sub_one_sq y (x.natAbs * x.natAbs + z.natAbs * z.natAbs) (by linarith)
  linarith

lemma nbr_z_add (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    x.natAbs * x.natAbs + y.natAbs * y.natAbs + (z + 1).natAbs * (z + 1).natAbs ≤ Wmax := by
  have := natAbs_add_one_sq z (x.natAbs * x.natAbs + y.natAbs * y.natAbs) (by linarith)
  linarith

lemma nbr_z_sub (x y z : ℤ)
    (h : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs ≤ N1) :
    x.natAbs * x.natAbs + y.natAbs * y.natAbs + (z - 1).natAbs * (z - 1).natAbs ≤ Wmax := by
  have := natAbs_sub_one_sq z (x.natAbs * x.natAbs + y.natAbs * y.natAbs) (by linarith)
  linarith

lemma loc_ge_sorted (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ N1) :
    -(101 / 200 : ℝ) ≤ Loc phiCR (1 / 137) 1 (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) := by
  have hok := okSite_spec x y z hy hz h
  unfold okSite at hok
  simp only [decide_eq_true_eq] at hok
  have hR := (Rat.cast_le (K := ℝ)).2 hok
  push_cast at hR
  have hN1 : ((x : ℤ).natAbs * (x : ℤ).natAbs + (y : ℤ).natAbs * (y : ℤ).natAbs +
      (z : ℤ).natAbs * (z : ℤ).natAbs) ≤ N1 := by simpa using h
  have hWx : x * x + y * y + z * z ≤ Wmax := by unfold N1 at h; unfold Wmax; omega
  unfold Loc
  rw [lapW_mk]
  have hP0 := phiCR_pos ((x : ℤ), (y : ℤ), (z : ℤ))
  have hPlo : (phiLo x y z : ℝ) ≤ phiCR ((x : ℤ), (y : ℤ), (z : ℤ)) := by
    rw [phiCR_nat]; exact (phiCN_encl x y z hWx).1
  have hn1 := phiCR_le_hi ((x : ℤ) + 1, (y : ℤ), (z : ℤ)) (nbr_x_add _ _ _ hN1)
  have hn2 := phiCR_le_hi ((x : ℤ) - 1, (y : ℤ), (z : ℤ)) (nbr_x_sub _ _ _ hN1)
  have hn3 := phiCR_le_hi ((x : ℤ), (y : ℤ) + 1, (z : ℤ)) (nbr_y_add _ _ _ hN1)
  have hn4 := phiCR_le_hi ((x : ℤ), (y : ℤ) - 1, (z : ℤ)) (nbr_y_sub _ _ _ hN1)
  have hn5 := phiCR_le_hi ((x : ℤ), (y : ℤ), (z : ℤ) + 1) (nbr_z_add _ _ _ hN1)
  have hn6 := phiCR_le_hi ((x : ℤ), (y : ℤ), (z : ℤ) - 1) (nbr_z_sub _ _ _ hN1)
  have hc : coulW (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) ≤ (cuQ (x * x + y * y + z * z) : ℝ) := by
    rw [cuQ_eq]
    exact CertPhi.coulW_le_cuQ x y z (by rw [CertPhi.M1_eq]; unfold N1 at h; exact h)
  have hK : (0 : ℝ) ≤ 6 * (18769 / 2) - 137 * (cuQ (x * x + y * y + z * z) : ℝ) + 101 / 200 := by
    have h1 := cuQ_le (x * x + y * y + z * z) h
    have h2 := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at h2
    linarith
  exact algebra_C _ (phiLo x y z : ℝ) _ _ _ _ hP0 hPlo
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hn1 hn2) hn3) hn4) hn5) hn6) hc hK
    hR

/-- **The local energy is at least `-101/200` at every site with `RN ≤ N1`.** -/
lemma loc_ge_inside (u v w : ℤ)
    (h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ N1) :
    -(101 / 200 : ℝ) ≤ Loc phiCR (1 / 137) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) := by
  have e1 : Loc phiCR (1 / 137) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) =
      Loc phiCR (1 / 137) 1 (119 / 50) ((u.natAbs : ℤ), (v.natAbs : ℤ), (w.natAbs : ℤ)) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
    exact (loc_abs symm_phiCR u v w).symm
  obtain ⟨x, y, z, hxy, hyz, hsum, hloc⟩ := loc_sorted (a := 1 / 137) (k := 1) (w := 119 / 50)
    symm_phiCR u.natAbs v.natAbs w.natAbs
  rw [e1, hloc]
  exact loc_ge_sorted x y z hxy hyz (by rw [hsum]; exact h)

end

end CertC

end NRS3Hidrogeno
