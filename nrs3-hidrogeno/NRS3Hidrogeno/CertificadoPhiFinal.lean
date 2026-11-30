import Mathlib
import NRS3Hidrogeno.CertificadoPhi
import NRS3Hidrogeno.SimetriaCubo
import NRS3Hidrogeno.ColaPolinomial

/-!
# A lower bound for the hydrogen cube from a certified positive function

With `k = 1`, `a = 1/5` and the weight `w = 119/50` of the nucleus cell, the limit of the ground
energies of the boxes is at least `-1253/2500` (`limitE_ge_cert`).

The proof uses `limitE_ge_of_phi` with the function `φ` of `CertificadoPhi`. On the sorted triples
with `RN ≤ M1` the pointwise inequality is the computed check `allOk_true`, brought to every site
by the symmetry of the cube (`loc_sorted`). Beyond `M1`, `φ = κ / RN` on the site and its six
neighbours, and the tail estimate `cola_local_ge` applies.
-/

namespace NRS3Hidrogeno

namespace CertPhi

open Simetria

noncomputable section

/-- The certificate function on `ℤ³`, as a real function. -/
def phiR (p : ℤ × ℤ × ℤ) : ℝ := (phiZ p : ℝ)

lemma sort3_swap01 (a b c : ℕ) : sort3 b a c = sort3 a b c := by
  simp only [sort3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma sort3_swap12 (a b c : ℕ) : sort3 a c b = sort3 a b c := by
  simp only [sort3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma phiN_swap01 (a b c : ℕ) : phiN b a c = phiN a b c := by
  unfold phiN
  rw [sort3_swap01 a b c]

lemma phiN_swap12 (a b c : ℕ) : phiN a c b = phiN a b c := by
  unfold phiN
  rw [sort3_swap12 a b c]

lemma symm_phiR : Symm phiR where
  hx x y z := by
    show ((phiN (-x).natAbs y.natAbs z.natAbs : ℚ) : ℝ) =
      ((phiN x.natAbs y.natAbs z.natAbs : ℚ) : ℝ)
    rw [Int.natAbs_neg]
  hy x y z := by
    show ((phiN x.natAbs (-y).natAbs z.natAbs : ℚ) : ℝ) =
      ((phiN x.natAbs y.natAbs z.natAbs : ℚ) : ℝ)
    rw [Int.natAbs_neg]
  hz x y z := by
    show ((phiN x.natAbs y.natAbs (-z).natAbs : ℚ) : ℝ) =
      ((phiN x.natAbs y.natAbs z.natAbs : ℚ) : ℝ)
    rw [Int.natAbs_neg]
  h01 x y z := by
    show ((phiN y.natAbs x.natAbs z.natAbs : ℚ) : ℝ) = ((phiN x.natAbs y.natAbs z.natAbs : ℚ) : ℝ)
    rw [phiN_swap01]
  h12 x y z := by
    show ((phiN x.natAbs z.natAbs y.natAbs : ℚ) : ℝ) = ((phiN x.natAbs y.natAbs z.natAbs : ℚ) : ℝ)
    rw [phiN_swap12]

/-- The table is positive on every sorted triple with `RN ≤ Smax`. -/
lemma allPos_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ Smax) :
    0 < tabVal (x, y, z) := by
  have h1 := allPos_true
  simp only [allPos, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h1
  have hx : x < 31 := by
    unfold Smax at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

lemma sort3_ord (a b c : ℕ) : (sort3 a b c).2.1 ≤ (sort3 a b c).1 ∧
    (sort3 a b c).2.2 ≤ (sort3 a b c).2.1 := by
  simp only [sort3]
  constructor <;> omega

lemma sort3_sq (a b c : ℕ) : (sort3 a b c).1 * (sort3 a b c).1 +
   (sort3 a b c).2.1 * (sort3 a b c).2.1 +
    (sort3 a b c).2.2 * (sort3 a b c).2.2 = a * a + b * b + c * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · have e : sort3 a b c = (c, b, a) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (c, b, a) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (b, c, a) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (b, a, c) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (c, a, b) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (a, c, b) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (c, a, b) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]; ring
  · have e : sort3 a b c = (a, b, c) := by
      simp only [sort3, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [e]

lemma phiN_pos (x y z : ℕ) : 0 < phiN x y z := by
  have hs := sort3_ord x y z
  have hq := sort3_sq x y z
  unfold phiN
  simp only []
  split_ifs with h
  · have h' : (sort3 x y z).1 * (sort3 x y z).1 + (sort3 x y z).2.1 * (sort3 x y z).2.1 +
        (sort3 x y z).2.2 * (sort3 x y z).2.2 ≤ Smax := by
      have : (sort3 x y z).1 ^ 2 + (sort3 x y z).2.1 ^ 2 + (sort3 x y z).2.2 ^ 2 ≤ Smax := h
      nlinarith
    have := allPos_spec _ _ _ hs.1 hs.2 h'
    refine div_pos (by exact_mod_cast this) ?_
    norm_num [D]
  · push Not at h
    refine div_pos (by exact_mod_cast cAmp_pos) ?_
    have : (0 : ℚ) < ((sort3 x y z).1 ^ 2 + (sort3 x y z).2.1 ^ 2 + (sort3 x y z).2.2 ^ 2 : ℕ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h
    exact mul_pos (by norm_num [D]) this

lemma phiR_pos (p : ℤ × ℤ × ℤ) : 0 < phiR p := by
  unfold phiR phiZ
  exact_mod_cast phiN_pos _ _ _


/-! ## The sorted triples with `RN ≤ M1` -/

lemma okSite_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ M1) :
    okSite x y z = true := by
  have h1 := allOk_true
  simp only [allOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  have hx : x < 32 := by
    unfold M1 at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

lemma coulW_le_cuQ (x y z : ℕ) (hr : x * x + y * y + z * z ≤ M1) :
    coulW (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) ≤ (cuQ (x * x + y * y + z * z) : ℝ) := by
  by_cases h0 : x * x + y * y + z * z = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    have hp : ((x : ℤ), (y : ℤ), (z : ℤ)) = 0 := by simp [hx, hy, hz]
    rw [hp, coulW_zero, h0]
    simp [cuQ]
  · have hp : ((x : ℤ), (y : ℤ), (z : ℤ)) ≠ 0 := by
      intro h
      apply h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.natCast_eq_zero] at h
      obtain ⟨hx, hy, hz⟩ := h
      simp [hx, hy, hz]
    rw [coulW_of_ne hp, RN_mk]
    simp only [Int.cast_natCast]
    have hn : (0 : ℝ) < (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
      have : (0 : ℕ) < x * x + y * y + z * z := Nat.pos_of_ne_zero h0
      have h' : (0 : ℝ) < ((x * x + y * y + z * z : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      nlinarith
    have hcu := cuOk_true
    simp only [cuOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hcu
    have hs : 10 ^ 12 ≤ (cuTab.getD (x * x + y * y + z * z) 0) ^ 2 * (x * x + y * y + z * z) := by
      rcases hcu (x * x + y * y + z * z) (by omega) with h1 | h1
      · exact absurd h1 h0
      · exact h1
    have hsR : (10 : ℝ) ^ 12 ≤ ((cuTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) ^ 2 *
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) := by
      have : ((10 ^ 12 : ℕ) : ℝ) ≤ (((cuTab.getD (x * x + y * y + z * z) 0) ^ 2 *
          (x * x + y * y + z * z) : ℕ) : ℝ) := by exact_mod_cast hs
      push_cast at this
      nlinarith
    have hcuq : (cuQ (x * x + y * y + z * z) : ℝ) =
        ((cuTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) / 1000000 := by
      simp only [cuQ, h0, ↓reduceIte]
      push_cast
      rfl
    rw [hcuq]
    set n : ℝ := (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 with hn_def
    set s : ℝ := ((cuTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) with hs_def
    have hsq : 0 < √n := Real.sqrt_pos.2 hn
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    refine (div_le_div_iff₀ hsq (by norm_num)).2 ?_
    nlinarith [Real.sq_sqrt hn.le, mul_nonneg hs0 hsq.le]

/-- The algebra of the check: from the inequality multiplied by `φ(p) > 0`. -/
lemma algebra_check (P N c C : ℝ) (hP : 0 < P) (hc : c ≤ C)
    (h : -(1253 / 2500) * P ≤ 25 / 2 * (6 * P - N) - 5 * C * P) :
    -(1253 / 2500) ≤ (6 * P - N) / P / (2 * (1 / 5) ^ 2) - 1 / (1 / 5) * c := by
  have e : (6 * P - N) / P / (2 * (1 / 5) ^ 2) = 25 / 2 * (6 * P - N) / P := by
    field_simp
    norm_num
  have key : -(1253 / 2500) ≤ 25 / 2 * (6 * P - N) / P - 5 * C := by
    have : 25 / 2 * (6 * P - N) / P - 5 * C = (25 / 2 * (6 * P - N) - 5 * C * P) / P := by
      field_simp
    rw [this, le_div_iff₀ hP]
    linarith
  rw [e]
  have h5 : 1 / (1 / 5 : ℝ) = 5 := by norm_num
  rw [h5]
  linarith

lemma loc_ge_sorted (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ M1) :
    -(1253 / 2500 : ℝ) ≤ Loc phiR (1 / 5) 1 (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) := by
  have hok := okSite_spec x y z hy hz h
  unfold okSite at hok
  simp only [decide_eq_true_eq] at hok
  have hR := (Rat.cast_le (K := ℝ)).2 hok
  push_cast at hR
  have e0 : phiZ ((x : ℤ), (y : ℤ), (z : ℤ)) = phiN x y z := by simp [phiZ]
  unfold Loc
  rw [lapW_mk]
  have hP : 0 < phiR ((x : ℤ), (y : ℤ), (z : ℤ)) := phiR_pos _
  refine algebra_check _ _ _ (cuQ (x * x + y * y + z * z) : ℝ) hP (coulW_le_cuQ x y z h) ?_
  simp only [phiR, e0] at hP ⊢
  linarith [hR]


lemma M1_eq : M1 = 961 := rfl

lemma RN_eq_natAbs (u v w : ℤ) :
    RN ((u, v, w) : ℤ × ℤ × ℤ) =
      ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) := by
  have h : ∀ t : ℤ, ((t.natAbs : ℕ) : ℝ) * ((t.natAbs : ℕ) : ℝ) = (t : ℝ) ^ 2 := by
    intro t
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← sq, sq_abs]
  rw [RN_mk]
  push_cast
  rw [h u, h v, h w]

lemma loc_ge_inside (u v w : ℤ)
    (h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ M1) :
    -(1253 / 2500 : ℝ) ≤ Loc phiR (1 / 5) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) := by
  have e1 : Loc phiR (1 / 5) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) =
      Loc phiR (1 / 5) 1 (119 / 50) ((u.natAbs : ℤ), (v.natAbs : ℤ), (w.natAbs : ℤ)) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
    exact (loc_abs symm_phiR u v w).symm
  obtain ⟨x, y, z, hxy, hyz, hsum, hloc⟩ := loc_sorted (a := 1 / 5) (k := 1) (w := 119 / 50)
    symm_phiR u.natAbs v.natAbs w.natAbs
  rw [e1, hloc]
  exact loc_ge_sorted x y z hxy hyz (by rw [hsum]; exact h)

/-! ## The tail -/

lemma nbr_gt (R t : ℝ) (hR : 962 ≤ R) (ht : t ^ 2 ≤ R) :
    900 < R + 2 * t + 1 ∧ 900 < R - 2 * t + 1 := by
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (R - 962)]
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (R - 962)]

lemma phiR_tail (u v w : ℤ) (h : (900 : ℝ) < RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    phiR (u, v, w) = (cAmp : ℝ) / D * (1 / RN ((u, v, w) : ℤ × ℤ × ℤ)) := by
  have hq := sort3_sq u.natAbs v.natAbs w.natAbs
  have hrn : (sort3 u.natAbs v.natAbs w.natAbs).1 ^ 2 + (sort3 u.natAbs v.natAbs w.natAbs).2.1 ^ 2 +
      (sort3 u.natAbs v.natAbs w.natAbs).2.2 ^ 2 =
      u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs := by
    rw [← hq]; ring
  have hN := RN_eq_natAbs u v w
  unfold phiR phiZ phiN
  simp only []
  split_ifs with hs
  · exfalso
    rw [hrn] at hs
    have : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) ≤ 900 := by
      have : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) ≤
          ((Smax : ℕ) : ℝ) := by exact_mod_cast hs
      simpa [Smax] using this
    rw [hN] at h
    linarith
  · rw [hrn]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    rw [hN]
    have hD : (D : ℝ) ≠ 0 := by norm_num [D]
    have hS : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) ≠ 0 := by
      rw [← hN]; exact ne_of_gt (by linarith)
    field_simp

lemma ratio_scale (κ g0 g1 g2 g3 g4 g5 g6 : ℝ) (hκ : κ ≠ 0) :
    (6 * (κ * g0) - (κ * g1 + κ * g2 + κ * g3 + κ * g4 + κ * g5 + κ * g6)) / (κ * g0) =
      (6 * g0 - (g1 + g2 + g3 + g4 + g5 + g6)) / g0 := by
  rw [show 6 * (κ * g0) - (κ * g1 + κ * g2 + κ * g3 + κ * g4 + κ * g5 + κ * g6) =
    κ * (6 * g0 - (g1 + g2 + g3 + g4 + g5 + g6)) by ring]
  exact mul_div_mul_left _ _ hκ

lemma lapW_tail (u v w : ℤ) (h : (962 : ℝ) ≤ RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    lapW phiR (u, v, w) = lapW (fun q => 1 / RN q) (u, v, w) := by
  have hR := RN_mk u v w
  have hu := nbr_gt (RN (u, v, w)) (u : ℝ) h
    (by rw [hR]; nlinarith [sq_nonneg (v : ℝ), sq_nonneg (w : ℝ)])
  have hv := nbr_gt (RN (u, v, w)) (v : ℝ) h
    (by rw [hR]; nlinarith [sq_nonneg (u : ℝ), sq_nonneg (w : ℝ)])
  have hw := nbr_gt (RN (u, v, w)) (w : ℝ) h
    (by rw [hR]; nlinarith [sq_nonneg (u : ℝ), sq_nonneg (v : ℝ)])
  have c1 : RN ((u + 1, v, w) : ℤ × ℤ × ℤ) = RN (u, v, w) + 2 * u + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have c2 : RN ((u - 1, v, w) : ℤ × ℤ × ℤ) = RN (u, v, w) - 2 * u + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have c3 : RN ((u, v + 1, w) : ℤ × ℤ × ℤ) = RN (u, v, w) + 2 * v + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have c4 : RN ((u, v - 1, w) : ℤ × ℤ × ℤ) = RN (u, v, w) - 2 * v + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have c5 : RN ((u, v, w + 1) : ℤ × ℤ × ℤ) = RN (u, v, w) + 2 * w + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have c6 : RN ((u, v, w - 1) : ℤ × ℤ × ℤ) = RN (u, v, w) - 2 * w + 1 := by
    rw [RN_mk, RN_mk]; push_cast; ring
  have hκ : (cAmp : ℝ) / D ≠ 0 := by
    have : (0 : ℝ) < cAmp := by exact_mod_cast cAmp_pos
    have hD : (0 : ℝ) < D := by norm_num [D]
    positivity
  rw [lapW_mk, lapW_mk, phiR_tail u v w (by linarith),
    phiR_tail (u + 1) v w (by rw [c1]; exact hu.1), phiR_tail (u - 1) v w (by rw [c2]; exact hu.2),
    phiR_tail u (v + 1) w (by rw [c3]; exact hv.1), phiR_tail u (v - 1) w (by rw [c4]; exact hv.2),
    phiR_tail u v (w + 1) (by rw [c5]; exact hw.1), phiR_tail u v (w - 1) (by rw [c6]; exact hw.2)]
  exact ratio_scale _ _ _ _ _ _ _ _ hκ

lemma tail_ge (u v w : ℤ) (h : (962 : ℝ) ≤ RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    -(1253 / 2500 : ℝ) ≤ Loc phiR (1 / 5) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) := by
  have hc := cola_local_ge (k := 1) (a := 1 / 5) (w := 119 / 50) (N0 := 962) (by norm_num)
    (by norm_num) (by norm_num) (p := ((u, v, w) : ℤ × ℤ × ℤ)) h
  unfold Loc
  rw [lapW_tail u v w h]
  have hs : (31 : ℝ) ≤ √962 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : 1 / √(962 : ℝ) ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) hs
  have h2 : -(3 / (2 * (1 / 5 : ℝ) ^ 2 * 962)) - 1 / (1 / 5 : ℝ) * (1 / √(962 : ℝ)) ≥
      -(1253 / 2500) := by
    have : 1 / (1 / 5 : ℝ) * (1 / √(962 : ℝ)) ≤ 1 / (1 / 5 : ℝ) * (1 / 31) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 3 / (2 * (1 / 5 : ℝ) ^ 2 * 962) + 1 / (1 / 5 : ℝ) * (1 / 31) ≤ 1253 / 2500 := by
      norm_num
    linarith
  linarith

/-- **The pointwise bound at every site of `ℤ³`.** -/
theorem loc_ge_all (p : ℤ × ℤ × ℤ) :
    -(1253 / 2500 : ℝ) ≤ Loc phiR (1 / 5) 1 (119 / 50) p := by
  obtain ⟨u, v, w⟩ := p
  by_cases h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ M1
  · exact loc_ge_inside u v w h
  · push Not at h
    refine tail_ge u v w ?_
    rw [RN_eq_natAbs]
    have : 962 ≤ u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs := by
      rw [M1_eq] at h; omega
    exact_mod_cast this

/-- **The limit of the ground energies of the boxes is at least `-1253/2500`**, for `k = 1`,
`a = 1/5`
and the weight `w = 119/50` of the nucleus cell. -/
theorem limitE_ge_cert : -(1253 / 2500 : ℝ) ≤ limitE 1 (1 / 5) (119 / 50) :=
  limitE_ge_of_phi (by norm_num) phiR_pos loc_ge_all

end

end CertPhi

end NRS3Hidrogeno
