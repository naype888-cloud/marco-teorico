import Mathlib
import NRS3Hidrogeno.CertificadoUp
import NRS3Hidrogeno.CertificadoPhiFinal
import NRS3Hidrogeno.RayleighCota

/-!
# An upper bound for the hydrogen cube from a certified finite state

With `k = 1`, `a = 1/5` and `w = 119/50`, the limit of the ground energies of the boxes is at most
`-499/1000 = -0.499` (`limitE_le_cert`), and with the lower bound of `CertificadoPhiFinal`:

`-1253/2500 ≤ limitE 1 (1/5) (119/50) ≤ -499/1000`  (`limitE_sandwich`).

The state is the table `φ` of `CertificadoUp`, zero outside the ball `RN ≤ S2`. On every site of the
ball, `(H φ)(p) ≤ λ φ(p)` (the computed check `allOk_true`, brought to every site by the symmetry of
the cube), so `limitE_le_of_pointwise` applies.
-/

namespace NRS3Hidrogeno

namespace CertUp

open Simetria

noncomputable section

/-- The certificate state on `ℤ³`, as a real function. -/
def phiR (p : ℤ × ℤ × ℤ) : ℝ := (phiZ p : ℝ)

lemma phiN_swap01 (a b c : ℕ) : phiN b a c = phiN a b c := by
  unfold phiN
  rw [CertPhi.sort3_swap01 a b c]

lemma phiN_swap12 (a b c : ℕ) : phiN a c b = phiN a b c := by
  unfold phiN
  rw [CertPhi.sort3_swap12 a b c]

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

lemma allPos_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ S2) :
    0 < tabVal (x, y, z) := by
  have h1 := allPos_true
  simp only [allPos, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h1
  have hx : x < 35 := by
    unfold S2 at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

/-- The natural sum of squares of the sorted triple is the one of the absolute values. -/
lemma sq_sorted (u v w : ℤ) :
    (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).1 ^ 2 +
     (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.1 ^ 2 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.2 ^ 2 =
      u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs := by
  rw [← CertPhi.sort3_sq]; ring

lemma phiN_nonneg (x y z : ℕ) : 0 ≤ phiN x y z := by
  unfold phiN
  simp only []
  split_ifs
  · positivity
  · exact le_rfl

/-- Outside the ball, `φ = 0`. -/
lemma phiR_zero_of_gt (u v w : ℤ)
    (h : S2 < u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs) :
    phiR (u, v, w) = 0 := by
  unfold phiR phiZ phiN
  simp only []
  rw [sq_sorted u v w]
  simp [show ¬ (u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2) by omega]

/-- Inside the ball, `φ > 0`. -/
lemma phiR_pos_of_le (u v w : ℤ)
    (h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2) :
    0 < phiR (u, v, w) := by
  have hs := CertPhi.sort3_ord u.natAbs v.natAbs w.natAbs
  have hq := CertPhi.sort3_sq u.natAbs v.natAbs w.natAbs
  unfold phiR phiZ phiN
  simp only []
  have h' : (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).1 ^ 2 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.1 ^ 2 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.2 ^ 2 ≤ S2 := by
    rw [sq_sorted]; exact h
  simp only [h', ↓reduceIte]
  have h'' : (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).1 *
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).1 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.1 *
        (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.1 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.2 *
        (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.2 ≤ S2 := by
    rw [hq]; exact h
  have := allPos_spec _ _ _ hs.1 hs.2 h''
  have hD : (0 : ℚ) < D := by norm_num [D]
  have : (0 : ℚ) < (tabVal (CertPhi.sort3 u.natAbs v.natAbs w.natAbs) : ℚ) / D :=
    div_pos (by exact_mod_cast this) hD
  exact_mod_cast this

/-! ## The check on the sorted triples -/

lemma okSite_spec (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ S2) :
    okSite x y z = true := by
  have h1 := allOk_true
  simp only [allOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  have hx : x < 35 := by
    unfold S2 at h
    nlinarith
  rcases h1 x hx y (by omega) z (by omega) with h2 | h2
  · exact absurd h h2
  · exact h2

lemma coulW_ge_cuLoQ (x y z : ℕ) (hr : x * x + y * y + z * z ≤ S2) :
    (cuLoQ (x * x + y * y + z * z) : ℝ) ≤ coulW (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) := by
  by_cases h0 : x * x + y * y + z * z = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    have hp : ((x : ℤ), (y : ℤ), (z : ℤ)) = 0 := by simp [hx, hy, hz]
    rw [hp, coulW_zero, h0]
    simp [cuLoQ]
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
    have hcu := cuLoOk_true
    simp only [cuLoOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hcu
    have hs : (cuLoTab.getD (x * x + y * y + z * z) 0) ^ 2 * (x * x + y * y + z * z) ≤ 10 ^ 12 := by
      rcases hcu (x * x + y * y + z * z) (Nat.lt_succ_of_le hr) with h1 | h1
      · exact absurd h1 h0
      · exact h1
    have hsR : ((cuLoTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) ^ 2 *
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ≤ (10 : ℝ) ^ 12 := by
      have : (((cuLoTab.getD (x * x + y * y + z * z) 0) ^ 2 * (x * x + y * y + z * z) : ℕ) : ℝ) ≤
          ((10 ^ 12 : ℕ) : ℝ) := by exact_mod_cast hs
      push_cast at this
      nlinarith
    have hcuq : (cuLoQ (x * x + y * y + z * z) : ℝ) =
        ((cuLoTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) / 1000000 := by
      simp only [cuLoQ, h0, ↓reduceIte]
      push_cast
      rfl
    rw [hcuq]
    set n : ℝ := (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 with hn_def
    set s : ℝ := ((cuLoTab.getD (x * x + y * y + z * z) 0 : ℕ) : ℝ) with hs_def
    have hsq : 0 < √n := Real.sqrt_pos.2 hn
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    refine (div_le_div_iff₀ (by norm_num) hsq).2 ?_
    nlinarith [Real.sq_sqrt hn.le, mul_nonneg hs0 hsq.le]

lemma algebra_up (P N c C : ℝ) (hP : 0 < P) (hc : C ≤ c)
    (h : 25 / 2 * (6 * P - N) - 5 * C * P ≤ -(499 / 1000) * P) :
    (6 * P - N) / P / (2 * (1 / 5) ^ 2) - 1 / (1 / 5) * c ≤ -(499 / 1000) := by
  have e : (6 * P - N) / P / (2 * (1 / 5) ^ 2) = 25 / 2 * (6 * P - N) / P := by
    field_simp
    norm_num
  have key : 25 / 2 * (6 * P - N) / P - 5 * C ≤ -(499 / 1000) := by
    have : 25 / 2 * (6 * P - N) / P - 5 * C = (25 / 2 * (6 * P - N) - 5 * C * P) / P := by
      field_simp
    rw [this, div_le_iff₀ hP]
    linarith
  rw [e]
  have h5 : 1 / (1 / 5 : ℝ) = 5 := by norm_num
  rw [h5]
  linarith

lemma loc_le_sorted (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (h : x * x + y * y + z * z ≤ S2) :
    Loc phiR (1 / 5) 1 (119 / 50) ((x : ℤ), (y : ℤ), (z : ℤ)) ≤ -(499 / 1000 : ℝ) := by
  have hok := okSite_spec x y z hy hz h
  unfold okSite at hok
  simp only [decide_eq_true_eq] at hok
  have hR := (Rat.cast_le (K := ℝ)).2 hok
  push_cast at hR
  have e0 : phiZ ((x : ℤ), (y : ℤ), (z : ℤ)) = phiN x y z := by simp [phiZ]
  have hP : 0 < phiR ((x : ℤ), (y : ℤ), (z : ℤ)) := by
    refine phiR_pos_of_le _ _ _ ?_
    simpa using h
  unfold Loc
  rw [lapW_mk]
  refine algebra_up _ _ _ (cuLoQ (x * x + y * y + z * z) : ℝ) hP (coulW_ge_cuLoQ x y z h) ?_
  simp only [phiR, e0] at hP ⊢
  linarith [hR]

/-- **At every site of the ball, `Loc φ ≤ -499/1000`.** -/
lemma loc_le_inside (u v w : ℤ)
    (h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2) :
    Loc phiR (1 / 5) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) ≤ -(499 / 1000 : ℝ) := by
  have e1 : Loc phiR (1 / 5) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) =
      Loc phiR (1 / 5) 1 (119 / 50) ((u.natAbs : ℤ), (v.natAbs : ℤ), (w.natAbs : ℤ)) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
    exact (loc_abs symm_phiR u v w).symm
  obtain ⟨x, y, z, hxy, hyz, hsum, hloc⟩ := loc_sorted (a := 1 / 5) (k := 1) (w := 119 / 50)
    symm_phiR u.natAbs v.natAbs w.natAbs
  rw [e1, hloc]
  exact loc_le_sorted x y z hxy hyz (by rw [hsum]; exact h)

/-- `nbrSum` at an explicit site. -/
lemma nbrSum_mk (ψ : ℤ × ℤ × ℤ → ℝ) (x y z : ℤ) :
    nbrSum ψ (x, y, z) = ψ (x + 1, y, z) + ψ (x - 1, y, z) + ψ (x, y + 1, z) +
      ψ (x, y - 1, z) + ψ (x, y, z + 1) + ψ (x, y, z - 1) := by
  unfold nbrSum
  simp only [Fin.sum_univ_three, axis, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  ring

/-- **The pointwise inequality `ψ (H ψ) ≤ λ ψ²` at every site of the box of half-side `35`.** -/
lemma pointwise_all (p : ℤ × ℤ × ℤ) :
    phiR p * ((6 * phiR p - nbrSum phiR p) / (2 * (1 / 5 : ℝ) ^ 2) -
      1 / (1 / 5 : ℝ) * coulW (119 / 50) p * phiR p) ≤ -(499 / 1000 : ℝ) * phiR p ^ 2 := by
  obtain ⟨u, v, w⟩ := p
  by_cases h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2
  · have hP := phiR_pos_of_le u v w h
    have hL := loc_le_inside u v w h
    unfold Loc at hL
    rw [lapW_mk] at hL
    rw [nbrSum_mk]
    have e : (6 * phiR (u, v, w) - (phiR (u + 1, v, w) + phiR (u - 1, v, w) + phiR (u, v + 1, w) +
        phiR (u, v - 1, w) + phiR (u, v, w + 1) + phiR (u, v, w - 1))) / (2 * (1 / 5 : ℝ) ^ 2) -
        1 / (1 / 5 : ℝ) * coulW (119 / 50) (u, v, w) * phiR (u, v, w) =
        phiR (u, v, w) * ((6 * phiR (u, v, w) - (phiR (u + 1, v, w) + phiR (u - 1, v, w) +
        phiR (u, v + 1, w) + phiR (u, v - 1, w) + phiR (u, v, w + 1) + phiR (u, v, w - 1))) /
        phiR (u, v, w) / (2 * (1 / 5 : ℝ) ^ 2) - 1 / (1 / 5 : ℝ) * coulW (119 / 50) (u, v, w)) := by
      field_simp
    rw [e]
    have : phiR (u, v, w) * (phiR (u, v, w) * ((6 * phiR (u, v, w) - (phiR (u + 1, v, w) +
        phiR (u - 1, v, w) + phiR (u, v + 1, w) + phiR (u, v - 1, w) + phiR (u, v, w + 1) +
        phiR (u, v, w - 1))) / phiR (u, v, w) / (2 * (1 / 5 : ℝ) ^ 2) -
        1 / (1 / 5 : ℝ) * coulW (119 / 50) (u, v, w))) =
        phiR (u, v, w) ^ 2 * ((6 * phiR (u, v, w) - (phiR (u + 1, v, w) + phiR (u - 1, v, w) +
        phiR (u, v + 1, w) + phiR (u, v - 1, w) + phiR (u, v, w + 1) + phiR (u, v, w - 1))) /
        phiR (u, v, w) / (2 * (1 / 5 : ℝ) ^ 2) - 1 / (1 / 5 : ℝ) * coulW (119 / 50) (u, v, w)) := by
      ring
    rw [this]
    nlinarith [sq_nonneg (phiR (u, v, w)),
      mul_le_mul_of_nonneg_left hL (sq_nonneg (phiR (u, v, w)))]
  · push Not at h
    have h0 := phiR_zero_of_gt u v w h
    rw [h0]
    simp

/-- A site of the ball is in the box of half-side `35`. -/
lemma mem_of_le (u v w : ℤ)
    (h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2) :
    ((u, v, w) : ℤ × ℤ × ℤ) ∈ cuboE 35 := by
  unfold S2 at h
  have hu : u.natAbs ≤ 34 := by
    by_contra hc
    push Not at hc
    nlinarith [Nat.zero_le (v.natAbs * v.natAbs), Nat.zero_le (w.natAbs * w.natAbs)]
  have hv : v.natAbs ≤ 34 := by
    by_contra hc
    push Not at hc
    nlinarith [Nat.zero_le (u.natAbs * u.natAbs), Nat.zero_le (w.natAbs * w.natAbs)]
  have hw : w.natAbs ≤ 34 := by
    by_contra hc
    push Not at hc
    nlinarith [Nat.zero_le (u.natAbs * u.natAbs), Nat.zero_le (v.natAbs * v.natAbs)]
  simp only [cuboE, Finset.mem_product, Finset.mem_Icc]
  omega

set_option maxRecDepth 20000 in
/-- The state vanishes outside the box of half-side `35`. -/
lemma phiR_zero_outside (p : ℤ × ℤ × ℤ) (hp : p ∉ cuboE 35) : phiR p = 0 := by
  obtain ⟨u, v, w⟩ := p
  by_cases h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ S2
  · exact absurd (mem_of_le u v w h) hp
  · push Not at h
    exact phiR_zero_of_gt u v w h

set_option maxRecDepth 20000 in
/-- **The limit of the ground energies of the boxes is at most `-499/1000 = -0.499`**, for `k = 1`,
`a = 1/5` and the weight `w = 119/50` of the nucleus cell. -/
theorem limitE_le_cert : limitE 1 (1 / 5) (119 / 50) ≤ -(499 / 1000 : ℝ) := by
  have h0 : 0 < phiR (0 : ℤ × ℤ × ℤ) := phiR_pos_of_le 0 0 0 (by simp [S2])
  have hN : 0 < ∑ p ∈ cuboE 35, phiR p ^ 2 :=
    lt_of_lt_of_le (pow_pos h0 2)
      (Finset.single_le_sum (f := fun p => phiR p ^ 2) (fun p _ => sq_nonneg _)
        (zero_mem_cuboE 35))
  exact limitE_le_of_pointwise (k := 1) (a := 1 / 5) (w := 119 / 50) (l := -(499 / 1000))
    (by norm_num) (by norm_num) (M := 35) (by norm_num) (Finset.Subset.refl _)
    phiR_zero_outside hN (fun p _ => pointwise_all p)

/-- **The sandwich**: `-1253/2500 ≤ limitE ≤ -499/1000` for `k = 1`, `a = 1/5`, `w = 119/50`. -/
theorem limitE_sandwich :
    -(1253 / 2500 : ℝ) ≤ limitE 1 (1 / 5) (119 / 50) ∧
      limitE 1 (1 / 5) (119 / 50) ≤ -(499 / 1000 : ℝ) :=
  ⟨CertPhi.limitE_ge_cert, limitE_le_cert⟩

end

end CertUp

end NRS3Hidrogeno
