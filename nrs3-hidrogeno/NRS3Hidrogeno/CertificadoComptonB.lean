import Mathlib
import NRS3Hidrogeno.CertificadoComptonA

/-!
# The certificate at the step `a = 1/137`: the tail and the final bound

For `RN ≥ 962` the site and its six neighbours have `RN > S1 = 900`,
where `φ = (cAmp / D) · exp (-a √RN)`.
The local energy of `φ` is then the one of `exp (-a √RN)` (`lapW_tail`), for which the tail estimate
`exp_tail_local_ge` gives a lower bound; together with the interior bound `loc_ge_inside`
this is the
bound at every site (`loc_ge_all_of_tail`), and `limitE_ge_of_phi` gives
`-101/200 ≤ limitE 1 (1/137) (119/50)` (`limitE_ge_compton_of_tail`).

The tail estimate is the hypothesis `htail` of the two last theorems: the exact statement of
`exp_tail_local_ge` with `a = 1/137` and `N0 = 962`.
-/

set_option maxRecDepth 20000

namespace NRS3Hidrogeno

namespace CertC

open Simetria

attribute [local irreducible] sTab tabTree cuTab

noncomputable section

lemma RN_eq_natAbs_C (u v w : ℤ) :
    RN ((u, v, w) : ℤ × ℤ × ℤ) =
      ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) :=
  CertPhi.RN_eq_natAbs u v w

/-- Beyond `S1`, `φ = (cAmp / D) · exp (-a √RN)`. -/
lemma phiCR_tail (u v w : ℤ) (h : (900 : ℝ) < RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    phiCR (u, v, w) = (cAmp : ℝ) / D *
      Real.exp (-(1 / 137 : ℝ) * √(RN ((u, v, w) : ℤ × ℤ × ℤ))) := by
  have hq := CertPhi.sort3_sq u.natAbs v.natAbs w.natAbs
  have hrn : (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).1 ^ 2 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.1 ^ 2 +
      (CertPhi.sort3 u.natAbs v.natAbs w.natAbs).2.2 ^ 2 =
      u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs := by
    rw [← hq]; ring
  have hN := RN_eq_natAbs_C u v w
  unfold phiCR phiCN
  simp only []
  split_ifs with hs
  · exfalso
    rw [hrn] at hs
    have : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) ≤ 900 := by
      have : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs : ℕ) : ℝ) ≤
          ((S1 : ℕ) : ℝ) := by exact_mod_cast hs
      simpa [S1] using this
    rw [hN] at h
    linarith
  · rw [hrn, hN]

lemma ratio_scale_C (κ g0 g1 g2 g3 g4 g5 g6 : ℝ) (hκ : κ ≠ 0) :
    (6 * (κ * g0) - (κ * g1 + κ * g2 + κ * g3 + κ * g4 + κ * g5 + κ * g6)) / (κ * g0) =
      (6 * g0 - (g1 + g2 + g3 + g4 + g5 + g6)) / g0 := by
  rw [show 6 * (κ * g0) - (κ * g1 + κ * g2 + κ * g3 + κ * g4 + κ * g5 + κ * g6) =
    κ * (6 * g0 - (g1 + g2 + g3 + g4 + g5 + g6)) by ring]
  exact mul_div_mul_left _ _ hκ

lemma nbr_gt_C (R t : ℝ) (hR : 962 ≤ R) (ht : t ^ 2 ≤ R) :
    900 < R + 2 * t + 1 ∧ 900 < R - 2 * t + 1 := by
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (R - 962)]
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (R - 962)]

/-- The exponential profile `exp (-a √RN)`. -/
def expPhiC (q : ℤ × ℤ × ℤ) : ℝ := Real.exp (-(1 / 137 : ℝ) * √(RN q))

lemma lapW_tail (u v w : ℤ) (h : (962 : ℝ) ≤ RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    lapW phiCR (u, v, w) = lapW expPhiC (u, v, w) := by
  have hR := RN_mk u v w
  have hu := nbr_gt_C (RN (u, v, w)) (u : ℝ) h
    (by rw [hR]; nlinarith [sq_nonneg (v : ℝ), sq_nonneg (w : ℝ)])
  have hv := nbr_gt_C (RN (u, v, w)) (v : ℝ) h
    (by rw [hR]; nlinarith [sq_nonneg (u : ℝ), sq_nonneg (w : ℝ)])
  have hw := nbr_gt_C (RN (u, v, w)) (w : ℝ) h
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
  rw [lapW_mk, lapW_mk, phiCR_tail u v w (by linarith),
    phiCR_tail (u + 1) v w (by rw [c1]; exact hu.1),
    phiCR_tail (u - 1) v w (by rw [c2]; exact hu.2),
    phiCR_tail u (v + 1) w (by rw [c3]; exact hv.1),
    phiCR_tail u (v - 1) w (by rw [c4]; exact hv.2),
    phiCR_tail u v (w + 1) (by rw [c5]; exact hw.1),
    phiCR_tail u v (w - 1) (by rw [c6]; exact hw.2)]
  exact ratio_scale_C _ _ _ _ _ _ _ _ hκ

/-- The tail estimate (the statement of `exp_tail_local_ge` for `a = 1/137` and `N0 = 962`). -/
def TailBound : Prop :=
  ∀ p : ℤ × ℤ × ℤ, (962 : ℝ) ≤ RN p →
    -(1 / 2) - 1 / (2 * (1 / 137) * 962 * √962) - 1 / (2 * 962) -
      2 * (1 / 137) / 9 * (1 + 1 / 962) ≤
      lapW expPhiC p / (2 * (1 / 137) ^ 2) - 1 / (1 / 137) * (1 / √(RN p))

lemma tail_ge (hT : TailBound) (u v w : ℤ) (h : (962 : ℝ) ≤ RN ((u, v, w) : ℤ × ℤ × ℤ)) :
    -(101 / 200 : ℝ) ≤ Loc phiCR (1 / 137) 1 (119 / 50) ((u, v, w) : ℤ × ℤ × ℤ) := by
  have hc := hT _ h
  have hp : ((u, v, w) : ℤ × ℤ × ℤ) ≠ 0 := by
    intro h0
    have : RN ((u, v, w) : ℤ × ℤ × ℤ) = 0 := by rw [h0]; exact RN_zero
    linarith
  unfold Loc
  rw [lapW_tail u v w h, coulW_of_ne hp]
  have hs : (31 : ℝ) ≤ √962 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : 1 / (2 * (1 / 137 : ℝ) * 962 * √962) ≤ 1 / (2 * (1 / 137 : ℝ) * 962 * 31) := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) < 2 * (1 / 137 : ℝ) * 962 := by norm_num
    nlinarith
  have h2 : 1 / (2 * (1 / 137 : ℝ) * 962 * 31) + 1 / (2 * 962) +
      2 * (1 / 137) / 9 * (1 + 1 / 962) ≤ 101 / 200 - 1 / 2 := by norm_num
  linarith

lemma RN_nat_split (u v w : ℤ) :
    u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ N1 ∨
      (962 : ℝ) ≤ RN ((u, v, w) : ℤ × ℤ × ℤ) := by
  by_cases h : u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs ≤ N1
  · exact Or.inl h
  · right
    push Not at h
    rw [RN_eq_natAbs_C]
    have : 962 ≤ u.natAbs * u.natAbs + v.natAbs * v.natAbs + w.natAbs * w.natAbs := by
      unfold N1 at h; omega
    exact_mod_cast this

/-- **The pointwise bound at every site, given the tail estimate.** -/
theorem loc_ge_all_of_tail (hT : TailBound) (p : ℤ × ℤ × ℤ) :
    -(101 / 200 : ℝ) ≤ Loc phiCR (1 / 137) 1 (119 / 50) p := by
  obtain ⟨u, v, w⟩ := p
  rcases RN_nat_split u v w with h | h
  · exact loc_ge_inside u v w h
  · exact tail_ge hT u v w h

/-- **The limit of the ground energies of the boxes at the step `a = 1/137` is at least
`-101/200`**, for `k = 1` and the weight `w = 119/50` of the nucleus cell,
given the tail estimate. -/
theorem limitE_ge_compton_of_tail (hT : TailBound) :
    -(101 / 200 : ℝ) ≤ limitE 1 (1 / 137) (119 / 50) :=
  limitE_ge_of_phi (by norm_num) phiCR_pos (loc_ge_all_of_tail hT)

end

end CertC

end NRS3Hidrogeno
