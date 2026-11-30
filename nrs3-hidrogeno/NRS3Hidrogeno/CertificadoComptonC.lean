import Mathlib
import NRS3Hidrogeno.CertificadoComptonB
import NRS3Hidrogeno.ColaExp

/-!
# The lower bound at the step `a = 1/137`

The tail estimate `exp_tail_local_ge` with `a = 1/137` and `N0 = 962` is the hypothesis `TailBound`
of `CertificadoComptonB`; with it, `limitE_ge_compton_of_tail` gives the bound.
-/

namespace NRS3Hidrogeno

namespace CertC

noncomputable section

/-- The tail estimate holds. -/
theorem tailBound : TailBound := by
  intro p hp
  have h := exp_tail_local_ge (a := 1 / 137) (N0 := 962) (p := p) (by norm_num) (by norm_num)
    (by norm_num) hp
  have e : expPhi (1 / 137) = expPhiC := by
    funext q
    unfold expPhi expPhiC
    rfl
  rw [e] at h
  exact h

/-- **The limit of the ground energies of the boxes at the step `a = 1/137` is at least
`-101/200`**, for `k = 1` and the weight `w = 119/50` of the nucleus cell. -/
theorem limitE_ge_compton : -(101 / 200 : ℝ) ≤ limitE 1 (1 / 137) (119 / 50) :=
  limitE_ge_compton_of_tail tailBound

end

end CertC

end NRS3Hidrogeno
