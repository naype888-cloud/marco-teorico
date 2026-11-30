import FibreSurgery
import NRS3Hidrogeno.InvarianciaMasa

/-!
# Bridge: the boost invariance of the defect, instantiated with `C_M(d)`

Not a library of `nrs3-hidrogeno`: it imports `FibreSurgery` (the defect `massSq d = C_N(d)² - 1
= C_M(d)`) from a compiled clone of `lattice-gauge-gap` with the same Mathlib (`56a0058`), and
`NRS3Hidrogeno.InvarianciaMasa` (Mathlib alone).

Units are those of the Robertson–Schrödinger bound, `c = 1`. The modelling hypothesis is
`masaSq k = massSq d`: the squared mass of the two-momentum is the defect of `d` positions. Under it:

* `defecto_invariante`: no boost changes the defect;
* `masivo_nunca_luminal`: for `d ≥ 4`, `|v| < 1` after every boost;
* `saturado_luminal`: for `d = 2, 3`, `|v| = 1` after every boost.

So reaching `c` cannot take a state from `d ≥ 4` back to the saturated sector: the defect is fixed
by `d`, not by the velocity.
-/

namespace NRS3Hidrogeno.InvarianciaMasa

open FibreSurgery

/-- **The defect `C_M(d)` carried by a two-momentum is invariant under every boost.** -/
theorem defecto_invariante {d : ℕ} {k : ℝ × ℝ} (hk : masaSq k = massSq d) (φ : ℝ) :
    masaSq (boost φ k) = massSq d := by
  rw [masaSq_boost, hk]

/-- **For `d ≥ 4` the state never reaches `c`, whatever the boost.** -/
theorem masivo_nunca_luminal {d : ℕ} (hd : 4 ≤ d) {k : ℝ × ℝ} (hk : masaSq k = massSq d)
    (φ : ℝ) : |vel (boost φ k)| < 1 :=
  nunca_llega_a_c (hk ▸ massSq_pos hd) φ

/-- **For `d = 2, 3` the state is at `c` after every boost.** -/
theorem saturado_luminal {d : ℕ} (hd : d = 2 ∨ d = 3) {k : ℝ × ℝ} (hE : k.1 ≠ 0)
    (hk : masaSq k = massSq d) (φ : ℝ) : |vel (boost φ k)| = 1 :=
  luminal_siempre hE (hk.trans (caseI_massSq hd)) φ

end NRS3Hidrogeno.InvarianciaMasa

#print axioms NRS3Hidrogeno.InvarianciaMasa.masaSq_boost
#print axioms NRS3Hidrogeno.InvarianciaMasa.nunca_llega_a_c
#print axioms NRS3Hidrogeno.InvarianciaMasa.luminal_siempre
#print axioms NRS3Hidrogeno.InvarianciaMasa.abs_vel_eq_one_iff
#print axioms NRS3Hidrogeno.InvarianciaMasa.defecto_invariante
#print axioms NRS3Hidrogeno.InvarianciaMasa.masivo_nunca_luminal
#print axioms NRS3Hidrogeno.InvarianciaMasa.saturado_luminal
