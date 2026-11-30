import Mathlib
import NRS3Hidrogeno.CertificadoPhi
import NRS3Hidrogeno.CertificadoUpDatos

/-!
# Checker of the certificate of an upper bound (computable part)

`φ` is given by a table on the sorted triples `x ≥ y ≥ z ≥ 0` with `RN ≤ S2`, and is zero beyond.
`okSite x y z` checks, in `ℚ`, `25/2 (6 φ - Σ neighbours) - 5 c φ ≤ λ φ` with `λ = -499/1000`
(`= -0.499`), where `c` is `w = 119/50` on the nucleus cell and a rational lower bound of
`1 / √RN` elsewhere: that is `(H φ)(p) ≤ λ φ(p)` for `k = 1`, `a = 1/5`.
-/

namespace NRS3Hidrogeno

namespace CertUp

open CertPhi (sort3)

def tabVal (t : ℕ × ℕ × ℕ) : ℕ := tabTree.find (t.1 * 10000 + t.2.1 * 100 + t.2.2)

/-- The value of `φ` at the point with absolute coordinates `x, y, z`. -/
def phiN (x y z : ℕ) : ℚ :=
  let t := sort3 x y z
  let rn := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  if rn ≤ S2 then (tabVal t : ℚ) / D else 0

def phiZ (p : ℤ × ℤ × ℤ) : ℚ := phiN p.1.natAbs p.2.1.natAbs p.2.2.natAbs

/-- The Coulomb weight bound: `w` on the nucleus cell, a lower bound of `1 / √n` elsewhere. -/
def cuLoQ (n : ℕ) : ℚ := if n = 0 then 119 / 50 else (cuLoTab.getD n 0 : ℚ) / 1000000

def okSite (x y z : ℕ) : Bool :=
  let p0 := phiN x y z
  let nb := phiZ ((x : ℤ) + 1, (y : ℤ), (z : ℤ)) + phiZ ((x : ℤ) - 1, (y : ℤ), (z : ℤ)) +
    phiZ ((x : ℤ), (y : ℤ) + 1, (z : ℤ)) + phiZ ((x : ℤ), (y : ℤ) - 1, (z : ℤ)) +
    phiZ ((x : ℤ), (y : ℤ), (z : ℤ) + 1) + phiZ ((x : ℤ), (y : ℤ), (z : ℤ) - 1)
  decide (25 / 2 * (6 * p0 - nb) - 5 * cuLoQ (x * x + y * y + z * z) * p0 ≤ -(499 / 1000 : ℚ) * p0)

/-- Every sorted triple with `RN ≤ S2`. -/
def allOk : Bool :=
  (List.range 35).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ S2) || okSite x y z

def allPos : Bool :=
  (List.range 35).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ S2) || decide (0 < tabVal (x, y, z))

/-- The table `cuLoTab` bounds `1 / √n` from below: `(s / 10^6)² · n ≤ 1`. -/
def cuLoOk : Bool :=
  (List.range (S2 + 1)).all fun n => decide (n = 0) || decide ((cuLoTab.getD n 0) ^ 2 * n ≤ 10 ^ 12)

theorem allOk_true : allOk = true := by decide +kernel

theorem allPos_true : allPos = true := by decide +kernel

theorem cuLoOk_true : cuLoOk = true := by decide +kernel

end CertUp

end NRS3Hidrogeno
