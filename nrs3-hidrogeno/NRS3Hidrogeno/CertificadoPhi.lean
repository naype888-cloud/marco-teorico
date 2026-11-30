import Mathlib
import NRS3Hidrogeno.CertificadoPhiDatos

/-!
# Checker of the certificate of a positive supersolution (computable part)

`φ` is given by a table on the sorted triples `x ≥ y ≥ z ≥ 0` with `RN ≤ Smax`, and by
`cAmp / (D · RN)` beyond. `phiN x y z` sorts its arguments, so it is invariant under the
permutations and the sign changes of the coordinates (`phiZ` takes the absolute values).

`okSite x y z` checks, in `ℚ`, the inequality
`-1253/2500 · φ ≤ 25/2 · (6 φ - Σ neighbours) - 5 · c · φ`,
that is `λ ≤ lapW φ / (2 a²) - (k / a) c` with
`k = 1`, `a = 1/5`, `λ = -1253/2500`, where `c` is `w = 119/50` on the nucleus cell and a
rational upper bound of `1 / √RN` elsewhere. `allOk` runs it on every sorted triple with `RN ≤ M1`.
-/

namespace NRS3Hidrogeno

namespace CertPhi

/-- The sorted triple (decreasing) of three naturals. -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  (max a (max b c), a + b + c - max a (max b c) - min a (min b c), min a (min b c))

def tabVal (t : ℕ × ℕ × ℕ) : ℕ := tabTree.find (t.1 * 10000 + t.2.1 * 100 + t.2.2)

/-- The value of `φ` at the point with absolute coordinates `x, y, z`. -/
def phiN (x y z : ℕ) : ℚ :=
  let t := sort3 x y z
  let rn := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  if rn ≤ Smax then (tabVal t : ℚ) / D else (cAmp : ℚ) / (D * rn)

/-- The value of `φ` on `ℤ³`. -/
def phiZ (p : ℤ × ℤ × ℤ) : ℚ := phiN p.1.natAbs p.2.1.natAbs p.2.2.natAbs

/-- The Coulomb weight bound: `w` on the nucleus cell, an upper bound of `1 / √n` elsewhere. -/
def cuQ (n : ℕ) : ℚ := if n = 0 then 119 / 50 else (cuTab.getD n 0 : ℚ) / 1000000

/-- The check at the site with coordinates `x, y, z`. -/
def okSite (x y z : ℕ) : Bool :=
  let p0 := phiN x y z
  let nb := phiZ ((x : ℤ) + 1, (y : ℤ), (z : ℤ)) + phiZ ((x : ℤ) - 1, (y : ℤ), (z : ℤ)) +
    phiZ ((x : ℤ), (y : ℤ) + 1, (z : ℤ)) + phiZ ((x : ℤ), (y : ℤ) - 1, (z : ℤ)) +
    phiZ ((x : ℤ), (y : ℤ), (z : ℤ) + 1) + phiZ ((x : ℤ), (y : ℤ), (z : ℤ) - 1)
  decide (-(1253 / 2500 : ℚ) * p0 ≤ 25 / 2 * (6 * p0 - nb) - 5 * cuQ (x * x + y * y + z * z) * p0)

/-- Every sorted triple with `RN ≤ M1`. -/
def allOk : Bool :=
  (List.range 32).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ M1) || okSite x y z

/-- The table is positive on every sorted triple with `RN ≤ Smax`. -/
def allPos : Bool :=
  (List.range 31).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ Smax) || decide (0 < tabVal (x, y, z))

/-- The table `cuTab` bounds `1 / √n`: `(s / 10^6)² · n ≥ 1`. -/
def cuOk : Bool :=
  (List.range (M1 + 1)).all fun n => decide (n = 0) || decide (10 ^ 12 ≤ (cuTab.getD n 0) ^ 2 * n)

theorem allOk_true : allOk = true := by decide +kernel

theorem allPos_true : allPos = true := by decide +kernel

theorem cuOk_true : cuOk = true := by decide +kernel

theorem cAmp_pos : 0 < cAmp := by decide +kernel

end CertPhi

end NRS3Hidrogeno
