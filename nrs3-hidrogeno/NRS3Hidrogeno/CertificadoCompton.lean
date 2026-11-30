import Mathlib
import NRS3Hidrogeno.CertificadoPhi
import NRS3Hidrogeno.CertificadoComptonDatos

/-!
# Checker of the certificate at the step `a = 1/137` (computable part)

`φ` is the table on the sorted triples with `RN ≤ S1`, and `(cAmp / D) · exp(-a √RN)` beyond, with
`a = 1/137`. The exponential is enclosed by rationals: with `s = ⌊10^12 · a √n⌋` we have
`y := a √n ∈ [s / 10^12, (s + 1) / 10^12]`, and `exp (-y)` is enclosed by the Taylor polynomial of
degree `13` with the remainder of `Real.exp_bound` (`n = 14`). The check `okSite` is the inequality
`inv (Σ φ_hi(neighbours)) ≤ (6 inv - 137 c - λ) φ_lo(p)` with `inv = 137² / 2`, `λ = -101/200`
and `c`
a rational upper bound of `1 / √RN` (`w = 119/50` on the nucleus cell): it gives
`λ ≤ lapW φ / (2 a²) - (k / a) c` at the site, because the coefficient of `φ(p)` is positive.
-/

namespace NRS3Hidrogeno

namespace CertC

open CertPhi (sort3)

def tabVal (t : ℕ × ℕ × ℕ) : ℕ := tabTree.find (t.1 * 10000 + t.2.1 * 100 + t.2.2)

/-- The Taylor polynomial of degree `13` of `exp (-y)`. -/
def taylorP (y : ℚ) : ℚ := ((List.range 14).map fun m => (-y) ^ m / ((m.factorial : ℕ) : ℚ)).sum

/-- The remainder bound of `Real.exp_bound` for `n = 14`. -/
def taylorE (y : ℚ) : ℚ := y ^ 14 * 15 / (((14).factorial : ℕ) * 14)

def yLo (n : ℕ) : ℚ := (sTab.getD (n - S1 - 1) 0 : ℚ) / 10 ^ 12

def yHi (n : ℕ) : ℚ := ((sTab.getD (n - S1 - 1) 0 : ℚ) + 1) / 10 ^ 12

/-- A rational lower bound of `exp (-a √n)`. -/
def expLo (n : ℕ) : ℚ := taylorP (yHi n) - taylorE (yHi n)

/-- A rational upper bound of `exp (-a √n)`. -/
def expHi (n : ℕ) : ℚ := taylorP (yLo n) + taylorE (yLo n)

/-- Lower and upper rational bounds of `φ` at the point with absolute coordinates `x, y, z`. -/
def phiLo (x y z : ℕ) : ℚ :=
  let t := sort3 x y z
  let rn := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  if rn ≤ S1 then (tabVal t : ℚ) / D else (cAmp : ℚ) / D * expLo rn

def phiHi (x y z : ℕ) : ℚ :=
  let t := sort3 x y z
  let rn := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  if rn ≤ S1 then (tabVal t : ℚ) / D else (cAmp : ℚ) / D * expHi rn

def phiLoZ (p : ℤ × ℤ × ℤ) : ℚ := phiLo p.1.natAbs p.2.1.natAbs p.2.2.natAbs

def phiHiZ (p : ℤ × ℤ × ℤ) : ℚ := phiHi p.1.natAbs p.2.1.natAbs p.2.2.natAbs

def cuQ (n : ℕ) : ℚ := if n = 0 then 119 / 50 else (cuTab.getD n 0 : ℚ) / 1000000

def okSite (x y z : ℕ) : Bool :=
  let nb := phiHiZ ((x : ℤ) + 1, (y : ℤ), (z : ℤ)) + phiHiZ ((x : ℤ) - 1, (y : ℤ), (z : ℤ)) +
    phiHiZ ((x : ℤ), (y : ℤ) + 1, (z : ℤ)) + phiHiZ ((x : ℤ), (y : ℤ) - 1, (z : ℤ)) +
    phiHiZ ((x : ℤ), (y : ℤ), (z : ℤ) + 1) + phiHiZ ((x : ℤ), (y : ℤ), (z : ℤ) - 1)
  decide (18769 / 2 * nb ≤
    (6 * (18769 / 2) - 137 * cuQ (x * x + y * y + z * z) + 101 / 200) * phiLo x y z)

def allOk : Bool :=
  (List.range 32).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ N1) || okSite x y z

def allPos : Bool :=
  (List.range 31).all fun x => (List.range (x + 1)).all fun y => (List.range (y + 1)).all fun z =>
    !decide (x * x + y * y + z * z ≤ S1) || decide (0 < tabVal (x, y, z))

def cuOk : Bool :=
  (List.range (N1 + 1)).all fun n => decide (n = 0) || decide (10 ^ 12 ≤ (cuTab.getD n 0) ^ 2 * n)

/-- `s = ⌊10^12 · a √n⌋`: `s² · 137² ≤ 10^24 n < (s + 1)² · 137²`, for `n = S1 + 1, …, Wmax`. -/
def sOk : Bool :=
  (List.range (Wmax - S1)).all fun j =>
    let n := S1 + 1 + j
    let s := sTab.getD j 0
    decide (s ^ 2 * 137 ^ 2 ≤ 10 ^ 24 * n) && decide (10 ^ 24 * n < (s + 1) ^ 2 * 137 ^ 2)

theorem allOk_true : allOk = true := by decide +kernel

theorem allPos_true : allPos = true := by decide +kernel

theorem cuOk_true : cuOk = true := by decide +kernel

theorem sOk_true : sOk = true := by decide +kernel

theorem cAmp_pos : 0 < cAmp := by decide +kernel

end CertC

end NRS3Hidrogeno
