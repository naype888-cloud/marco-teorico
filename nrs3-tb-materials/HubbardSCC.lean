import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# HubbardSCC — Término de Hubbard U y transferencia de carga (SCC-TB, segundo orden)

Funcional de energía de segundo orden para un enlace polar (ej. Si–O, C–O) con
transferencia de carga `q = Δq₁ = -Δq₂`:
`E_SCC(q) = Δε * q + (1 / 2) * U_eff * q^2`
donde `U_eff > 0` es el parámetro de Hubbard efectivo (dureza química) y `Δε` la
diferencia de niveles atómicos.

Teoremas verificados:
1. `scc_charge_conservation`: el par `(q, -q)` tiene carga neta cero (identidad contable).
2. `sccEnergy_complete_square`:
   `E_SCC(q) = (1/2) U_eff (q + Δε/U_eff)^2 - Δε^2 / (2 U_eff)`.
3. `sccEnergy_hasDerivAt` y `scc_stationary_iff`: `dE/dq = Δε + U_eff q`, que se anula
   exactamente en `q* = -Δε / U_eff`.
4. `sccEnergy_min_le` y `sccEnergy_min_lt`: `q*` es el **mínimo global estricto y único**
   (para `U_eff > 0`).
5. `sccEnergy_at_min` y `sccEnergy_min_neg`: `E_SCC(q*) = -Δε^2 / (2 U_eff)`, negativo si
   `Δε ≠ 0`.

**Alcance (declarado):** se demuestra el mínimo del funcional cuadrático. No se formaliza
la iteración autoconsistente (convergencia del ciclo SCC) de un código DFTB.
-/

namespace NRS3.Materials

/-- Funcional de energía SCC-TB de segundo orden para transferencia de carga `q`. -/
noncomputable def sccEnergy (Δε Ueff q : ℝ) : ℝ :=
  Δε * q + (1 / 2) * Ueff * q ^ 2

/-- Identidad contable: el par `(q, -q)` tiene carga neta cero. -/
theorem scc_charge_conservation (q : ℝ) : q + (-q) = 0 := by ring

/-- Completación exacta del cuadrado en `q`. -/
theorem sccEnergy_complete_square {Δε Ueff q : ℝ} (hU : Ueff ≠ 0) :
    sccEnergy Δε Ueff q =
      (1 / 2) * Ueff * (q + Δε / Ueff) ^ 2 - Δε ^ 2 / (2 * Ueff) := by
  unfold sccEnergy
  field_simp [hU]
  ring

/-- Derivada del funcional: `dE_SCC/dq = Δε + U_eff * q`. -/
theorem sccEnergy_hasDerivAt (Δε Ueff q : ℝ) :
    HasDerivAt (sccEnergy Δε Ueff) (Δε + Ueff * q) q := by
  have h1 : HasDerivAt (fun x : ℝ => Δε * x) Δε q := by
    simpa using (hasDerivAt_id q).const_mul Δε
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * Ueff * x ^ 2) (Ueff * q) q := by
    have := (hasDerivAt_pow 2 q).const_mul ((1 / 2) * Ueff)
    convert this using 1
    ring
  have hfun : sccEnergy Δε Ueff = fun x : ℝ => Δε * x + (1 / 2) * Ueff * x ^ 2 := by
    funext x
    rfl
  rw [hfun]
  exact HasDerivAt.add h1 h2

/-- El único punto estacionario es `q* = -Δε / U_eff`. -/
theorem scc_stationary_iff {Δε Ueff q : ℝ} (hU : Ueff ≠ 0) :
    Δε + Ueff * q = 0 ↔ q = -(Δε / Ueff) := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Mínimo global:** para `Ueff > 0`, `E_SCC(q*) ≤ E_SCC(q)` para todo `q`. -/
theorem sccEnergy_min_le {Δε Ueff q : ℝ} (hU : 0 < Ueff) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) ≤ sccEnergy Δε Ueff q := by
  rw [sccEnergy_complete_square (ne_of_gt hU), sccEnergy_complete_square (ne_of_gt hU)]
  have hzero : -(Δε / Ueff) + Δε / Ueff = 0 := by ring
  rw [hzero]
  have hsq : 0 ≤ (1 / 2) * Ueff * (q + Δε / Ueff) ^ 2 := by positivity
  linarith

/-- **Mínimo estricto y único:** para `Ueff > 0` y `q ≠ q*`, `E_SCC(q*) < E_SCC(q)`. -/
theorem sccEnergy_min_lt {Δε Ueff q : ℝ} (hU : 0 < Ueff) (hq : q ≠ -(Δε / Ueff)) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) < sccEnergy Δε Ueff q := by
  rw [sccEnergy_complete_square (ne_of_gt hU), sccEnergy_complete_square (ne_of_gt hU)]
  have hzero : -(Δε / Ueff) + Δε / Ueff = 0 := by ring
  rw [hzero]
  have hne : q + Δε / Ueff ≠ 0 := by
    intro h
    apply hq
    linarith
  have hsq : 0 < (q + Δε / Ueff) ^ 2 := by positivity
  have hpos : 0 < (1 / 2) * Ueff * (q + Δε / Ueff) ^ 2 := by positivity
  linarith

/-- Valor exacto del mínimo: `E_SCC(q*) = -Δε^2 / (2 * Ueff)`. -/
theorem sccEnergy_at_min {Δε Ueff : ℝ} (hU : Ueff ≠ 0) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) = -(Δε ^ 2 / (2 * Ueff)) := by
  rw [sccEnergy_complete_square hU]
  have hzero : -(Δε / Ueff) + Δε / Ueff = 0 := by ring
  rw [hzero]
  ring

/-- La transferencia de carga estabiliza estrictamente el enlace cuando `Δε ≠ 0`. -/
theorem sccEnergy_min_neg {Δε Ueff : ℝ} (hU : 0 < Ueff) (hΔ : Δε ≠ 0) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) < 0 := by
  rw [sccEnergy_at_min (ne_of_gt hU)]
  have hnum : 0 < Δε ^ 2 := by positivity
  have hden : 0 < 2 * Ueff := by linarith
  exact neg_lt_zero.mpr (div_pos hnum hden)

end NRS3.Materials
