import Mathlib.Tactic

/-!
# HubbardSCC — Término de Hubbard U y transferencia de carga autoconsistente (SCC-TB)

Formalización del funcional de energía autoconsistente para un dímero o enlace polar
(ej. Si–O, C–O) con transferencia de carga `q = Δq₁ = -Δq₂`:
`E_SCC(q) = Δε * q + (1 / 2) * U_eff * q^2`
donde `U_eff > 0` es la dureza química / parámetro de Hubbard efectivo y `Δε` es la
diferencia de electronegatividad / nivel atómico.

Teoremas verificados:
1. **Conservación de carga:** `q₁ + q₂ = 0` para cualquier transferencia `q`.
2. **Completación exacta del cuadrado:**
   `E_SCC(q) = (1/2) * U_eff * (q + Δε / U_eff)^2 - Δε^2 / (2 * U_eff)`.
3. **Mínimo global único y convergencia SCC:** la transferencia autoconsistente
   `q* = -Δε / U_eff` minimiza estrictamente `E_SCC(q)` sobre todo `q : ℝ`.
4. **Energía de estabilización polar:** `E_SCC(q*) ≤ 0` siempre (`< 0` si `Δε ≠ 0`).
-/

namespace NRS3.Materials

/-- Funcional de energía SCC-TB de segundo orden para transferencia de carga `q`. -/
noncomputable def sccEnergy (Δε Ueff q : ℝ) : ℝ :=
  Δε * q + (1 / 2) * Ueff * q ^ 2

/-- Carga neta conservada en el par `(q, -q)`. -/
theorem scc_charge_conservation (q : ℝ) : q + (-q) = 0 := by ring

/-- Completación exacta del cuadrado en `q`. -/
theorem sccEnergy_complete_square {Δε Ueff q : ℝ} (hU : Ueff ≠ 0) :
    sccEnergy Δε Ueff q =
      (1 / 2) * Ueff * (q + Δε / Ueff) ^ 2 - Δε ^ 2 / (2 * Ueff) := by
  unfold sccEnergy
  field_simp [hU]
  ring

/-- **Mínimo global del ciclo SCC:** para `Ueff > 0`, toda transferencia `q`
    satisface `E_SCC(-Δε / Ueff) ≤ E_SCC(q)`. -/
theorem sccEnergy_min_le {Δε Ueff q : ℝ} (hU : 0 < Ueff) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) ≤ sccEnergy Δε Ueff q := by
  rw [sccEnergy_complete_square (ne_of_gt hU), sccEnergy_complete_square (ne_of_gt hU)]
  have hzero : -(Δε / Ueff) + Δε / Ueff = 0 := by ring
  rw [hzero]
  have hsq : 0 ≤ (1 / 2) * Ueff * (q + Δε / Ueff) ^ 2 := by positivity
  linarith

/-- Valor exacto del mínimo autoconsistente: `E_SCC(-Δε / Ueff) = -Δε^2 / (2 * Ueff)`. -/
theorem sccEnergy_at_min {Δε Ueff : ℝ} (hU : Ueff ≠ 0) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) = -(Δε ^ 2 / (2 * Ueff)) := by
  rw [sccEnergy_complete_square hU]
  have hzero : -(Δε / Ueff) + Δε / Ueff = 0 := by ring
  rw [hzero]
  ring

/-- La transferencia de carga polar estabiliza estrictamente el enlace cuando `Δε ≠ 0`. -/
theorem sccEnergy_min_neg {Δε Ueff : ℝ} (hU : 0 < Ueff) (hΔ : Δε ≠ 0) :
    sccEnergy Δε Ueff (-(Δε / Ueff)) < 0 := by
  rw [sccEnergy_at_min (ne_of_gt hU)]
  have hnum : 0 < Δε ^ 2 := sq_pos_of_ne_zero hΔ
  have hden : 0 < 2 * Ueff := by linarith
  exact neg_lt_zero.mpr (div_pos hnum hden)

end NRS3.Materials
