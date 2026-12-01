import Mathlib.Tactic

/-!
# LondonPauli — Potencial de dispersión de London y repulsión de Pauli

Modelo algebraico exacto sobre `ℝ` (sin parámetros ocultos):
`V(R) = A / R^12 - C6 / R^6` con `A > 0` y `C6 > 0` (datos medidos en laboratorio).
Por completación de cuadrados en `1 / R^6`, se demuestran:
1. Cota inferior global exacta `V(R) ≥ -C6^2 / (4 * A)`.
2. Alcance exacto del mínimo cuando `R^6 = 2 * A / C6`.
3. Barrera repulsiva de Pauli (`V(R) > 0` si `R^6 < A / C6`) y pozo atractivo de London
   (`V(R) < 0` si `R^6 > A / C6`).
4. Criterio de de Boer (forma semiclásica): si una energía de punto cero `E_zpe`,
   tratada como constante, supera la profundidad `C6^2 / (4 * A)`, entonces
   `E_zpe + V(R) > 0` para todo `R ≠ 0`.

**Alcance (declarado):** `V(R)` es la forma 12–6 de Lennard-Jones. El punto 4 es una
cota semiclásica: en mecánica cuántica la energía de punto cero no es una constante
aditiva, y el dímero He₂ real tiene un estado ligado muy débil. El teorema no niega eso;
dice qué ocurre si `E_zpe` supera la profundidad del pozo.
-/

namespace NRS3.Helium

/-- Potencial efectivo de London–Pauli `V(R) = A / R^12 - C6 / R^6`. -/
noncomputable def londonPauli (A C6 R : ℝ) : ℝ :=
  A / R ^ 12 - C6 / R ^ 6

/-- Identidad exacta por completación de cuadrados en `1 / R^6`. -/
theorem londonPauli_complete_square {A C6 R : ℝ} (hA : A ≠ 0) (hR : R ≠ 0) :
    londonPauli A C6 R =
      (A / R ^ 6 - C6 / 2) ^ 2 / A - C6 ^ 2 / (4 * A) := by
  unfold londonPauli
  have hR6 : R ^ 6 ≠ 0 := pow_ne_zero 6 hR
  have hR12 : R ^ 12 = (R ^ 6) ^ 2 := by ring
  rw [hR12]
  field_simp [hA, hR6]
  ring

/-- Cota inferior global exacta: `V(R) ≥ -C6^2 / (4 * A)` para todo `R ≠ 0`. -/
theorem londonPauli_ge_min {A C6 R : ℝ} (hA : 0 < A) (hR : R ≠ 0) :
    -(C6 ^ 2 / (4 * A)) ≤ londonPauli A C6 R := by
  rw [londonPauli_complete_square (ne_of_gt hA) hR]
  have hsq : 0 ≤ (A / R ^ 6 - C6 / 2) ^ 2 / A :=
    div_nonneg (sq_nonneg _) (le_of_lt hA)
  linarith

/-- El mínimo global se alcanza exactamente cuando `R^6 = 2 * A / C6`. -/
theorem londonPauli_at_min {A C6 R : ℝ}
    (hA : A ≠ 0) (hR : R ≠ 0) (hmin : R ^ 6 = 2 * A / C6) :
    londonPauli A C6 R = -(C6 ^ 2 / (4 * A)) := by
  rw [londonPauli_complete_square hA hR]
  have hzero : A / R ^ 6 - C6 / 2 = 0 := by
    rw [hmin]
    have hC6 : C6 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hmin
      exact pow_ne_zero 6 hR hmin
    field_simp [hA, hC6]
    ring
  rw [hzero]
  ring

/-- Barrera repulsiva de Pauli a corta distancia (`0 < R` y `R^6 < A / C6`). -/
theorem londonPauli_pos_small_R {A C6 R : ℝ}
    (hC6 : 0 < C6) (hR : 0 < R) (hlt : R ^ 6 < A / C6) :
    0 < londonPauli A C6 R := by
  unfold londonPauli
  have hR6 : 0 < R ^ 6 := pow_pos hR 6
  have hR12 : R ^ 12 = (R ^ 6) ^ 2 := by ring
  rw [hR12]
  have hAC : C6 * R ^ 6 < A := by
    have h1 := (lt_div_iff₀ hC6).mp hlt
    linarith
  have hdiff : 0 < (A - C6 * R ^ 6) / (R ^ 6) ^ 2 :=
    div_pos (sub_pos.mpr hAC) (sq_pos_of_pos hR6)
  have heq : A / (R ^ 6) ^ 2 - C6 / R ^ 6 = (A - C6 * R ^ 6) / (R ^ 6) ^ 2 := by
    field_simp [ne_of_gt hR6]
  linarith

/-- Pozo atractivo de London a larga distancia (`0 < R` y `A / C6 < R^6`). -/
theorem londonPauli_neg_large_R {A C6 R : ℝ}
    (hC6 : 0 < C6) (hR : 0 < R) (hgt : A / C6 < R ^ 6) :
    londonPauli A C6 R < 0 := by
  unfold londonPauli
  have hR6 : 0 < R ^ 6 := pow_pos hR 6
  have hR12 : R ^ 12 = (R ^ 6) ^ 2 := by ring
  rw [hR12]
  have hAC : A < C6 * R ^ 6 := by
    have h1 := (div_lt_iff₀ hC6).mp hgt
    linarith
  have hdiff : (A - C6 * R ^ 6) / (R ^ 6) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hAC) (sq_pos_of_pos hR6)
  have heq : A / (R ^ 6) ^ 2 - C6 / R ^ 6 = (A - C6 * R ^ 6) / (R ^ 6) ^ 2 := by
    field_simp [ne_of_gt hR6]
  linarith

/-- Criterio de de Boer (semiclásico): si la energía de punto cero, tratada como constante,
    supera la profundidad del pozo, `E_zpe + V(R)` es estrictamente positiva para todo `R ≠ 0`. -/
theorem de_boer_no_bound_state {A C6 R Ezpe : ℝ}
    (hA : 0 < A) (hR : R ≠ 0) (hdeboer : C6 ^ 2 / (4 * A) < Ezpe) :
    0 < Ezpe + londonPauli A C6 R := by
  have hmin := londonPauli_ge_min (C6 := C6) hA hR
  linarith

end NRS3.Helium
