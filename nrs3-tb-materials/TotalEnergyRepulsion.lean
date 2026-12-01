import Mathlib.Tactic

/-!
# TotalEnergyRepulsion — Modelo de pares banda + repulsión (forma Harrison / Lennard-Jones)

Modelo de energía de un par a separación `R`:
`E(R) = A / R^12 - B / R^2`
con `A > 0` (repulsión de corto alcance) y `B ≥ 0` (atracción de banda con escala de
Harrison `1 / R^2`).

**Alcance (declarado):** esta es una forma modelo de dos parámetros. No es el potencial
repulsivo de DFTB, que en la práctica se ajusta por *splines* contra cálculos de referencia.
Los teoremas valen para cualesquiera `A, B` con los signos indicados.

Teoremas verificados:
1. `tb_no_collapse`: si `0 < R` y `R^10 < A / B`, entonces `E(R) > 0`.
2. `tb_binding_region`: si `0 < R` y `A / B < R^10`, entonces `E(R) < 0`.
3. `tb_bounded_for_large_R`: si `1 ≤ R`, entonces `-B ≤ E(R)`.
4. `tb_bounded_below`: cota inferior **global** con constante explícita:
   `-(B * max 1 (B / A)) ≤ E(R)` para todo `R ≠ 0`.
-/

namespace NRS3.Materials

/-- Energía de un par: repulsión `A / R^12` menos atracción de banda `B / R^2`. -/
noncomputable def totalEnergyPair (A B R : ℝ) : ℝ :=
  A / R ^ 12 - B / R ^ 2

/-- **No-colapso:** a distancias cortas (`0 < R`, `R^10 < A / B`) la repulsión domina
    estrictamente a la atracción de banda. -/
theorem tb_no_collapse {A B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hlt : R ^ 10 < A / B) :
    0 < totalEnergyPair A B R := by
  unfold totalEnergyPair
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hR10 : 0 < R ^ 10 := pow_pos hR 10
  have hR12 : R ^ 12 = R ^ 2 * R ^ 10 := by ring
  have hAB : B * R ^ 10 < A := by
    have h1 := (lt_div_iff₀ hB).mp hlt
    linarith
  have hdiff : 0 < (A - B * R ^ 10) / R ^ 12 :=
    div_pos (sub_pos.mpr hAB) (pow_pos hR 12)
  have heq : A / R ^ 12 - B / R ^ 2 = (A - B * R ^ 10) / R ^ 12 := by
    rw [hR12]
    field_simp [ne_of_gt hR2, ne_of_gt hR10]
  linarith

/-- **Región enlazante:** para `A / B < R^10` la energía del par es negativa. -/
theorem tb_binding_region {A B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hgt : A / B < R ^ 10) :
    totalEnergyPair A B R < 0 := by
  unfold totalEnergyPair
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hR10 : 0 < R ^ 10 := pow_pos hR 10
  have hR12 : R ^ 12 = R ^ 2 * R ^ 10 := by ring
  have hAB : A < B * R ^ 10 := by
    have h1 := (div_lt_iff₀ hB).mp hgt
    linarith
  have hdiff : (A - B * R ^ 10) / R ^ 12 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hAB) (pow_pos hR 12)
  have heq : A / R ^ 12 - B / R ^ 2 = (A - B * R ^ 10) / R ^ 12 := by
    rw [hR12]
    field_simp [ne_of_gt hR2, ne_of_gt hR10]
  linarith

/-- **Cota a distancias grandes:** si `1 ≤ R`, entonces `-B ≤ E(R)`. -/
theorem tb_bounded_for_large_R {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R) :
    -B ≤ totalEnergyPair A B R := by
  unfold totalEnergyPair
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR12 : 0 < R ^ 12 := pow_pos (by linarith) 12
  have h1 : B / R ^ 2 ≤ B := div_le_self hB hR2
  have h2 : 0 ≤ A / R ^ 12 := div_nonneg hA hR12.le
  linarith

/-- Reescritura en la variable `u = (R^2)⁻¹`: `E(R) = A u^6 - B u`. -/
theorem totalEnergyPair_eq_inv_sq (A B R : ℝ) :
    totalEnergyPair A B R = A * ((R ^ 2)⁻¹) ^ 6 - B * (R ^ 2)⁻¹ := by
  unfold totalEnergyPair
  ring

/-- **Cota inferior global:** para `A > 0`, `B ≥ 0` y todo `R ≠ 0`,
    `-(B * max 1 (B / A)) ≤ E(R)`. La constante es explícita y no usa raíces. -/
theorem tb_bounded_below {A B R : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hR : R ≠ 0) :
    -(B * max 1 (B / A)) ≤ totalEnergyPair A B R := by
  rw [totalEnergyPair_eq_inv_sq]
  have hs : 0 < R ^ 2 := by positivity
  set u : ℝ := (R ^ 2)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hs
  set K : ℝ := max 1 (B / A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKB : B / A ≤ K := le_max_right _ _
  have hBK : 0 ≤ B * K := mul_nonneg hB (by linarith)
  rcases le_or_gt u K with huK | huK
  · have h6 : 0 ≤ A * u ^ 6 := by positivity
    have hBu : B * u ≤ B * K := mul_le_mul_of_nonneg_left huK hB
    linarith
  · have hu1 : 1 ≤ u := le_trans hK1 huK.le
    have h4 : 1 ≤ u ^ 4 := one_le_pow₀ hu1
    have hBA : B < u * A := (div_lt_iff₀ hA).mp (lt_of_le_of_lt hKB huK)
    have hAu5 : B ≤ A * u ^ 5 := by nlinarith
    have hnn : 0 ≤ A * u ^ 6 - B * u := by nlinarith
    linarith

end NRS3.Materials
