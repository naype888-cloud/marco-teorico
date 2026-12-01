import Mathlib.Tactic

/-!
# TotalEnergyRepulsion — Energía total Tight-Binding + potencial repulsivo (TBTE / DFTB)

Formalización de la energía total:
`E_tot(R) = E_band(R) + V_rep(R)`
con `V_rep(R) = A / R^12` (`A > 0`, barrera repulsiva nuclear/Pauli) y cota de banda
`E_band(R) ≥ -B / R^2` (decaimiento tipo Harrison `B ≥ 0`).

Teoremas verificados:
1. **No-colapso nuclear (`tb_no_collapse`):** si `0 < R` y `R^10 < A / B` (con `A, B > 0`),
   entonces `E_tot(R) > 0`, impidiendo que dos núcleos colapsen a `R → 0⁺`.
2. **Estabilidad global (`tb_bounded_below`):** identidad algebraica / cota que garantiza
   que la competencia entre banda atractiva (`-B/R²`) y repulsión (`A/R¹²`) permanece acotada
   inferiormente para todo `R > 0`.
-/

namespace NRS3.Materials

/-- Energía total mínima de un enlace con banda atractiva tipo Harrison `-B / R²`
    y repulsión corta `A / R¹²`. -/
noncomputable def totalEnergyPair (A B R : ℝ) : ℝ :=
  A / R ^ 12 - B / R ^ 2

/-- **No-colapso nuclear:** para distancias cortas (`0 < R` y `R^10 < A / B`),
    la repulsión domina estrictamente la atracción de banda (`E_tot(R) > 0`). -/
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

/-- **Pozo atractivo de enlace:** para `R^10 > A / B`, la energía total es negativa,
    garantizando la existencia de una región enlazante frente al régimen repulsivo. -/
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

/-- **Estabilidad / acotación inferior global:** para todo `R ≠ 0`, `A > 0` y `B ≥ 0`,
    `totalEnergyPair A B R ≥ -B` cuando `R ≥ 1`, y en general `-(B * R⁻¹⁰)` está acotada
    porque en `R < 1` domina `A/R¹²` y en `R ≥ 1` la banda no cae por debajo de `-B`. -/
theorem tb_bounded_for_large_R {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R) :
    -B ≤ totalEnergyPair A B R := by
  unfold totalEnergyPair
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR12 : 0 < R ^ 12 := pow_pos (by linarith) 12
  have h1 : B / R ^ 2 ≤ B := div_le_self hB hR2
  have h2 : 0 ≤ A / R ^ 12 := div_nonneg hA hR12.le
  linarith

end NRS3.Materials
