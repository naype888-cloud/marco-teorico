import Mathlib.Tactic

/-!
# SlaterKoster — Parametrización direccional Slater–Koster (s, p) y escala de Harrison

Formalización algebraica exacta para orbitales `s` y `p` (base de Carbono, Silicio y Oxígeno):
- Cosenos directores `(l, m, n)` con `l^2 + m^2 + n^2 = 1`.
- Integrales de enlace `E_ss`, `E_sp`, `E_pp_diag`, `E_pp_off` en función de `(Vssσ, Vspσ, Vppσ, Vppπ)`.
- Ley de decaimiento de Harrison `V_0 * (R_0 / R)^2` para `R > 0`.

Teoremas verificados:
1. Invarianza rotacional de la traza en el bloque `p`:
   `E_pp_diag l + E_pp_diag m + E_pp_diag n = Vppσ + 2 * Vppπ`
   para cualquier dirección unitaria `(l, m, n)`.
2. Simetría del acoplamiento cruzado `p_α ↔ p_β`: `E_pp_off l m = E_pp_off m l`.
3. Monotonía y positividad del decaimiento de Harrison para `R > 0`.
-/

namespace NRS3.Materials

/-- Cosenos directores unitarios del vector de enlace `R_ij`. -/
structure DirectionCosines where
  l : ℝ
  m : ℝ
  n : ℝ
  unit : l ^ 2 + m ^ 2 + n ^ 2 = 1

/-- Elemento `s ↔ s`. -/
def skSS (Vssσ : ℝ) : ℝ := Vssσ

/-- Elemento `s ↔ p_α` con coseno director `c ∈ {l, m, n}`. -/
def skSP (Vspσ c : ℝ) : ℝ := c * Vspσ

/-- Elemento diagonal `p_α ↔ p_α` con coseno director `c`. -/
def skPPDiag (Vppσ Vppπ c : ℝ) : ℝ :=
  c ^ 2 * Vppσ + (1 - c ^ 2) * Vppπ

/-- Elemento fuera de diagonal `p_α ↔ p_β` (`α ≠ β`) con cosenos `c₁, c₂`. -/
def skPPOff (Vppσ Vppπ c₁ c₂ : ℝ) : ℝ :=
  c₁ * c₂ * (Vppσ - Vppπ)

/-- **Invarianza rotacional de la traza en el bloque `p`:**
    la suma de los tres acoplamientos diagonales `p_x, p_y, p_z` vale `Vppσ + 2 * Vppπ`,
    independientemente de la orientación del enlace en `ℝ³`. -/
theorem skPP_trace_invariant (Vppσ Vppπ : ℝ) (d : DirectionCosines) :
    skPPDiag Vppσ Vppπ d.l + skPPDiag Vppσ Vppπ d.m + skPPDiag Vppσ Vppπ d.n =
      Vppσ + 2 * Vppπ := by
  unfold skPPDiag
  calc
    (d.l ^ 2 * Vppσ + (1 - d.l ^ 2) * Vppπ) +
      (d.m ^ 2 * Vppσ + (1 - d.m ^ 2) * Vppπ) +
      (d.n ^ 2 * Vppσ + (1 - d.n ^ 2) * Vppπ)
        = (d.l ^ 2 + d.m ^ 2 + d.n ^ 2) * Vppσ +
          (3 - (d.l ^ 2 + d.m ^ 2 + d.n ^ 2)) * Vppπ := by ring
    _ = 1 * Vppσ + (3 - 1) * Vppπ := by rw [d.unit]
    _ = Vppσ + 2 * Vppπ := by ring

/-- Simetría del bloque `p`: `E(p_α, p_β) = E(p_β, p_α)`. -/
theorem skPPOff_symm (Vppσ Vppπ c₁ c₂ : ℝ) :
    skPPOff Vppσ Vppπ c₁ c₂ = skPPOff Vppσ Vppπ c₂ c₁ := by
  unfold skPPOff
  ring

/-- Ley de decaimiento de Harrison `V(R) = V₀ * (R₀ / R)^2` (en eV). -/
noncomputable def harrisonScale (V₀ R₀ R : ℝ) : ℝ :=
  V₀ * (R₀ / R) ^ 2

/-- Si `R₁ < R₂` (positivos) y `V₀ > 0`, el hopping decae estrictamente al alejar los átomos. -/
theorem harrisonScale_antitone {V₀ R₀ R₁ R₂ : ℝ}
    (hV : 0 < V₀) (hR0 : 0 < R₀) (hR1 : 0 < R₁) (hlt : R₁ < R₂) :
    harrisonScale V₀ R₀ R₂ < harrisonScale V₀ R₀ R₁ := by
  unfold harrisonScale
  have hR2 : 0 < R₂ := lt_trans hR1 hlt
  have hdiv : R₀ / R₂ < R₀ / R₁ := div_lt_div_of_pos_left hR0 hR1 hlt
  have hpos2 : 0 < R₀ / R₂ := div_pos hR0 hR2
  have hsq : (R₀ / R₂) ^ 2 < (R₀ / R₁) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq hV

end NRS3.Materials
