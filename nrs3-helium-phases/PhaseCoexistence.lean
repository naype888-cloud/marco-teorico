import Mathlib.Tactic

/-!
# PhaseCoexistence — Energía libre F = U - TS, Gibbs y punto triple

Formalización elemental de:
1. Energía libre de Helmholtz `F = U - T * S` y de Gibbs `G = F + P * V`.
2. Condición de punto triple como igualdad simultánea de tres potenciales
   `G1 T P = G2 T P ∧ G2 T P = G3 T P`.
3. Regla de fases de Gibbs para 1 componente (`F = 3 - Φ`): el punto triple
   (`Φ = 3`) fija `0` grados de libertad.
4. Obstrucción de fase sólida a `P = 0`: si a `P = 0` la fase sólida tiene
   energía libre estrictamente mayor que la fase líquida, no coexisten en `P = 0`.
-/

namespace NRS3.Helium

/-- Energía libre de Helmholtz `F = U - T * S`. -/
def helmholtzF (U T S : ℝ) : ℝ := U - T * S

/-- Potencial de Gibbs `G = F + P * V`. -/
def gibbsG (U T S P V : ℝ) : ℝ := helmholtzF U T S + P * V

/-- Punto triple entre tres fases con potenciales de Gibbs `G1, G2, G3`. -/
def triplePoint (G1 G2 G3 : ℝ → ℝ → ℝ) (T P : ℝ) : Prop :=
  G1 T P = G2 T P ∧ G2 T P = G3 T P

theorem triplePoint_eq_13 {G1 G2 G3 : ℝ → ℝ → ℝ} {T P : ℝ}
    (h : triplePoint G1 G2 G3 T P) : G1 T P = G3 T P :=
  h.1.trans h.2

/-- Regla de fases de Gibbs para 1 componente: `grados = 3 - Φ`. -/
def gibbsVarianceOneComp (phases : ℕ) : ℕ := 3 - phases

theorem triplePoint_zero_variance (phases : ℕ) (hle : phases ≤ 3) :
    gibbsVarianceOneComp phases = 0 ↔ phases = 3 := by
  unfold gibbsVarianceOneComp
  omega

/-- Si a presión `P = 0` el potencial de Gibbs sólido supera estrictamente al líquido
    (por ejemplo por energía cinética de punto cero > pozo de London), no hay
    coexistencia sólido–líquido en `P = 0`. -/
theorem no_solid_liquid_at_zero_pressure {Gsol Gliq Ggas : ℝ → ℝ → ℝ} {T : ℝ}
    (hgt : Gliq T 0 < Gsol T 0) : ¬ triplePoint Gsol Gliq Ggas T 0 := by
  intro htp
  linarith [htp.1]

/-- A presión `P = 0`, `gibbsG` coincide con `helmholtzF`. -/
theorem gibbsG_at_zero_pressure (U T S V : ℝ) :
    gibbsG U T S 0 V = helmholtzF U T S := by
  unfold gibbsG
  ring

end NRS3.Helium
