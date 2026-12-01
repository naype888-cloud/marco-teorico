import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# QuantumStatistics — Estadística de Bose–Einstein y Fermi–Dirac

Distribuciones en función de `x = (ε - μ) / T`:
- `fermiDirac x = 1 / (exp x + 1)`
- `boseEinstein x = 1 / (exp x - 1)`

Teoremas demostrados:
1. Exclusión de Pauli en Fermi–Dirac: `0 < fermiDirac x < 1` para todo `x : ℝ`.
2. Positividad de Bose–Einstein para `x > 0` (`ε > μ`).
3. Jerarquía estadística: `fermiDirac x < boseEinstein x` para todo `x > 0`.
4. No acotación de Bose–Einstein cuando `x → 0⁺`.

**Alcance (declarado):** el punto 4 es un ingrediente analítico de la condensación de
Bose–Einstein (la ocupación del estado fundamental no tiene cota cuando `μ → ε₀⁻`);
no es una demostración de la condensación ni de la superfluidez del ⁴He.
-/

namespace NRS3.Helium

/-- Ocupación media de Fermi–Dirac en variable reducida `x = (ε - μ) / T`. -/
noncomputable def fermiDirac (x : ℝ) : ℝ :=
  1 / (Real.exp x + 1)

/-- Ocupación media de Bose–Einstein en variable reducida `x = (ε - μ) / T`. -/
noncomputable def boseEinstein (x : ℝ) : ℝ :=
  1 / (Real.exp x - 1)

theorem fermiDirac_pos (x : ℝ) : 0 < fermiDirac x := by
  unfold fermiDirac
  exact div_pos one_pos (add_pos (Real.exp_pos x) one_pos)

theorem fermiDirac_lt_one (x : ℝ) : fermiDirac x < 1 := by
  unfold fermiDirac
  have h1 : 1 < Real.exp x + 1 := lt_add_of_pos_left 1 (Real.exp_pos x)
  exact (div_lt_one (by linarith)).mpr h1

theorem boseEinstein_pos {x : ℝ} (hx : 0 < x) : 0 < boseEinstein x := by
  unfold boseEinstein
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  exact div_pos one_pos (sub_pos.mpr hexp)

theorem fermiDirac_lt_boseEinstein {x : ℝ} (hx : 0 < x) :
    fermiDirac x < boseEinstein x := by
  unfold fermiDirac boseEinstein
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hden1 : 0 < Real.exp x - 1 := sub_pos.mpr hexp
  have hden2 : Real.exp x - 1 < Real.exp x + 1 := by linarith
  exact one_div_lt_one_div_of_lt hden1 hden2

/-- Bose–Einstein no está acotada superiormente cerca de `x = 0⁺`:
    para todo `M : ℝ`, existe `x > 0` con `M < boseEinstein x`. -/
theorem boseEinstein_unbounded (M : ℝ) :
    ∃ x > 0, M < boseEinstein x := by
  have hm : 0 < max M 0 + 1 := by positivity
  let target : ℝ := 1 + 1 / (max M 0 + 1)
  have htarget : 1 < target := by
    dsimp [target]
    linarith [div_pos one_pos hm]
  refine ⟨Real.log target, Real.log_pos htarget, ?_⟩
  unfold boseEinstein
  rw [Real.exp_log (by linarith)]
  have heq : 1 / (target - 1) = max M 0 + 1 := by
    dsimp [target]
    field_simp [ne_of_gt hm]
    ring
  rw [heq]
  linarith [le_max_left M 0]

end NRS3.Helium
