import Mathlib
import NRS3Hidrogeno.HardyEntero
import NRS3Hidrogeno.Cinetica

/-!
# Hydrogen on the integer sites of the cube

The electron sits on the sites `p ∈ ℤ³` of the box of half-side `M`, including the cell `0` of the
nucleus: the electron may cross the nucleus. Every other site is at distance
`a √(p₁² + p₂² + p₃²) ≥ a`: there is no distance below one step between distinct sites. The
Coulomb form is `-(k / a) Σ c_p ψ_p²`, with the weight `c_p = 1 / √(RN p) = a / r` on every other
site and a free parameter `w ≥ 0` on the nucleus cell: the cell of the nucleus has no distance,
so its weight is a modelling choice and not a consequence. `w = 0` is the convention `1 / 0 = 0`;
the average of `1 / r` over the cell of side `1` is about `2.38` (numerical, not proved here).
The only hop is the axis step `p ↦ p + e_i`.

* the energy is bounded below by `-(k / a) max 1 w` and, by Hardy's inequality on the integer sites
  (`hardy_entero_nucleo`), by `-2 k² max 1 (25 w² / 108)` for every `a` and every box;
* a single site next to the nucleus is a unit state of energy `3 / a² - k / a`.
-/

namespace NRS3Hidrogeno

open Finset

noncomputable section

/-- The sites of the box of half-side `M`, including the nucleus cell. -/
def cuboE (M : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)

lemma zero_mem_cuboE (M : ℕ) : (0 : ℤ × ℤ × ℤ) ∈ cuboE M := by
  simp [cuboE]

/-- The distance from the nucleus cell, for cell side `a`; it is `0` on the nucleus cell. -/
def radiusE (a : ℝ) (p : ℤ × ℤ × ℤ) : ℝ := a * √(RN p)

lemma RN_zero : RN (0 : ℤ × ℤ × ℤ) = 0 := by
  have hx : ∀ i, xi (0 : ℤ × ℤ × ℤ) i = 0 := by
    intro i; fin_cases i <;> simp [xi]
  simp [RN, hx]

lemma RN_nonneg (p : ℤ × ℤ × ℤ) : 0 ≤ RN p := by
  unfold RN
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma sqrt_RN_ge_one {p : ℤ × ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ √(RN p) := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (RN_ge_one p hp)

lemma radiusE_ge {a : ℝ} (ha : 0 < a) {p : ℤ × ℤ × ℤ} (hp : p ≠ 0) : a ≤ radiusE a p := by
  unfold radiusE
  nlinarith [sqrt_RN_ge_one hp]

lemma radiusE_pos {a : ℝ} (ha : 0 < a) {p : ℤ × ℤ × ℤ} (hp : p ≠ 0) : 0 < radiusE a p :=
  lt_of_lt_of_le ha (radiusE_ge ha hp)

/-- The Coulomb weight of a site: `a / r = 1 / √(RN p)` away from the nucleus and the parameter `w`
on the nucleus cell. -/
def coulW (w : ℝ) (p : ℤ × ℤ × ℤ) : ℝ := if p = 0 then w else 1 / √(RN p)

lemma coulW_zero (w : ℝ) : coulW w 0 = w := by simp [coulW]

lemma coulW_of_ne {w : ℝ} {p : ℤ × ℤ × ℤ} (hp : p ≠ 0) : coulW w p = 1 / √(RN p) := by
  simp [coulW, hp]

lemma coulW_nonneg {w : ℝ} (hw : 0 ≤ w) (p : ℤ × ℤ × ℤ) : 0 ≤ coulW w p := by
  by_cases hp : p = 0
  · subst hp; rw [coulW_zero]; exact hw
  · rw [coulW_of_ne hp]; positivity

lemma coulW_le (w : ℝ) (p : ℤ × ℤ × ℤ) : coulW w p ≤ max 1 w := by
  by_cases hp : p = 0
  · subst hp; rw [coulW_zero]; exact le_max_right _ _
  · rw [coulW_of_ne hp]
    refine le_trans ?_ (le_max_left _ _)
    rw [div_le_one (lt_of_lt_of_le one_pos (sqrt_RN_ge_one hp))]
    exact sqrt_RN_ge_one hp

/-- Coulomb form `-(k / a) Σ c_p ψ_p²` on the sites (`c_p = a / r`, and `w` on the nucleus cell). -/
def coulombE (k a w : ℝ) (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  -(k / a) * ∑ p ∈ S, coulW w p * ψ p ^ 2

/-- The energy form: every axis edge that touches the support, plus the Coulomb form. -/
def energyE (k a w : ℝ) (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  kineticFull a S ψ + coulombE k a w S ψ

/-- Unit states of the box: zero outside the sites; they may be nonzero on the nucleus cell. -/
def UnitE (M : ℕ) : Set (ℤ × ℤ × ℤ → ℝ) :=
  {ψ | (∀ p ∉ cuboE M, ψ p = 0) ∧ ∑ p ∈ cuboE M, ψ p ^ 2 = 1}

/-- The ground energy of the box of half-side `M`. -/
def groundE (k a w : ℝ) (M : ℕ) : ℝ := ⨅ ψ : UnitE M, energyE k a w (cuboE M) ψ

/-! ## Lower bounds -/

/-- The Coulomb form is bounded below by `-(k / a) max 1 w`. -/
lemma coulombE_ge {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ}
    (ψ : ℤ × ℤ × ℤ → ℝ) :
    -(k / a) * max 1 w * ∑ p ∈ cuboE M, ψ p ^ 2 ≤ coulombE k a w (cuboE M) ψ := by
  unfold coulombE
  have h : ∑ p ∈ cuboE M, coulW w p * ψ p ^ 2 ≤ max 1 w * ∑ p ∈ cuboE M, ψ p ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (coulW_le w p) (sq_nonneg _)
  have hk' : 0 ≤ k / a := div_nonneg hk ha.le
  have := mul_le_mul_of_nonneg_left h hk'
  linarith

lemma kineticE_nonneg {a : ℝ} (S : Finset (ℤ × ℤ × ℤ)) (ψ : ℤ × ℤ × ℤ → ℝ) :
    0 ≤ kineticFull a S ψ := by
  unfold kineticFull
  have : 0 ≤ 1 / (2 * a ^ 2) := by positivity
  exact mul_nonneg this (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => sq_nonneg _)

lemma energyE_ge {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ}
    {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ψ ∈ UnitE M) :
    -(k / a) * max 1 w ≤ energyE k a w (cuboE M) ψ := by
  have h := coulombE_ge hk ha (w := w) (M := M) ψ
  rw [hψ.2, mul_one] at h
  unfold energyE
  linarith [kineticE_nonneg (a := a) (cuboE M) ψ]

lemma bddBelowE {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (M : ℕ) :
    BddBelow (Set.range fun ψ : UnitE M => energyE k a w (cuboE M) ψ) :=
  ⟨-(k / a) * max 1 w, by rintro _ ⟨ψ, rfl⟩; exact energyE_ge hk ha ψ.2⟩

/-- **Variational principle**: every unit state bounds the ground energy above. -/
theorem groundE_le {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (M : ℕ)
    {ψ : ℤ × ℤ × ℤ → ℝ} (hψ : ψ ∈ UnitE M) :
    groundE k a w M ≤ energyE k a w (cuboE M) ψ :=
  ciInf_le (bddBelowE hk ha M) ⟨ψ, hψ⟩

theorem le_groundE {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (M : ℕ)
    [Nonempty (UnitE M)] : -(k / a) * max 1 w ≤ groundE k a w M :=
  le_ciInf fun ψ => energyE_ge hk ha ψ.2

/-- **Hardy's inequality bounds the energy below by `-2 k² max 1 (25 w² / 108)`**, for every cell
`a` and every box: no dependence on `a` nor `M`. For `w ≤ 2` the factor is `1`. -/
theorem energyE_ge_hardy {k a w : ℝ} (ha : 0 < a) {M : ℕ} {ψ : ℤ × ℤ × ℤ → ℝ}
    (hψ : ψ ∈ UnitE M) :
    -(k ^ 2 / (2 * (1 / 4)) * max 1 (25 * w ^ 2 / 108)) ≤ energyE k a w (cuboE M) ψ := by
  set K : ℝ := max 1 (25 * w ^ 2 / 108) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  set ρ : ℤ × ℤ × ℤ → ℝ := fun p => if p = 0 then (108 / 25 : ℝ) else 1 / RN p with hρ
  have hρ0 : ρ 0 = 108 / 25 := by simp [hρ]
  have hρne : ∀ p, p ≠ 0 → ρ p = 1 / RN p := fun p hp => by simp [hρ, hp]
  have hρpos : ∀ p, 0 < ρ p := by
    intro p
    by_cases hp : p = 0
    · subst hp; rw [hρ0]; norm_num
    · have h1 := RN_ge_one p hp
      rw [hρne p hp]
      positivity
  set T := ∑ i : Fin 3, ∑ p ∈ edgeBase (cuboE M) i, (ψ (p + axis i) - ψ p) ^ 2 with hT
  set X := ∑ p ∈ cuboE M, coulW w p * ψ p ^ 2 with hX
  have hH := hardy_entero_nucleo (cuboE M) ψ hψ.1
  -- Cauchy–Schwarz with weights: X² ≤ K · Σ ρ ψ²
  have hcw : ∀ p, (coulW w p) ^ 2 / ρ p ≤ K := by
    intro p
    by_cases hp : p = 0
    · subst hp
      rw [coulW_zero, hρ0]
      calc w ^ 2 / (108 / 25) = 25 * w ^ 2 / 108 := by ring
        _ ≤ K := le_max_right _ _
    · have h1 := RN_ge_one p hp
      have hs := sqrt_RN_ge_one hp
      rw [coulW_of_ne hp, hρne p hp]
      have : (1 / √(RN p)) ^ 2 / (1 / RN p) = 1 := by
        rw [div_pow, Real.sq_sqrt (RN_nonneg p)]
        have : RN p ≠ 0 := by linarith
        field_simp
      rw [this]; exact hK1
  have hcs : X ^ 2 ≤ K * ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (cuboE M)
      (fun p => coulW w p * ψ p / √(ρ p)) (fun p => √(ρ p) * ψ p)
    have e1 : ∑ p ∈ cuboE M, coulW w p * ψ p / √(ρ p) * (√(ρ p) * ψ p) = X := by
      rw [hX]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : √(ρ p) ≠ 0 := (Real.sqrt_pos.2 (hρpos p)).ne'
      field_simp
    have e2 : ∑ p ∈ cuboE M, (√(ρ p) * ψ p) ^ 2 = ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (hρpos p).le]
    have e3 : ∑ p ∈ cuboE M, (coulW w p * ψ p / √(ρ p)) ^ 2 ≤ K := by
      calc ∑ p ∈ cuboE M, (coulW w p * ψ p / √(ρ p)) ^ 2
          = ∑ p ∈ cuboE M, ((coulW w p) ^ 2 / ρ p) * ψ p ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [div_pow, mul_pow, Real.sq_sqrt (hρpos p).le]; ring
        _ ≤ ∑ p ∈ cuboE M, K * ψ p ^ 2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hcw p) (sq_nonneg _)
        _ = K := by rw [← Finset.mul_sum, hψ.2, mul_one]
    rw [e1, e2] at h
    calc X ^ 2 ≤ (∑ p ∈ cuboE M, (coulW w p * ψ p / √(ρ p)) ^ 2) *
          ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 := h
      _ ≤ K * ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 :=
          mul_le_mul_of_nonneg_right e3
            (Finset.sum_nonneg fun p _ => mul_nonneg (hρpos p).le (sq_nonneg _))
  have hlX : X ^ 2 ≤ 4 * K * T := by
    have : ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 ≤ 4 * T := by linarith
    calc X ^ 2 ≤ K * ∑ p ∈ cuboE M, ρ p * ψ p ^ 2 := hcs
      _ ≤ K * (4 * T) := mul_le_mul_of_nonneg_left this hK0.le
      _ = 4 * K * T := by ring
  have hk1 : kineticFull a (cuboE M) ψ = 1 / (2 * a ^ 2) * T := rfl
  have hc1 : coulombE k a w (cuboE M) ψ = -(k / a) * X := rfl
  unfold energyE
  rw [hk1, hc1]
  have ha0 := ha.ne'
  have key : X ^ 2 / (8 * K * a ^ 2) - k * X / a + k ^ 2 / (2 * (1 / 4)) * K =
      (X - 4 * K * k * a) ^ 2 / (8 * K * a ^ 2) := by
    field_simp
    ring
  have h3 : 0 ≤ (X - 4 * K * k * a) ^ 2 / (8 * K * a ^ 2) := by positivity
  have h4 : X ^ 2 / (8 * K * a ^ 2) ≤ 1 / (2 * a ^ 2) * T := by
    have e : 1 / (2 * a ^ 2) * T = (4 * K * T) / (8 * K * a ^ 2) := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right hlX (by positivity)
  have h5 : -(k / a) * X = -(k * X / a) := by ring
  rw [h5]
  linarith

/-! ## A trial state: one site next to the nucleus -/

/-- The site `(1, 0, 0)`, next to the nucleus cell. -/
def e1 : ℤ × ℤ × ℤ := (1, 0, 0)

/-- The trial state: the unit state on that site. -/
def trialE : ℤ × ℤ × ℤ → ℝ := fun p => if p = e1 then 1 else 0

lemma e1_mem {M : ℕ} (hM : 1 ≤ M) : e1 ∈ cuboE M := by
  have : (1 : ℤ) ≤ M := by exact_mod_cast hM
  simp [cuboE, e1]
  all_goals omega

lemma trialE_zero {M : ℕ} (hM : 1 ≤ M) : ∀ p ∉ cuboE M, trialE p = 0 := by
  intro p hp
  have : p ≠ e1 := fun h => hp (h ▸ e1_mem hM)
  simp [trialE, this]

lemma sum_trialE {M : ℕ} (hM : 1 ≤ M) : ∑ p ∈ cuboE M, trialE p ^ 2 = 1 := by
  rw [Finset.sum_eq_single e1]
  · simp [trialE]
  · intro p _ hp
    simp [trialE, hp]
  · intro h
    exact absurd (e1_mem hM) h

lemma trialE_unit {M : ℕ} (hM : 1 ≤ M) : trialE ∈ UnitE M :=
  ⟨trialE_zero hM, sum_trialE hM⟩

lemma RN_e1 : RN e1 = 1 := by
  rw [RN_eq]
  simp [xi, e1]

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [e1] at this

lemma coulW_e1 (w : ℝ) : coulW w e1 = 1 := by
  rw [coulW_of_ne e1_ne_zero, RN_e1]
  simp

lemma radiusE_e1 (a : ℝ) : radiusE a e1 = a := by
  unfold radiusE
  rw [RN_e1]
  simp

lemma coulombE_trial {k a w : ℝ} {M : ℕ} (hM : 1 ≤ M) :
    coulombE k a w (cuboE M) trialE = -(k / a) := by
  unfold coulombE
  rw [Finset.sum_eq_single e1]
  · simp [trialE, coulW_e1]
  · intro p _ hp
    simp [trialE, hp]
  · intro h
    exact absurd (e1_mem hM) h

lemma axis_ne_zero (i : Fin 3) : axis i ≠ 0 := by
  fin_cases i <;> simp [axis]

lemma adjE_trial (M : ℕ) : adjForm (cuboE M) trialE = 0 := by
  unfold adjForm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p = e1
  · have : p + axis i ≠ e1 := by
      rw [hp]
      intro h
      exact axis_ne_zero i (by simpa using h)
    simp [trialE, this]
  · simp [trialE, hp]

/-- The energy of the trial site: `3 / a² - k / a`, whatever the weight `w` of the nucleus cell. -/
theorem energyE_trial {k a w : ℝ} (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    energyE k a w (cuboE M) trialE = 3 / a ^ 2 - k / a := by
  unfold energyE
  rw [kineticFull_eq a (cuboE M) trialE (trialE_zero hM), sum_trialE hM, adjE_trial,
    coulombE_trial hM]
  have := ha.ne'
  field_simp
  ring

/-- **An upper bound for the ground energy of the box.** -/
theorem groundE_le_trial {k a w : ℝ} (hk : 0 ≤ k) (ha : 0 < a) {M : ℕ}
    (hM : 1 ≤ M) : groundE k a w M ≤ 3 / a ^ 2 - k / a := by
  rw [← energyE_trial (k := k) (w := w) ha hM]
  exact groundE_le hk ha M (trialE_unit hM)

/-- **The ground energy of every box is at least `-2 k² max 1 (25 w² / 108)`**, for every cell
`a`. -/
theorem le_groundE_hardy {k a w : ℝ} (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    -(k ^ 2 / (2 * (1 / 4)) * max 1 (25 * w ^ 2 / 108)) ≤ groundE k a w M := by
  have : Nonempty (UnitE M) := ⟨⟨trialE, trialE_unit hM⟩⟩
  exact le_ciInf fun ψ => energyE_ge_hardy ha ψ.2

end

end NRS3Hidrogeno
