import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Sintiez.EnstrophyEnergyBalanceBridge

open MeasureTheory intervalIntegral Set

/-- 1. Direct ODE Energy Decay from `HasDerivAt`. -/
theorem kinetic_energy_nonincreasing_from_ode
    (E Z : ℝ → ℝ) (nu T : ℝ)
    (hnu : 0 < nu) (hT : 0 ≤ T)
    (hE_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt E (-nu * Z t) t)
    (hZ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hZ_int : IntervalIntegrable Z volume 0 T) :
    E T ≤ E 0 := by
  have h_int_deriv : IntervalIntegrable (fun t => -nu * Z t) volume 0 T :=
    hZ_int.const_mul (-nu)
  have h_ftc := integral_eq_sub_of_hasDerivAt hE_deriv h_int_deriv
  have h_nonpos : (∫ t in (0 : ℝ)..T, -nu * Z t) ≤ 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hZ_i : 0 ≤ ∫ t in (0 : ℝ)..T, Z t :=
      intervalIntegral.integral_nonneg hT hZ_nonneg
    nlinarith
  linarith

/-- 2. Exponential Conformal Enstrophy Decay via Integrating Factor. -/
theorem conformal_enstrophy_exponential_decay_from_ode
    (Z Z' : ℝ → ℝ) (nu phi_min lam1 T : ℝ)
    (_hnu : 0 < nu) (_hphi : 1 ≤ phi_min) (_hlam : 0 < lam1) (hT : 0 ≤ T)
    (hZ_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt Z (Z' t) t)
    (hZ_ode : ∀ t ∈ Icc 0 T, Z' t ≤ -2 * nu * phi_min ^ 2 * lam1 * Z t)
    (hZ_int : IntervalIntegrable (fun t => (Z' t + 2 * nu * phi_min ^ 2 * lam1 * Z t) *
      Real.exp (2 * nu * phi_min ^ 2 * lam1 * t)) volume 0 T) :
    Z T ≤ Z 0 * Real.exp (-2 * nu * phi_min ^ 2 * lam1 * T) := by
  let rate : ℝ := 2 * nu * phi_min ^ 2 * lam1
  let W : ℝ → ℝ := fun t => Z t * Real.exp (rate * t)
  let W' : ℝ → ℝ := fun t => (Z' t + rate * Z t) * Real.exp (rate * t)
  have hW_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt W (W' t) t := by
    intro t ht
    have h_lin : HasDerivAt (fun s => rate * s) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    have h_exp : HasDerivAt (fun s => Real.exp (rate * s)) (Real.exp (rate * t) * rate) t :=
      h_lin.exp
    have h_prod := (hZ_deriv t ht).mul h_exp
    have h_alg : Z' t * Real.exp (rate * t) + Z t * (Real.exp (rate * t) * rate) = W' t := by
      dsimp [W']; ring
    rwa [h_alg] at h_prod
  have h_ftc := integral_eq_sub_of_hasDerivAt hW_deriv hZ_int
  have hW'_nonpos : ∀ t ∈ Icc 0 T, W' t ≤ 0 := by
    intro t ht
    dsimp [W', rate]
    have h1 : Z' t + 2 * nu * phi_min ^ 2 * lam1 * Z t ≤ 0 := by linarith [hZ_ode t ht]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt (Real.exp_pos _))
  have h_int_nonpos : (∫ t in (0 : ℝ)..T, W' t) ≤ 0 := by
    have h_neg : 0 ≤ ∫ t in (0 : ℝ)..T, -W' t :=
      intervalIntegral.integral_nonneg hT (fun t ht => neg_nonneg.mpr (hW'_nonpos t ht))
    rw [intervalIntegral.integral_neg] at h_neg
    linarith
  have hWT_le : W T ≤ W 0 := by linarith
  dsimp [W] at hWT_le
  simp only [mul_zero, Real.exp_zero, mul_one] at hWT_le
  have h_mul := mul_le_mul_of_nonneg_right hWT_le (le_of_lt (Real.exp_pos (-rate * T)))
  have h_z : rate * T + -rate * T = 0 := by ring
  have h_cancel : Z T * Real.exp (rate * T) * Real.exp (-rate * T) = Z T := by
    rw [mul_assoc, ← Real.exp_add, h_z, Real.exp_zero, mul_one]
  rw [h_cancel] at h_mul
  have h_rate_eq : -rate * T = -2 * nu * phi_min ^ 2 * lam1 * T := by dsimp [rate]; ring
  rwa [h_rate_eq] at h_mul

/-- 3. Non-trivial analytical witness with explicit `HasDerivAt` verification. -/
theorem witness_conformal_enstrophy_decay :
    let Z : ℝ → ℝ := fun t => 4 * Real.exp (-2 * t)
    (∀ t : ℝ, HasDerivAt Z (-2 * Z t) t) ∧ Z 1 ≤ 4 * Real.exp (-2) := by
  intro Z
  refine ⟨?_, by simp [Z]⟩
  intro t
  have h_lin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h_exp := h_lin.exp.const_mul (4 : ℝ)
  refine h_exp.congr_deriv ?_
  dsimp [Z]; ring

#print axioms kinetic_energy_nonincreasing_from_ode
#print axioms conformal_enstrophy_exponential_decay_from_ode
#print axioms witness_conformal_enstrophy_decay

end Sintiez.EnstrophyEnergyBalanceBridge