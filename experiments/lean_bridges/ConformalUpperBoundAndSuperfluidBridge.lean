import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Sintiez.ConformalUpperBoundAndSuperfluidBridge

open MeasureTheory intervalIntegral Set

/-- 1. Experimental upper bound `κ ≤ eps_det / c_sens` from null GWOSC constraints. -/
theorem gwosc_null_result_implies_kappa_upper_bound
    (kappa c_sens delta_obs eps_det : ℝ)
    (hc : c_sens > 0)
    (h_model : c_sens * kappa ≤ delta_obs)
    (h_null : delta_obs ≤ eps_det) :
    kappa ≤ eps_det / c_sens := by
  rw [le_div_iff₀ hc]
  have h_mul : kappa * c_sens = c_sens * kappa := by ring
  linarith

/-- 2. Analogue-gravity amplification `(ξ_coh / l_P)²` in superfluid ⁴He / BEC. -/
theorem superfluid_coherence_amplifies_conformal_scale
    (c_0 l_P xi_coh : ℝ)
    (hc0 : c_0 > 0) (hlP : l_P > 0) (h_scale : l_P < xi_coh) :
    c_0 * xi_coh ^ 2 = (xi_coh / l_P) ^ 2 * (c_0 * l_P ^ 2) ∧
      c_0 * l_P ^ 2 < c_0 * xi_coh ^ 2 := by
  have hlP_ne : l_P ≠ 0 := ne_of_gt hlP
  refine ⟨?_, ?_⟩
  · field_simp
  · have h_sq : l_P ^ 2 < xi_coh ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left h_sq hc0

/-- 3. Contract-free Galerkin energy decay via `HasDerivAt` & FTC:
    From `E'(t) + ν * (1 + κ * W(t)²) * (2 * λ₁ * E(t)) = 0` (`ν > 0, κ ≥ 0, λ₁ > 0, E ≥ 0`),
    proves `E(T) ≤ E(0) * exp(-2 * ν * λ₁ * T)` without PDE smoothness assumptions. -/
theorem galerkin_ode_energy_decay_from_hasDerivAt
    (E E' W : ℝ → ℝ) (nu kappa lam1 T : ℝ)
    (hnu : nu > 0) (hkap : 0 ≤ kappa) (hlam : lam1 > 0) (hT : 0 ≤ T)
    (hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt E (E' t) t)
    (h_ode : ∀ t ∈ Icc 0 T, E' t + nu * (1 + kappa * W t ^ 2) * (2 * lam1 * E t) = 0)
    (h_int : IntervalIntegrable
      (fun t => (E' t + 2 * nu * lam1 * E t) * Real.exp (2 * nu * lam1 * t)) volume 0 T) :
    E T ≤ E 0 * Real.exp (-2 * nu * lam1 * T) := by
  let rate : ℝ := 2 * nu * lam1
  let Y : ℝ → ℝ := fun t => E t * Real.exp (rate * t)
  let Y' : ℝ → ℝ := fun t => (E' t + rate * E t) * Real.exp (rate * t)
  have hY_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt Y (Y' t) t := by
    intro t ht
    have h_lin : HasDerivAt (fun s => rate * s) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    have h_exp : HasDerivAt (fun s => Real.exp (rate * s)) (Real.exp (rate * t) * rate) t :=
      h_lin.exp
    have h_prod := (hE_deriv t ht).mul h_exp
    have h_alg : E' t * Real.exp (rate * t) + E t * (Real.exp (rate * t) * rate) = Y' t := by
      dsimp [Y']; ring
    rwa [h_alg] at h_prod
  have h_ftc := integral_eq_sub_of_hasDerivAt hY_deriv h_int
  have hY'_nonpos : ∀ t ∈ Icc 0 T, Y' t ≤ 0 := by
    intro t ht
    dsimp [Y', rate]
    have h_bal := h_ode t ht
    have h_extra : 0 ≤ 2 * nu * kappa * lam1 * W t ^ 2 * E t := by
      have hEt := hE_nn t ht
      positivity
    have h_alg : E' t + 2 * nu * lam1 * E t = -2 * nu * kappa * lam1 * W t ^ 2 * E t := by
      linarith [show nu * (1 + kappa * W t ^ 2) * (2 * lam1 * E t) =
        2 * nu * lam1 * E t + 2 * nu * kappa * lam1 * W t ^ 2 * E t by ring]
    have h_le0 : E' t + 2 * nu * lam1 * E t ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg h_le0 (le_of_lt (Real.exp_pos _))
  have h_int_nonpos : (∫ t in (0 : ℝ)..T, Y' t) ≤ 0 := by
    have h_neg : 0 ≤ ∫ t in (0 : ℝ)..T, -Y' t :=
      intervalIntegral.integral_nonneg hT (fun t ht => neg_nonneg.mpr (hY'_nonpos t ht))
    rw [intervalIntegral.integral_neg] at h_neg
    linarith
  have hYT_le : Y T ≤ Y 0 := by linarith
  dsimp [Y] at hYT_le
  simp only [mul_zero, Real.exp_zero, mul_one] at hYT_le
  have h_mul := mul_le_mul_of_nonneg_right hYT_le (le_of_lt (Real.exp_pos (-rate * T)))
  have h_z : rate * T + -rate * T = 0 := by ring
  have h_cancel : E T * Real.exp (rate * T) * Real.exp (-rate * T) = E T := by
    rw [mul_assoc, ← Real.exp_add, h_z, Real.exp_zero, mul_one]
  rw [h_cancel] at h_mul
  have h_rate_eq : -rate * T = -2 * nu * lam1 * T := by dsimp [rate]; ring
  rwa [h_rate_eq] at h_mul

/-- 4. Non-trivial analytical witness `E(t) = exp(-4 t)` with `ν = 1, κ = 1, λ₁ = 1, W(t) = 1`. -/
theorem witness_galerkin_ode_decay :
    let E : ℝ → ℝ := fun t => Real.exp (-4 * t)
    (∀ t : ℝ, HasDerivAt E (-4 * E t) t) ∧ E 1 ≤ Real.exp (-2) := by
  intro E
  refine ⟨?_, ?_⟩
  · intro t
    have h_lin : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
    have h_exp := h_lin.exp
    refine h_exp.congr_deriv ?_
    dsimp [E]; ring
  · dsimp [E]
    exact Real.exp_le_exp.mpr (by norm_num)

#print axioms gwosc_null_result_implies_kappa_upper_bound
#print axioms superfluid_coherence_amplifies_conformal_scale
#print axioms galerkin_ode_energy_decay_from_hasDerivAt
#print axioms witness_galerkin_ode_decay

end Sintiez.ConformalUpperBoundAndSuperfluidBridge