import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sintiez.ConformalGronwallConvergenceBridge

open MeasureTheory intervalIntegral Set

/-- 1. Self-contained inhomogeneous Grönwall inequality proved directly via `HasDerivAt` & FTC. -/
theorem inhomogeneous_gronwall_from_ftc
    (E E' : ℝ → ℝ) (C_stab kappa B T : ℝ)
    (hC : 0 < C_stab) (hT : 0 ≤ T)
    (hE0 : E 0 = 0)
    (hE_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt E (E' t) t)
    (hE_ode : ∀ t ∈ Icc 0 T, E' t ≤ C_stab * E t + kappa * B)
    (h_int : IntervalIntegrable
      (fun t => (E' t - C_stab * E t - kappa * B) * Real.exp (-C_stab * t)) volume 0 T) :
    E T ≤ (kappa * B / C_stab) * (Real.exp (C_stab * T) - 1) := by
  have hC_ne : C_stab ≠ 0 := ne_of_gt hC
  let shift : ℝ := kappa * B / C_stab
  let Y : ℝ → ℝ := fun t => (E t + shift) * Real.exp (-C_stab * t)
  let Y' : ℝ → ℝ := fun t => (E' t - C_stab * E t - kappa * B) * Real.exp (-C_stab * t)
  have hY_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt Y (Y' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => E s + shift) (E' t) t := (hE_deriv t ht).add_const shift
    have h_lin : HasDerivAt (fun s => -C_stab * s) (-C_stab) t := by
      simpa using (hasDerivAt_id t).const_mul (-C_stab)
    have h2 : HasDerivAt (fun s => Real.exp (-C_stab * s)) (Real.exp (-C_stab * t) * (-C_stab)) t :=
      h_lin.exp
    have h_prod := h1.mul h2
    have h_alg : E' t * Real.exp (-C_stab * t) +
        (E t + shift) * (Real.exp (-C_stab * t) * -C_stab) = Y' t := by
      dsimp [Y', shift]
      field_simp
      ring
    rwa [h_alg] at h_prod
  have h_ftc := integral_eq_sub_of_hasDerivAt hY_deriv h_int
  have hY'_nonpos : ∀ t ∈ Icc 0 T, Y' t ≤ 0 := by
    intro t ht
    dsimp [Y']
    have h1 : E' t - C_stab * E t - kappa * B ≤ 0 := by linarith [hE_ode t ht]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt (Real.exp_pos _))
  have h_int_nonpos : (∫ t in (0 : ℝ)..T, Y' t) ≤ 0 := by
    have h_neg : 0 ≤ ∫ t in (0 : ℝ)..T, -Y' t :=
      intervalIntegral.integral_nonneg hT (fun t ht => neg_nonneg.mpr (hY'_nonpos t ht))
    rw [intervalIntegral.integral_neg] at h_neg
    linarith
  have hYT_le : Y T ≤ Y 0 := by linarith
  dsimp [Y] at hYT_le
  rw [hE0, zero_add, mul_zero, Real.exp_zero, mul_one] at hYT_le
  have h_mul := mul_le_mul_of_nonneg_right hYT_le (le_of_lt (Real.exp_pos (C_stab * T)))
  have h_z : -C_stab * T + C_stab * T = 0 := by ring
  have h_cancel : (E T + shift) * Real.exp (-C_stab * T) * Real.exp (C_stab * T) = E T + shift := by
    rw [mul_assoc, ← Real.exp_add, h_z, Real.exp_zero, mul_one]
  rw [h_cancel] at h_mul
  dsimp [shift] at h_mul
  linarith [show (kappa * B / C_stab) * (Real.exp (C_stab * T) - 1) =
    (kappa * B / C_stab) * Real.exp (C_stab * T) - kappa * B / C_stab by ring]

/-- 2. Subcritical `κ → 0⁺` convergence. -/
theorem conformal_difference_vanishes_as_kappa_zero
    (E E' : ℝ → ℝ) (C_stab B T eps : ℝ)
    (hC : 0 < C_stab) (hB : 0 ≤ B) (hT : 0 ≤ T) (heps : 0 < eps)
    (hE0 : E 0 = 0)
    (hE_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt E (E' t) t)
    (hE_ode : ∀ kappa : ℝ, 0 < kappa → ∀ t ∈ Icc 0 T, E' t ≤ C_stab * E t + kappa * B)
    (h_int : ∀ kappa : ℝ, 0 < kappa → IntervalIntegrable
      (fun t => (E' t - C_stab * E t - kappa * B) * Real.exp (-C_stab * t)) volume 0 T) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ kappa : ℝ, 0 < kappa → kappa < delta → E T < eps := by
  let denom : ℝ := (B + 1) * Real.exp (C_stab * T)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let delta : ℝ := (eps * C_stab) / denom
  refine ⟨delta, div_pos (mul_pos heps hC) hdenom_pos, ?_⟩
  intro kappa hkap hkap_lt
  have h_gron := inhomogeneous_gronwall_from_ftc E E' C_stab kappa B T hC hT hE0 hE_deriv
    (hE_ode kappa hkap) (h_int kappa hkap)
  have h_exp_ge1 : 1 ≤ Real.exp (C_stab * T) := Real.one_le_exp (mul_nonneg (le_of_lt hC) hT)
  have h_sub_lt : Real.exp (C_stab * T) - 1 < Real.exp (C_stab * T) := by linarith
  have h_prod_lt : (kappa * B) * (Real.exp (C_stab * T) - 1) < kappa * denom := by
    dsimp [denom]
    nlinarith [mul_nonneg (le_of_lt hkap) hB]
  have h_kap_denom : kappa * denom < eps * C_stab := by
    have h1 := (lt_div_iff₀ hdenom_pos).mp hkap_lt
    linarith
  have h_div_lt : (kappa * B / C_stab) * (Real.exp (C_stab * T) - 1) < eps := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
    linarith
  linarith

/-- 3. Non-trivial analytical witness `E(t) = κ * (exp(t) - 1)` solving `E'(t) = E(t) + κ`. -/
theorem witness_inhomogeneous_gronwall (kappa : ℝ) :
    let E : ℝ → ℝ := fun t => kappa * (Real.exp t - 1)
    let E' : ℝ → ℝ := fun t => kappa * Real.exp t
    E 0 = 0 ∧ (∀ t : ℝ, HasDerivAt E (E' t) t) ∧ (∀ t : ℝ, E' t = 1 * E t + kappa * 1) := by
  intro E E'
  refine ⟨by simp [E], ?_, ?_⟩
  · intro t
    simpa [E'] using ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).const_mul kappa
  · intro t
    dsimp [E, E']; ring

#print axioms inhomogeneous_gronwall_from_ftc
#print axioms conformal_difference_vanishes_as_kappa_zero
#print axioms witness_inhomogeneous_gronwall

end Sintiez.ConformalGronwallConvergenceBridge