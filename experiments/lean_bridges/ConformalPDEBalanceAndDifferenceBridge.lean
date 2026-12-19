import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Sintiez.ConformalPDEBalanceAndDifferenceBridge

open MeasureTheory intervalIntegral Set

abbrev Vec3 := Fin 3 → ℝ

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

/-- 1. Bochner Integral Enstrophy Balance on `Cube3 L` without wrapper structures:
    Proves directly from `MeasureTheory.integral_add` and `integral_sub` that
    if `∫_{Cube3 L} (dt_half + ν * D_loc - S_loc) = 0`, then
    `(∫ dt_half) + ν * (∫ D_loc) = ∫ S_loc`. -/
theorem bochner_enstrophy_balance_on_cube
    (L nu : ℝ) (dt_half D_loc S_loc : Vec3 → ℝ)
    (h_dt : IntegrableOn dt_half (Cube3 L))
    (h_D : IntegrableOn D_loc (Cube3 L))
    (h_S : IntegrableOn S_loc (Cube3 L))
    (h_ptwise : ∀ x ∈ Cube3 L, dt_half x + nu * D_loc x - S_loc x = 0) :
    (∫ x in Cube3 L, dt_half x) + nu * (∫ x in Cube3 L, D_loc x) =
      ∫ x in Cube3 L, S_loc x := by
  have h_cube_meas : MeasurableSet (Cube3 L) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have h_zero_int : (∫ x in Cube3 L, (dt_half x + nu * D_loc x - S_loc x)) = 0 := by
    have h_ae : ∀ᵐ x ∂(volume.restrict (Cube3 L)),
        dt_half x + nu * D_loc x - S_loc x = 0 := by
      filter_upwards [ae_restrict_mem h_cube_meas] with x hx
      exact h_ptwise x hx
    rw [MeasureTheory.integral_congr_ae h_ae]
    simp
  have h_sum1 : (∫ x in Cube3 L, (dt_half x + nu * D_loc x - S_loc x)) =
      (∫ x in Cube3 L, (dt_half x + nu * D_loc x)) - (∫ x in Cube3 L, S_loc x) :=
    MeasureTheory.integral_sub (h_dt.add (h_D.const_mul nu)) h_S
  have h_sum2 : (∫ x in Cube3 L, (dt_half x + nu * D_loc x)) =
      (∫ x in Cube3 L, dt_half x) + (∫ x in Cube3 L, nu * D_loc x) :=
    MeasureTheory.integral_add h_dt (h_D.const_mul nu)
  rw [h_sum1, h_sum2, MeasureTheory.integral_const_mul] at h_zero_int
  linarith

/-- 2. Subcritical Difference Energy Decay via `HasDerivAt` and FTC:
    From `E'(t) + ν_min * E(t) ≤ κ * M_forcing` (`ν_min > 0, E(0) = 0`),
    proves `E(T) ≤ (κ * M_forcing / ν_min) * (1 - exp(-ν_min * T))`. -/
theorem difference_energy_dissipative_bound_from_ode
    (E E' : ℝ → ℝ) (nu_min kappa M_f T : ℝ)
    (hnu : 0 < nu_min) (hT : 0 ≤ T)
    (hE0 : E 0 = 0)
    (hE_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt E (E' t) t)
    (hE_ode : ∀ t ∈ Icc 0 T, E' t + nu_min * E t ≤ kappa * M_f)
    (h_int : IntervalIntegrable
      (fun t => (E' t + nu_min * E t - kappa * M_f) * Real.exp (nu_min * t)) volume 0 T) :
    E T ≤ (kappa * M_f / nu_min) * (1 - Real.exp (-nu_min * T)) := by
  have hnu_ne : nu_min ≠ 0 := ne_of_gt hnu
  let eq_val : ℝ := kappa * M_f / nu_min
  let Y : ℝ → ℝ := fun t => (E t - eq_val) * Real.exp (nu_min * t)
  let Y' : ℝ → ℝ := fun t => (E' t + nu_min * E t - kappa * M_f) * Real.exp (nu_min * t)
  have hY_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt Y (Y' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => E s - eq_val) (E' t) t := (hE_deriv t ht).sub_const eq_val
    have h_lin : HasDerivAt (fun s => nu_min * s) nu_min t := by
      simpa using (hasDerivAt_id t).const_mul nu_min
    have h2 : HasDerivAt (fun s => Real.exp (nu_min * s)) (Real.exp (nu_min * t) * nu_min) t :=
      h_lin.exp
    have h_prod := h1.mul h2
    have h_alg : E' t * Real.exp (nu_min * t) +
        (E t - eq_val) * (Real.exp (nu_min * t) * nu_min) = Y' t := by
      dsimp [Y', eq_val]
      field_simp
      ring
    rwa [h_alg] at h_prod
  have h_ftc := integral_eq_sub_of_hasDerivAt hY_deriv h_int
  have hY'_nonpos : ∀ t ∈ Icc 0 T, Y' t ≤ 0 := by
    intro t ht
    dsimp [Y']
    have h1 : E' t + nu_min * E t - kappa * M_f ≤ 0 := by linarith [hE_ode t ht]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt (Real.exp_pos _))
  have h_int_nonpos : (∫ t in (0 : ℝ)..T, Y' t) ≤ 0 := by
    have h_neg : 0 ≤ ∫ t in (0 : ℝ)..T, -Y' t :=
      intervalIntegral.integral_nonneg hT (fun t ht => neg_nonneg.mpr (hY'_nonpos t ht))
    rw [intervalIntegral.integral_neg] at h_neg
    linarith
  have hYT_le : Y T ≤ Y 0 := by linarith
  dsimp [Y] at hYT_le
  rw [hE0, zero_sub, mul_zero, Real.exp_zero, mul_one] at hYT_le
  have h_mul := mul_le_mul_of_nonneg_right hYT_le (le_of_lt (Real.exp_pos (-nu_min * T)))
  have h_z : nu_min * T + -nu_min * T = 0 := by ring
  have h_cancel : (E T - eq_val) * Real.exp (nu_min * T) * Real.exp (-nu_min * T) = E T - eq_val := by
    rw [mul_assoc, ← Real.exp_add, h_z, Real.exp_zero, mul_one]
  rw [h_cancel] at h_mul
  dsimp [eq_val] at h_mul
  linarith [show (kappa * M_f / nu_min) * (1 - Real.exp (-nu_min * T)) =
    kappa * M_f / nu_min + -(kappa * M_f / nu_min) * Real.exp (-nu_min * T) by ring]

/-- 3. Non-trivial analytical witness `E(t) = κ * (1 - exp(-t))` solving `E'(t) + E(t) = κ`. -/
theorem witness_difference_energy_ode (kappa : ℝ) :
    let E : ℝ → ℝ := fun t => kappa * (1 - Real.exp (-t))
    let E' : ℝ → ℝ := fun t => kappa * Real.exp (-t)
    E 0 = 0 ∧ (∀ t : ℝ, HasDerivAt E (E' t) t) ∧ (∀ t : ℝ, E' t + 1 * E t = kappa * 1) := by
  intro E E'
  refine ⟨by simp [E], ?_, ?_⟩
  · intro t
    have h_lin : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := h_lin.exp
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub h_exp).const_mul kappa
    refine h1.congr_deriv ?_
    dsimp [E']; ring
  · intro t
    dsimp [E, E']; ring

#print axioms bochner_enstrophy_balance_on_cube
#print axioms difference_energy_dissipative_bound_from_ode
#print axioms witness_difference_energy_ode

end Sintiez.ConformalPDEBalanceAndDifferenceBridge