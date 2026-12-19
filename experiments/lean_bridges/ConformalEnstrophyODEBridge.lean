import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sintiez.ConformalEnstrophyODEBridge

open MeasureTheory Set

abbrev Vec3 := Fin 3 → ℝ

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

/-- 1. Direct Cauchy-Schwarz inequality on `Cube3 L` via quadratic discriminant. -/
theorem cube3_cauchy_schwarz_sq
    (L : ℝ) (f : Vec3 → ℝ)
    (hf : IntegrableOn f (Cube3 L))
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Cube3 L))
    (h1 : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) (Cube3 L)) :
    (∫ x in Cube3 L, f x) ^ 2 ≤
      (∫ _ in Cube3 L, (1 : ℝ)) * (∫ x in Cube3 L, f x ^ 2) := by
  set V := ∫ _ in Cube3 L, (1 : ℝ)
  set I := ∫ x in Cube3 L, f x
  set J := ∫ x in Cube3 L, f x ^ 2
  have hV_nn : 0 ≤ V := MeasureTheory.integral_nonneg (fun _ => zero_le_one)
  have h_quad : ∀ t : ℝ, 0 ≤ V * t ^ 2 + 2 * I * t + J := by
    intro t
    have h_nn : 0 ≤ ∫ x in Cube3 L, (t * 1 + f x) ^ 2 :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have h_expand : ∀ x : Vec3, (t * 1 + f x) ^ 2 = (t ^ 2 * 1 + 2 * t * f x) + f x ^ 2 := by
      intro x; ring
    simp_rw [h_expand] at h_nn
    have hi1 : IntegrableOn (fun _ : Vec3 => t ^ 2 * (1 : ℝ)) (Cube3 L) := h1.const_mul (t ^ 2)
    have hi2 : IntegrableOn (fun x => 2 * t * f x) (Cube3 L) := hf.const_mul (2 * t)
    have h_s1 : (∫ x in Cube3 L, (t ^ 2 * 1 + 2 * t * f x) + f x ^ 2) =
        (∫ x in Cube3 L, t ^ 2 * 1 + 2 * t * f x) + (∫ x in Cube3 L, f x ^ 2) :=
      MeasureTheory.integral_add (hi1.add hi2) hf2
    have h_s2 : (∫ x in Cube3 L, t ^ 2 * 1 + 2 * t * f x) =
        (∫ _ in Cube3 L, t ^ 2 * (1 : ℝ)) + (∫ x in Cube3 L, 2 * t * f x) :=
      MeasureTheory.integral_add hi1 hi2
    rw [h_s1, h_s2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_nn
    linarith [show t ^ 2 * V + 2 * t * I + J = V * t ^ 2 + 2 * I * t + J by ring]
  by_cases hV0 : V = 0
  · have hI0 : I = 0 := by
      by_contra hI_ne
      have h_bad := h_quad (-(J + 1) / (2 * I))
      have h2I_ne : 2 * I ≠ 0 := mul_ne_zero two_ne_zero hI_ne
      have h_cancel : 2 * I * (-(J + 1) / (2 * I)) = -(J + 1) := by field_simp
      rw [hV0, zero_mul, zero_add, h_cancel] at h_bad
      linarith
    rw [hV0, hI0]; norm_num
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have h_min := h_quad (-I / V)
    have h_mul := mul_le_mul_of_nonneg_left h_min (le_of_lt hV_pos)
    have h_alg : V * (V * (-I / V) ^ 2 + 2 * I * (-I / V) + J) = V * J - I ^ 2 := by
      field_simp; ring
    rw [mul_zero, h_alg] at h_mul
    linarith

/-- 2. Quartic Enstrophy ODE Bound via Two-Square Young Absorption (`p = 4, q = 4/3`). -/
theorem quartic_enstrophy_ode_from_young_and_poincare
    (nu kappa c_p V C_s Z dZ_dt E_conf S_stretch : ℝ)
    (hnu : 0 < nu) (hkap : 0 < kappa) (hcp : 0 < c_p) (hV : 0 < V) (hZ : 0 ≤ Z)
    (h_bal : (1 / 2 : ℝ) * dZ_dt + nu * kappa * E_conf ≤ S_stretch)
    (h_poinc_cs : (c_p / V) * Z ^ 2 ≤ E_conf)
    (h_stretch : S_stretch ≤ C_s * Z * Real.sqrt Z) :
    dZ_dt ≤ 27 * C_s ^ 4 / (16 * (nu * kappa * c_p / V) ^ 3) - (nu * kappa * c_p / V) * Z ^ 2 := by
  let a : ℝ := nu * kappa * c_p / V
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have h_conf_lb : a * Z ^ 2 ≤ nu * kappa * E_conf := by
    have h1 := mul_le_mul_of_nonneg_left h_poinc_cs (mul_nonneg (le_of_lt hnu) (le_of_lt hkap))
    have h_eq : nu * kappa * (c_p / V * Z ^ 2) = a * Z ^ 2 := by dsimp [a]; ring
    linarith
  have h_sq_z : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ
  have h_y1 : 0 ≤ (a / 2) * (Z - (C_s / a) * Real.sqrt Z - (3 * C_s ^ 2) / (4 * a ^ 2)) ^ 2 := by
    positivity
  have h_y2 : 0 ≤ (C_s ^ 2 / (4 * a)) * (Real.sqrt Z - (3 * C_s) / (2 * a)) ^ 2 := by
    positivity
  have h_young_id : (a / 2) * Z ^ 2 + 27 * C_s ^ 4 / (32 * a ^ 3) - C_s * Z * Real.sqrt Z =
      (a / 2) * (Z - (C_s / a) * Real.sqrt Z - (3 * C_s ^ 2) / (4 * a ^ 2)) ^ 2 +
      (C_s ^ 2 / (4 * a)) * (Real.sqrt Z - (3 * C_s) / (2 * a)) ^ 2 := by
    have h_alg_sq :
        (a / 2) * (Z - (C_s / a) * Real.sqrt Z - (3 * C_s ^ 2) / (4 * a ^ 2)) ^ 2 +
        (C_s ^ 2 / (4 * a)) * (Real.sqrt Z - (3 * C_s) / (2 * a)) ^ 2 =
        (a / 2) * Z ^ 2 + 27 * C_s ^ 4 / (32 * a ^ 3) - C_s * Z * Real.sqrt Z +
        (3 * C_s ^ 2 / (4 * a)) * (Real.sqrt Z ^ 2 - Z) := by
      field_simp
      ring
    rw [h_alg_sq, h_sq_z]
    ring
  have h_young : C_s * Z * Real.sqrt Z ≤ (a / 2) * Z ^ 2 + 27 * C_s ^ 4 / (32 * a ^ 3) := by linarith
  have h_step : (1 / 2 : ℝ) * dZ_dt ≤ 27 * C_s ^ 4 / (32 * a ^ 3) - (a / 2) * Z ^ 2 := by linarith
  have h_alg : 2 * (27 * C_s ^ 4 / (32 * a ^ 3) - (a / 2) * Z ^ 2) =
      27 * C_s ^ 4 / (16 * a ^ 3) - a * Z ^ 2 := by
    field_simp
    ring
  linarith

/-- 3. Non-trivial analytical witness for quartic ODE absorption (
u = 1, kappa = 1, c_p = 1, V = 1, C_s = 1, Z = 4). -/
theorem witness_quartic_enstrophy_ode :
    (27 * (1 : ℝ) ^ 4 / (16 * (1 * 1 * 1 / 1) ^ 3) - (1 * 1 * 1 / 1) * 4 ^ 2) < 0 := by
  norm_num

#print axioms cube3_cauchy_schwarz_sq
#print axioms witness_quartic_enstrophy_ode
#print axioms quartic_enstrophy_ode_from_young_and_poincare

end Sintiez.ConformalEnstrophyODEBridge