import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sintiez.ConformalSelfSimilarArrestBridge

open MeasureTheory intervalIntegral Set

abbrev Vec3 := Fin 3 → ℝ

def Cube3 (L : ℝ) : Set Vec3 :=
  Set.pi univ (fun _ : Fin 3 => Icc 0 L)

/-- 1. Bochner Integral Splitting of Conformal Dissipation on `Cube3 L`. -/
theorem bochner_conformal_dissipation_splitting
    (L nu kappa : ℝ) (w_sq g : Vec3 → ℝ)
    (hg_int : IntegrableOn g (Cube3 L))
    (hwg_int : IntegrableOn (fun x => w_sq x * g x) (Cube3 L)) :
    (∫ x in Cube3 L, nu * (1 + kappa * w_sq x) * g x) =
      nu * (∫ x in Cube3 L, g x) + nu * kappa * (∫ x in Cube3 L, w_sq x * g x) := by
  have h_fun : (fun x => nu * (1 + kappa * w_sq x) * g x) =
      (fun x => nu * g x + (nu * kappa) * (w_sq x * g x)) := by
    ext x; ring
  rw [h_fun, MeasureTheory.integral_add (hg_int.const_mul nu) (hwg_int.const_mul (nu * kappa)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- 2. Riccati/Bernoulli Differential Arrest via `HasDerivAt` & FTC. -/
theorem quadratic_dissipation_ode_arrests_blowup
    (y y' : ℝ → ℝ) (alpha T : ℝ)
    (halpha : 0 < alpha) (hT : 0 ≤ T)
    (hy_pos : ∀ t ∈ uIcc 0 T, 0 < y t)
    (hy_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt y (y' t) t)
    (hy_ode : ∀ t ∈ Icc 0 T, y' t ≤ -alpha * (y t) ^ 2)
    (h_int : IntervalIntegrable (fun t => y' t / (y t) ^ 2) volume 0 T) :
    y T ≤ y 0 / (1 + alpha * y 0 * T) := by
  have h_inv_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s => -(y s)⁻¹) (y' t / (y t) ^ 2) t := by
    intro t ht
    have hy_ne : y t ≠ 0 := ne_of_gt (hy_pos t ht)
    have h1 := ((hy_deriv t ht).inv hy_ne).neg
    refine h1.congr_deriv ?_
    field_simp
  have h_ftc := integral_eq_sub_of_hasDerivAt h_inv_deriv h_int
  have h_le_neg_alpha : (∫ t in (0 : ℝ)..T, y' t / (y t) ^ 2) ≤ -alpha * T := by
    have h_pt : ∀ t ∈ Icc 0 T, y' t / (y t) ^ 2 ≤ -alpha := by
      intro t ht
      have ht_u : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ht
      have hy2_pos : 0 < (y t) ^ 2 := sq_pos_of_pos (hy_pos t ht_u)
      rw [div_le_iff₀ hy2_pos]
      exact hy_ode t ht
    have h_mono := intervalIntegral.integral_mono_on hT h_int intervalIntegrable_const h_pt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_mono
    linarith [show T * -alpha = -alpha * T by ring]
  have h_inv_bound : (y 0)⁻¹ + alpha * T ≤ (y T)⁻¹ := by linarith
  have hy0_pos : 0 < y 0 := hy_pos 0 (left_mem_uIcc)
  have hyT_pos : 0 < y T := hy_pos T (right_mem_uIcc)
  have h_denom_pos : 0 < 1 + alpha * y 0 * T := by positivity
  have h_eq_lhs : (y 0)⁻¹ + alpha * T = (1 + alpha * y 0 * T) / y 0 := by
    field_simp [ne_of_gt hy0_pos]
  rw [h_eq_lhs] at h_inv_bound
  have h_inv_le := inv_anti₀ (div_pos h_denom_pos hy0_pos) h_inv_bound
  rw [inv_inv, inv_div] at h_inv_le
  exact h_inv_le

/-- 3. Non-trivial analytical witness `y(t) = 1 / (1 + t)` solving `y'(t) = -y(t)²`. -/
theorem witness_quadratic_ode_arrest :
    let y : ℝ → ℝ := fun t => 1 / (1 + t)
    (∀ t : ℝ, 0 ≤ t → HasDerivAt y (-(y t) ^ 2) t) ∧ y 1 = 1 / 2 := by
  intro y
  refine ⟨?_, by norm_num [y]⟩
  intro t ht
  have h_ne : 1 + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := h1.inv h_ne
  have h_fn : (fun s : ℝ => 1 + s)⁻¹ = y := by ext s; simp [y]
  rw [h_fn] at h2
  refine h2.congr_deriv ?_
  dsimp [y]
  field_simp

#print axioms bochner_conformal_dissipation_splitting
#print axioms quadratic_dissipation_ode_arrests_blowup
#print axioms witness_quadratic_ode_arrest

end Sintiez.ConformalSelfSimilarArrestBridge