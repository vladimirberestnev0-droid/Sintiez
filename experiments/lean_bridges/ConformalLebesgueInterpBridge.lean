import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum

/-!
# Bridge 23 (`ConformalLebesgueInterpBridge.lean` — Closing `h_interp_2_6` via `ENNReal.lintegral_mul_le_Lp_mul_Lq`):
Proves the exact Lebesgue `L²-L⁶` interpolation inequality (`1/3 = (1/2)/2 + (1/2)/6`)
used as `h_interp_2_6` in Bridges #20 and #22:
  `(∫⁻ x, f x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) ≤
    ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
    ((∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ)`
by splitting `f ^ 3 = f ^ (3/2) * f ^ (3/2)` and applying `ENNReal.lintegral_mul_le_Lp_mul_Lq`
with conjugate exponents `p = 4/3, q = 4` (`3/4 + 1/4 = 1`).
-/

namespace Sintiez.ConformalLebesgueInterpBridge

open MeasureTheory ENNReal

/-- 1. Integral `L³` bound via `p = 4/3, q = 4` Hölder on `f^(3/2) * f^(3/2)`:
    `∫⁻ x, f x ^ (3 : ℝ) ∂μ ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (3 / 4 : ℝ) * (∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 4 : ℝ)`. -/
theorem lintegral_rpow3_le_rpow2_rpow6
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ^ (3 : ℝ) ∂μ) ≤
      (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (3 / 4 : ℝ) * (∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hm32 : AEMeasurable (fun x => f x ^ (3 / 2 : ℝ)) μ := hf.pow_const (3 / 2)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hm32 hm32
  have h_lhs : (fun x => (f x ^ (3 / 2 : ℝ)) * (f x ^ (3 / 2 : ℝ))) = (fun x => f x ^ (3 : ℝ)) := by
    funext x
    have h1 : f x ^ (3 / 2 : ℝ) = (f x ^ (1 / 2 : ℝ)) ^ (3 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h_rhs1 : (fun x => (f x ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) = (fun x => f x ^ (2 : ℝ)) := by
    funext x
    rw [← ENNReal.rpow_mul]
    norm_num
  have h_rhs2 : (fun x => (f x ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) = (fun x => f x ^ (6 : ℝ)) := by
    funext x
    rw [← ENNReal.rpow_mul]
    norm_num
  have h_exp1 : (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 := by norm_num
  simp only [Pi.mul_apply, h_lhs, h_rhs1, h_rhs2, h_exp1] at h
  exact h

/-- 2. Exact `L²-L⁶` Lebesgue interpolation closing `h_interp_2_6`:
    `‖f‖₃ ≤ ‖f‖₂^(1/2) * ‖f‖₆^(1/2)`. -/
theorem derive_lebesgue_l3_interp_from_l2_l6
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) ≤
      ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      ((∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h_int := lintegral_rpow3_le_rpow2_rpow6 μ f hf
  have h_pow13 : (∫⁻ x, f x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) ≤
      ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (3 / 4 : ℝ) * (∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
    ENNReal.rpow_le_rpow h_int (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h_pow13
  have h_e1 : (3 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 4 := by norm_num
  have h_e2 : (1 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 12 := by norm_num
  rw [h_e1, h_e2] at h_pow13
  have h_rhs1 : ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h_rhs2 : ((∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) =
      (∫⁻ x, f x ^ (6 : ℝ) ∂μ) ^ (1 / 12 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [h_rhs1, h_rhs2]
  exact h_pow13

#print axioms lintegral_rpow3_le_rpow2_rpow6
#print axioms derive_lebesgue_l3_interp_from_l2_l6

end Sintiez.ConformalLebesgueInterpBridge