import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bridge 21 (`ConformalTripleHolderBridge.lean` — Closing `h_holder_3` via `ENNReal.lintegral_mul_le_Lp_mul_Lq`):
Proves the 3-factor Hölder inequality (`1/2 + 1/6 + 1/3 = 1`) in `ℝ≥0∞` (`∫⁻`) directly from
`MeasureTheory.ENNReal.lintegral_mul_le_Lp_mul_Lq`:
1. `lintegral_holder_l2_l2`: Cauchy-Schwarz (`p = 2, q = 2`) for `f₁` and `f₂ * f₃`.
2. `lintegral_holder_l6_l3_on_squares`: Hölder (`p = 3, q = 3/2`) on `(f₂ * f₃)² = f₂² * f₃²`,
   yielding `(∫⁻ x, (f₂ x * f₃ x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ (∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) * (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)`.
3. `derive_triple_lintegral_holder_2_6_3`: complete 3-factor Hölder inequality closing `h_holder_3`:
   `∫⁻ x, f₁ x * f₂ x * f₃ x ∂μ ≤ (∫⁻ x, f₁ x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) * (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)`.
-/

namespace Sintiez.ConformalTripleHolderBridge

open MeasureTheory ENNReal

/-- 1. Cauchy-Schwarz (`p = 2, q = 2`) in `ℝ≥0∞` via `ENNReal.lintegral_mul_le_Lp_mul_Lq`. -/
theorem lintegral_holder_l2_l2
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg

/-- 2. Hölder (`p = 3, q = 3/2`, `1/3 + 2/3 = 1`) applied to squares `(f₂ * f₃)² = f₂² * f₃²`,
    followed by taking the `1/2` power. -/
theorem lintegral_holder_l6_l3_on_squares
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₂ f₃ : α → ℝ≥0∞) (hf₂ : AEMeasurable f₂ μ) (hf₃ : AEMeasurable f₃ μ) :
    (∫⁻ x, (f₂ x * f₃ x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) * (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hm₂ : AEMeasurable (fun x => f₂ x ^ (2 : ℝ)) μ := hf₂.pow_const 2
  have hm₃ : AEMeasurable (fun x => f₃ x ^ (2 : ℝ)) μ := hf₃.pow_const 2
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hm₂ hm₃
  have h_lhs : (fun x => (f₂ x ^ (2 : ℝ)) * (f₃ x ^ (2 : ℝ))) = (fun x => (f₂ x * f₃ x) ^ (2 : ℝ)) := by
    funext x
    exact (ENNReal.mul_rpow_of_nonneg (f₂ x) (f₃ x) (by norm_num)).symm
  have h_rhs2 : (fun x => (f₂ x ^ (2 : ℝ)) ^ (3 : ℝ)) = (fun x => f₂ x ^ (6 : ℝ)) := by
    funext x
    rw [← ENNReal.rpow_mul]
    norm_num
  have h_rhs3 : (fun x => (f₃ x ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) = (fun x => f₃ x ^ (3 : ℝ)) := by
    funext x
    rw [← ENNReal.rpow_mul]
    norm_num
  have h_exp : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  simp only [Pi.mul_apply, h_lhs, h_rhs2, h_rhs3, h_exp] at h
  have h_pow12 : (∫⁻ x, (f₂ x * f₃ x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ((∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 3 : ℝ) * (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h_pow12
  have h_e1 : (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 := by norm_num
  have h_e2 : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
  rwa [h_e1, h_e2] at h_pow12

/-- 3. Complete 3-factor Hölder inequality (`1/2 + 1/6 + 1/3 = 1`) closing `h_holder_3`:
    `∫⁻ x, f₁ x * f₂ x * f₃ x ∂μ ≤ ‖f₁‖₂ * ‖f₂‖₆ * ‖f₃‖₃`. -/
theorem derive_triple_lintegral_holder_2_6_3
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₁ f₂ f₃ : α → ℝ≥0∞)
    (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ μ) (hf₃ : AEMeasurable f₃ μ) :
    (∫⁻ x, f₁ x * f₂ x * f₃ x ∂μ) ≤
      (∫⁻ x, f₁ x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) *
      (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
  have h1 := lintegral_holder_l2_l2 μ f₁ (fun x => f₂ x * f₃ x) hf₁ (hf₂.mul hf₃)
  have h2 := lintegral_holder_l6_l3_on_squares μ f₂ f₃ hf₂ hf₃
  have h_assoc_int : (∫⁻ x, f₁ x * f₂ x * f₃ x ∂μ) = ∫⁻ x, f₁ x * (f₂ x * f₃ x) ∂μ := by
    congr 1
    funext x
    ring
  rw [h_assoc_int]
  calc
    (∫⁻ x, f₁ x * (f₂ x * f₃ x) ∂μ)
      ≤ (∫⁻ x, f₁ x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, (f₂ x * f₃ x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := h1
    _ ≤ (∫⁻ x, f₁ x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) * (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_right h2 _
    _ = (∫⁻ x, f₁ x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, f₂ x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) *
        (∫⁻ x, f₃ x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by ring

#print axioms lintegral_holder_l2_l2
#print axioms lintegral_holder_l6_l3_on_squares
#print axioms derive_triple_lintegral_holder_2_6_3

end Sintiez.ConformalTripleHolderBridge