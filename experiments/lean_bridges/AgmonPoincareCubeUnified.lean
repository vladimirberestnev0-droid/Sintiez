import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Sintiez.AgmonPoincareCubeUnified

open MeasureTheory intervalIntegral Set

/-- 1. Direct FTC `L^∞` bound from `L^1` derivative on `[0, L]`:
    If `f(x0) = 0` (`x0 ∈ [0, L]`), then `|f(x)| ≤ ∫_0^L |f'(t)| dt` for all `x ∈ [0, L]`. -/
theorem linfty_le_l1_deriv_from_ftc
    {L x0 x : ℝ} (hL : 0 < L)
    (hx0 : x0 ∈ Icc (0 : ℝ) L) (hx : x ∈ Icc (0 : ℝ) L)
    (f f' : ℝ → ℝ)
    (hf_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume 0 L)
    (hf_zero : f x0 = 0) :
    |f x| ≤ ∫ t in (0 : ℝ)..L, |f' t| := by
  have h_sub : uIcc x0 x ⊆ uIcc 0 L := by
    rw [uIcc_of_le hL.le]
    exact uIcc_subset_Icc hx0 hx
  have h_ftc : (∫ t in x0..x, f' t) = f x - f x0 :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hf_deriv t (h_sub ht)) (hf'_int.mono_set h_sub)
  rw [hf_zero, sub_zero] at h_ftc
  let a := min x0 x
  let b := max x0 x
  have ha0 : 0 ≤ a := le_min hx0.1 hx.1
  have hab : a ≤ b := min_le_max
  have hbL : b ≤ L := max_le hx0.2 hx.2
  have h_abs_sub : |f x| ≤ ∫ t in a..b, |f' t| := by
    dsimp [a, b]
    rw [← h_ftc]
    rcases le_total x0 x with h_le | h_gt
    · rw [min_eq_left h_le, max_eq_right h_le]
      exact intervalIntegral.abs_integral_le_integral_abs h_le
    · rw [min_eq_right h_gt, max_eq_left h_gt, intervalIntegral.integral_symm, abs_neg]
      exact intervalIntegral.abs_integral_le_integral_abs h_gt
  have h_abs_int : IntervalIntegrable (fun t => |f' t|) volume 0 L := hf'_int.abs
  have h_s1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := L)
    (h_abs_int.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le hL.le]; exact Icc_subset_Icc_right (le_trans hab hbL)))
    (h_abs_int.mono_set (by rw [uIcc_of_le (le_trans hab hbL), uIcc_of_le hL.le]; exact Icc_subset_Icc_left ha0))
  have h_s2 := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := L)
    (h_abs_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hL.le]; exact Icc_subset_Icc ha0 hbL))
    (h_abs_int.mono_set (by rw [uIcc_of_le hbL, uIcc_of_le hL.le]; exact Icc_subset_Icc_left (le_trans ha0 hab)))
  have h_nn1 : 0 ≤ ∫ t in (0 : ℝ)..a, |f' t| := intervalIntegral.integral_nonneg ha0 (fun _ _ => abs_nonneg _)
  have h_nn2 : 0 ≤ ∫ t in b..L, |f' t| := intervalIntegral.integral_nonneg hbL (fun _ _ => abs_nonneg _)
  linarith

/-- 2. Pure Gradient L∞ Bound from Agmon + Poincare. -/
theorem agmon_poincare_pure_gradient_linfty_bound
    {L sup_sq l2_f l2_df : ℝ}
    (hdf : 0 ≤ l2_df)
    (h_agmon : sup_sq ≤ 2 * l2_f * l2_df)
    (h_poincare : l2_f ≤ L * l2_df) :
    sup_sq ≤ 2 * L * l2_df ^ 2 := by
  have h1 : 2 * l2_f * l2_df ≤ 2 * (L * l2_df) * l2_df := by
    have h2 : 2 * l2_f ≤ 2 * (L * l2_df) := by linarith
    exact mul_le_mul_of_nonneg_right h2 hdf
  have h2 : 2 * (L * l2_df) * l2_df = 2 * L * l2_df ^ 2 := by ring
  linarith

/-- 3. Non-trivial analytical witness `f(t) = t - 1/2` on `[0, 1]`. -/
theorem witness_ftc_linfty_bound :
    |(1 : ℝ) - 1 / 2| ≤ ∫ _ in (0 : ℝ)..1, |(1 : ℝ)| := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

#print axioms linfty_le_l1_deriv_from_ftc
#print axioms agmon_poincare_pure_gradient_linfty_bound
#print axioms witness_ftc_linfty_bound

end Sintiez.AgmonPoincareCubeUnified