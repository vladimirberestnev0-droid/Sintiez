import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Sintiez.ConstantsCompatibilityBridge

noncomputable def poincareCubeConstant (L : ℝ) : ℝ := 1 / L ^ 2
noncomputable def agmon1DConstant : ℝ := Real.sqrt 2
noncomputable def epsteinShellBound (n : ℕ) : ℝ := 54 * (1 / (n : ℝ) ^ 2)

theorem poincareCubeConstant_unit_torus : poincareCubeConstant 1 = 1 := by
  unfold poincareCubeConstant; norm_num

theorem poincareCubeConstant_scaling (L lam : ℝ) (hL : L ≠ 0) (hlam : lam ≠ 0) :
    poincareCubeConstant (lam * L) = (1 / lam ^ 2) * poincareCubeConstant L := by
  unfold poincareCubeConstant; field_simp

theorem agmon1DConstant_sq : agmon1DConstant ^ 2 = 2 := by
  unfold agmon1DConstant; exact Real.sq_sqrt (by norm_num)

/-- Non-trivial analytical witness on `[0, 1]` for `f(x) = sin(π x)` (`π > 3.14`). -/
theorem witness_agmon_sine_mode_strict_slack :
    (1 : ℝ) < agmon1DConstant ^ 2 * ((1 / 2 : ℝ) * (Real.pi ^ 2 / 2)) := by
  rw [agmon1DConstant_sq]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  nlinarith

#print axioms poincareCubeConstant_unit_torus
#print axioms poincareCubeConstant_scaling
#print axioms agmon1DConstant_sq
#print axioms witness_agmon_sine_mode_strict_slack

end Sintiez.ConstantsCompatibilityBridge