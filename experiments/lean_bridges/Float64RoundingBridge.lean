import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Direction 20: IEEE-754 float64 Rounding Margin Verification
Proves that if an exact real time-step `dt_exact` satisfies `dt_exact <= (1 - margin) * dt_crit`
with rounding margin `margin >= 16 * 2^(-52)` (16 ULPs in IEEE-754 binary64), then the
floating-point computed time-step `dt_fp <= (1 + eps_round) * dt_exact` strictly remains
within the certified Lean 4 stability bound `dt_fp <= dt_crit`.
-/

namespace Sintiez.Float64Bridge

/-- IEEE-754 binary64 machine epsilon `eps = 2^(-52)`. -/
noncomputable def ieee754Binary64Eps : ℝ :=
  1 / (2 : ℝ) ^ 52

/-- 1. Core Rounding Safety Theorem: A `16 * eps` safety margin absorbs IEEE-754 rounding errors
    while keeping `dt_fp <= dt_crit`. -/
theorem float64_cfl_step_remains_certified
    (dt_exact dt_fp dt_crit eps_round : ℝ)
    (h_dt_nonneg : 0 ≤ dt_exact)
    (h_crit_pos : 0 < dt_crit)
    (h_eps_nonneg : 0 ≤ eps_round)
    (h_eps_bound : eps_round ≤ 16 * ieee754Binary64Eps)
    (h_fp_err : dt_fp ≤ (1 + eps_round) * dt_exact)
    (h_safety_margin : dt_exact ≤ (1 - 16 * ieee754Binary64Eps) * dt_crit) :
    dt_fp ≤ dt_crit := by
  have h_eps_small : 16 * ieee754Binary64Eps < 1 := by
    unfold ieee754Binary64Eps
    norm_num
  have h1 : (1 + eps_round) * dt_exact ≤ (1 + 16 * ieee754Binary64Eps) * dt_exact :=
    mul_le_mul_of_nonneg_right (by linarith) h_dt_nonneg
  have h2 : (1 + 16 * ieee754Binary64Eps) * dt_exact ≤
      (1 + 16 * ieee754Binary64Eps) * ((1 - 16 * ieee754Binary64Eps) * dt_crit) :=
    mul_le_mul_of_nonneg_left h_safety_margin (by linarith)
  have h_sq : (1 + 16 * ieee754Binary64Eps) * ((1 - 16 * ieee754Binary64Eps) * dt_crit) =
      (1 - (16 * ieee754Binary64Eps) ^ 2) * dt_crit := by
    ring
  have h_le_one : (1 - (16 * ieee754Binary64Eps) ^ 2) * dt_crit ≤ 1 * dt_crit := by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt h_crit_pos)
    nlinarith [sq_nonneg (16 * ieee754Binary64Eps)]
  linarith

/-- 2. Non-trivial numerical witness for `NS_DT_CERTIFIED = 9.504777e-3` s:
    with a `10^-12` relative safety factor (`dt_exact = (1 - 10^-12) * dt_crit`),
    the `16 * 2^-52` rounding margin is satisfied with > 100x headroom. -/
theorem witness_certified_dt_float64_safe :
    let dt_crit : ℝ := 9504777 / 1000000000
    let dt_exact : ℝ := (1 - 1 / (10 : ℝ) ^ 12) * dt_crit
    dt_exact ≤ (1 - 16 * ieee754Binary64Eps) * dt_crit := by
  dsimp only
  unfold ieee754Binary64Eps
  norm_num

#print axioms float64_cfl_step_remains_certified
#print axioms witness_certified_dt_float64_safe

end Sintiez.Float64Bridge
