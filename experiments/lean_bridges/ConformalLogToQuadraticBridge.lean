import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bridge 30 (`ConformalLogToQuadraticBridge.lean` — Closing Log/Quadratic Gap, Analogue ω₀ & Kerr Spin):
Resolves the final referee review points in Lean 4:
1. `log_factor_ge_quadratic_ln2`: proves `1 + (κ_log * Real.log 2) * w² ≤ 1 + κ_log * w² * Real.log (1 + w² / ω₀²)`
   whenever `|w| ≥ ω₀ > 0`, closing the `1 / ln 2 ≈ 1.44` coefficient bridge (`κ_quad := κ_log * ln 2`).
2. `analogue_superfluid_consistent_activation`: proves that co-scaling `κ_eff = c_0 * ξ_coh²` and
   `ω₀_eff = c_s / ξ_coh` activates the logarithmic barrier inside a quantum vortex core (`|w| ≥ c_s / ξ_coh`)
   with full strength `1 + (c_0 * Real.log 2) * ξ_coh² * w²`.
3. `kerr_spin_horizon_factor_ge_one`: proves that for Kerr spin parameter `0 ≤ χ < 1`,
   the horizon factor `2 / (1 + √(1 - χ²))` satisfies `1 ≤ 2 / (1 + √(1 - χ²))`,
   capturing leading-order spin amplification of echo travel time.
-/

namespace Sintiez.ConformalLogToQuadraticBridge

/-- 1. Exact Log-to-Quadratic bridge (`κ_quad = κ_log * ln 2`):
    for `κ_log ≥ 0`, `ω₀ > 0`, and `|w| ≥ ω₀`, the logarithmic conformal factor dominates
    the quadratic form with exact coupling `κ_quad = κ_log * Real.log 2`. -/
theorem log_factor_ge_quadratic_ln2
    (kappa_log omega0 w : ℝ)
    (hkap : 0 ≤ kappa_log) (hw0 : 0 < omega0) (h_regime : omega0 ≤ |w|) :
    1 + (kappa_log * Real.log 2) * w ^ 2 ≤
      1 + kappa_log * w ^ 2 * Real.log (1 + w ^ 2 / omega0 ^ 2) := by
  have hw0_sq : omega0 ^ 2 ≤ w ^ 2 := by
    have h1 : |omega0| ≤ |w| := by rwa [abs_of_pos hw0]
    exact sq_le_sq.mpr h1
  have h_ratio : 1 ≤ w ^ 2 / omega0 ^ 2 := (one_le_div (sq_pos_of_pos hw0)).mpr hw0_sq
  have h_log : Real.log 2 ≤ Real.log (1 + w ^ 2 / omega0 ^ 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h_pref : 0 ≤ kappa_log * w ^ 2 := mul_nonneg hkap (sq_nonneg w)
  have h_mul : (kappa_log * w ^ 2) * Real.log 2 ≤
      (kappa_log * w ^ 2) * Real.log (1 + w ^ 2 / omega0 ^ 2) :=
    mul_le_mul_of_nonneg_left h_log h_pref
  linarith [show (kappa_log * Real.log 2) * w ^ 2 = (kappa_log * w ^ 2) * Real.log 2 by ring]

/-- 2. Co-scaled analogue gravity activation in superfluid He-4 / BEC:
    with `κ_eff = c_0 * ξ_coh²` and `ω₀_eff = c_s / ξ_coh`, inside a vortex core `|w| ≥ c_s / ξ_coh`
    the logarithmic term does NOT suffer `10⁻⁷⁰` suppression and exceeds `1 + (c_0 * ln 2) * ξ_coh² * w²`. -/
theorem analogue_superfluid_consistent_activation
    (c_0 c_s xi_coh w : ℝ)
    (hc0 : 0 ≤ c_0) (hcs : 0 < c_s) (hxi : 0 < xi_coh)
    (h_core : c_s / xi_coh ≤ |w|) :
    1 + (c_0 * Real.log 2) * xi_coh ^ 2 * w ^ 2 ≤
      1 + (c_0 * xi_coh ^ 2) * w ^ 2 * Real.log (1 + w ^ 2 / (c_s / xi_coh) ^ 2) := by
  have h_kap_nn : 0 ≤ c_0 * xi_coh ^ 2 := by positivity
  have h_w0_pos : 0 < c_s / xi_coh := div_pos hcs hxi
  have h_base := log_factor_ge_quadratic_ln2 (c_0 * xi_coh ^ 2) (c_s / xi_coh) w h_kap_nn h_w0_pos h_core
  linarith [show (c_0 * Real.log 2) * xi_coh ^ 2 * w ^ 2 = ((c_0 * xi_coh ^ 2) * Real.log 2) * w ^ 2 by ring]

/-- 3. Kerr spin horizon factor `2 / (1 + √(1 - χ²)) ≥ 1` for dimensionless spin `0 ≤ χ < 1`. -/
theorem kerr_spin_horizon_factor_ge_one
    (chi : ℝ) (hchi_nn : 0 ≤ chi) (hchi_lt1 : chi < 1) :
    1 ≤ 2 / (1 + Real.sqrt (1 - chi ^ 2)) := by
  have h_chi_sq_nn : 0 ≤ chi ^ 2 := sq_nonneg chi
  have h_chi_sq_lt1 : chi ^ 2 < 1 := by nlinarith
  have h_le_one : 1 - chi ^ 2 ≤ 1 := by linarith
  have h_sqrt_le1 : Real.sqrt (1 - chi ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - chi ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_le_one
      _ = 1 := Real.sqrt_one
  have h_denom_pos : 0 < 1 + Real.sqrt (1 - chi ^ 2) := by positivity
  rw [one_le_div h_denom_pos]
  linarith

#print axioms log_factor_ge_quadratic_ln2
#print axioms analogue_superfluid_consistent_activation
#print axioms kerr_spin_horizon_factor_ge_one

end Sintiez.ConformalLogToQuadraticBridge