import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bridge 28 (`ConformalFalsifiabilityThresholdsBridge.lean` — Falsifiable Observational Thresholds):
Formalizes the exact quantitative falsifiability criteria across the 3 experimental regimes
from `falsifiable_predictions_3regimes.json`:
1. `et_stack_detection_sample_size`: proves that for per-event Einstein Telescope Bayes factor
   increment `delta_lnB > 0`, stacking `N` events exceeds threshold `B_thresh > 0`
   whenever `N > B_thresh / delta_lnB` (for exact Rice `delta_lnB = 0.0695` and `B_thresh = 5`, `N ≥ 72`).
2. `bns_low_mass_reflection_enhancement`: proves `alpha_eff(M_BNS) > alpha_eff(M_BBH)`
   whenever `0 < M_BNS < M_BBH`, showing why BNS remnants (`~2.74 M_sun`) avoid complete
   horizon damping.
3. `dns_uv_tail_suppression_bound` & `dns_inertial_range_deviation_bound`: proves that the conformal
   dissipation factor `1 / (1 + κ * (k / k_d)^4)` suppresses the UV tail (`k ≥ k_d`) to `≤ 1 / (1 + κ)`
   while keeping inertial-range deviation (`0 ≤ k ≤ eps * k_d`) bounded by `κ * eps^4`.
-/

namespace Sintiez.ConformalFalsifiabilityThresholdsBridge

/-- 1. Einstein Telescope / Cosmic Explorer stacking sample-size threshold:
    if each BBH event contributes `delta_lnB > 0` to `ln B_10`, then `N` stacked events
    exceed `B_thresh` whenever `B_thresh / delta_lnB < N`. -/
theorem et_stack_detection_sample_size
    (N delta_lnB B_thresh : ℝ)
    (h_delta : delta_lnB > 0)
    (hN_thresh : B_thresh / delta_lnB < N) :
    B_thresh < N * delta_lnB := by
  rw [div_lt_iff₀ h_delta] at hN_thresh
  exact hN_thresh

/-- 2. BNS vs. BBH mass-scaling enhancement of horizon reflection `α_eff(M) = α₀ * (M₀ / M)`:
    for `α₀ > 0`, `M₀ > 0`, and `0 < M_BNS < M_BBH`, BNS systems retain strictly stronger
    un-damped reflection amplitude than heavy BBH mergers. -/
theorem bns_low_mass_reflection_enhancement
    (alpha0 M0 M_BNS M_BBH : ℝ)
    (ha0 : alpha0 > 0) (hM0 : M0 > 0)
    (hBNS_pos : M_BNS > 0) (h_mass_lt : M_BNS < M_BBH) :
    alpha0 * (M0 / M_BBH) < alpha0 * (M0 / M_BNS) := by
  have h_div : M0 / M_BBH < M0 / M_BNS :=
    div_lt_div_of_pos_left hM0 hBNS_pos h_mass_lt
  exact mul_lt_mul_of_pos_left h_div ha0

/-- 3a. 3D DNS scale-separation bound for conformal UV tail suppression:
    `1 / (1 + κ * (k / k_d)^4)` is bounded above by `1 / (1 + κ)` for `k ≥ k_d`. -/
theorem dns_uv_tail_suppression_bound
    (kappa k k_d : ℝ)
    (hkap : kappa > 0) (hkd : k_d > 0) (hk_uv : k_d ≤ k) :
    1 / (1 + kappa * (k / k_d) ^ 4) ≤ 1 / (1 + kappa) := by
  have h_ratio_ge1 : 1 ≤ k / k_d := (one_le_div hkd).mpr hk_uv
  have h_pow_ge1 : 1 ≤ (k / k_d) ^ 4 := one_le_pow₀ h_ratio_ge1
  have h_denom_le : 1 + kappa ≤ 1 + kappa * (k / k_d) ^ 4 := by nlinarith
  have h_pos1 : 0 < 1 + kappa := by linarith
  exact one_div_le_one_div_of_le h_pos1 h_denom_le

/-- 3b. 3D DNS inertial-range preservation bound:
    for `0 ≤ k ≤ eps * k_d`, the relative deviation `1 - 1 / (1 + κ * (k / k_d)^4)`
    from classical Kolmogorov dissipation is bounded above by `κ * eps^4`. -/
theorem dns_inertial_range_deviation_bound
    (kappa k k_d eps : ℝ)
    (hkap : 0 ≤ kappa) (hk : 0 ≤ k) (hkd : 0 < k_d) (_heps : 0 ≤ eps)
    (hk_inert : k ≤ eps * k_d) :
    1 - 1 / (1 + kappa * (k / k_d) ^ 4) ≤ kappa * eps ^ 4 := by
  have h_ratio_nn : 0 ≤ k / k_d := div_nonneg hk (le_of_lt hkd)
  have h_ratio_le : k / k_d ≤ eps := (div_le_iff₀ hkd).mpr hk_inert
  have h_pow_le : (k / k_d) ^ 4 ≤ eps ^ 4 := pow_le_pow_left₀ h_ratio_nn h_ratio_le 4
  have h_term_le : kappa * (k / k_d) ^ 4 ≤ kappa * eps ^ 4 :=
    mul_le_mul_of_nonneg_left h_pow_le hkap
  set x : ℝ := kappa * (k / k_d) ^ 4
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have h_denom_pos : 0 < 1 + x := by linarith
  have h_id : 1 - 1 / (1 + x) = x / (1 + x) := by
    field_simp
    ring
  have h_div_le : x / (1 + x) ≤ x := div_le_self hx_nn (by linarith)
  linarith

#print axioms et_stack_detection_sample_size
#print axioms bns_low_mass_reflection_enhancement
#print axioms dns_uv_tail_suppression_bound
#print axioms dns_inertial_range_deviation_bound

end Sintiez.ConformalFalsifiabilityThresholdsBridge