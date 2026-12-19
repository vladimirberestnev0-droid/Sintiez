import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Direction 34: IEEE-754 Float64 CFL Certification <-> Torus Operator Norm & Far-Mode Decay
Constructive bridge linking `Sintiez.Float64Bridge.float64_cfl_step_remains_certified`
with the fractional torus operator exponent bound (`TorusOpNorm.Internal.bound_exponent_le`)
and the pointwise far-mode integrand bound (`CertReduction.Internal.frozen_second_pointwise`).
-/

namespace Sintiez.Float64TorusFarModeBridge

/-- IEEE-754 binary64 machine epsilon `eps = 2^(-52)` (from `Float64RoundingBridge`). -/
noncomputable def ieee754Binary64Eps : ℝ :=
  1 / (2 : ℝ) ^ 52

/-- Core Rounding Safety Lemma (from `Float64RoundingBridge`). -/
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

/-- Mirror of `Breakdown.Periodic.TorusOpNorm.Internal.bound_exponent_le`:
    For fractional dissipation exponent `α > 1` and time scale `0 < τ ≤ 1`,
    `C * τ ^ (-(3 / (4 * α))) * e * z ≤ C * τ ^ (-(3 / 4)) * e * z`. -/
theorem torus_op_bound_exponent_le
    {α C e z τ : ℝ} (hα : 1 < α) (hC : 0 ≤ C) (he : 0 ≤ e) (hz : 0 ≤ z)
    (h0 : 0 < τ) (h1 : τ ≤ 1) :
    C * τ ^ (-(3 / (4 * α))) * e * z ≤ C * τ ^ (-(3 / 4 : ℝ)) * e * z := by
  have hexp : -(3 / (4 * α)) ≥ -(3 / 4 : ℝ) := by
    have hdiv : 3 / (4 * α) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hrpow : τ ^ (-(3 / (4 * α))) ≤ τ ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 hexp
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC) he) hz

/-- Mirror of `Breakdown.CertReduction.Internal.frozen_second_pointwise`:
    Pointwise Young-type decoupling `d * m * b ≤ C^2 * (a^3 + m^6) + b^2` when `d ≤ C * a`. -/
theorem frozen_far_mode_pointwise
    (d m b a C : ℝ) (hd : 0 ≤ d) (hm : 0 ≤ m) (ha : 0 ≤ a) (hda : d ≤ C * a) :
    d * m * b ≤ C ^ 2 * (a ^ 3 + m ^ 6) + b ^ 2 := by
  have h1 : d * m * b ≤ (d * m) ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (2 * (d * m) - b), sq_nonneg b]
  have h2 : d ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ hd hda 2
  have h3 : a ^ 2 * m ^ 2 ≤ a ^ 3 + m ^ 6 := by
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have hk : 0 ≤ (a - m ^ 2) ^ 2 * (2 * a + m ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith [pow_nonneg ha 3, pow_nonneg hm 6]
  have h4 : (d * m) ^ 2 ≤ C ^ 2 * (a ^ 3 + m ^ 6) := by
    calc
      (d * m) ^ 2 = d ^ 2 * m ^ 2 := by ring
      _ ≤ (C * a) ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg m)
      _ = C ^ 2 * (a ^ 2 * m ^ 2) := by ring
      _ ≤ C ^ 2 * (a ^ 3 + m ^ 6) := mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
  linarith

/-- Bridge Theorem 3: Unified Numerical-Analytical Stability Envelope. -/
theorem float64_cfl_preserves_torus_and_farmode_bounds
    (dt_exact dt_fp dt_crit eps_round α C e z d m b a : ℝ)
    (h_dt_pos : 0 < dt_fp)
    (h_dt_exact_nn : 0 ≤ dt_exact)
    (h_crit_pos : 0 < dt_crit)
    (h_crit_le_one : dt_crit ≤ 1)
    (h_eps_nn : 0 ≤ eps_round)
    (h_eps_bound : eps_round ≤ 16 * ieee754Binary64Eps)
    (h_fp_err : dt_fp ≤ (1 + eps_round) * dt_exact)
    (h_safety : dt_exact ≤ (1 - 16 * ieee754Binary64Eps) * dt_crit)
    (hα : 1 < α) (hC : 0 ≤ C) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (ha : 0 ≤ a) (hda : d ≤ C * a) :
    dt_fp ≤ dt_crit ∧
    C * dt_fp ^ (-(3 / (4 * α))) * e * z ≤ C * dt_fp ^ (-(3 / 4 : ℝ)) * e * z ∧
    d * m * b ≤ C ^ 2 * (a ^ 3 + m ^ 6) + b ^ 2 := by
  have h_cert : dt_fp ≤ dt_crit :=
    float64_cfl_step_remains_certified dt_exact dt_fp dt_crit eps_round
      h_dt_exact_nn h_crit_pos h_eps_nn h_eps_bound h_fp_err h_safety
  have h_fp_le_one : dt_fp ≤ 1 := h_cert.trans h_crit_le_one
  refine ⟨h_cert, ?_, ?_⟩
  · exact torus_op_bound_exponent_le hα hC he hz h_dt_pos h_fp_le_one
  · exact frozen_far_mode_pointwise d m b a C hd hm ha hda

theorem witness_float64_torus_farmode_bridge :
    let dt_crit : ℝ := 9504777 / 1000000000
    let dt_exact : ℝ := (1 - 1 / (10 : ℝ) ^ 12) * dt_crit
    let dt_fp : ℝ := (1 + ieee754Binary64Eps) * dt_exact
    dt_fp ≤ dt_crit ∧
    (1 : ℝ) * dt_fp ^ (-(3 / (4 * (5 / 4 : ℝ)))) * 1 * 1 ≤
      (1 : ℝ) * dt_fp ^ (-(3 / 4 : ℝ)) * 1 * 1 ∧
    (1 : ℝ) * 1 * 1 ≤ (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 3 + (1 : ℝ) ^ 6) + (1 : ℝ) ^ 2 := by
  intro dt_crit dt_exact dt_fp
  have h_crit_pos : 0 < dt_crit := by norm_num [dt_crit]
  have h_crit_le_one : dt_crit ≤ 1 := by norm_num [dt_crit]
  have h_eps_pos : 0 < ieee754Binary64Eps := by unfold ieee754Binary64Eps; positivity
  have h_dt_exact_pos : 0 < dt_exact := by
    have : 0 < 1 - 1 / (10 : ℝ) ^ 12 := by norm_num
    exact mul_pos this h_crit_pos
  have h_dt_fp_pos : 0 < dt_fp := mul_pos (by linarith) h_dt_exact_pos
  have h_eps_le : ieee754Binary64Eps ≤ 16 * ieee754Binary64Eps := by linarith
  have h_safe : dt_exact ≤ (1 - 16 * ieee754Binary64Eps) * dt_crit := by
    dsimp only [dt_exact, dt_crit]
    unfold ieee754Binary64Eps
    norm_num
  exact float64_cfl_preserves_torus_and_farmode_bounds
    dt_exact dt_fp dt_crit ieee754Binary64Eps (5 / 4) 1 1 1 1 1 1 1
    h_dt_fp_pos (le_of_lt h_dt_exact_pos) h_crit_pos h_crit_le_one
    (le_of_lt h_eps_pos) h_eps_le (le_refl _) h_safe
    (by norm_num) zero_le_one zero_le_one zero_le_one
    zero_le_one zero_le_one zero_le_one (by norm_num)

#print axioms torus_op_bound_exponent_le
#print axioms frozen_far_mode_pointwise
#print axioms float64_cfl_preserves_torus_and_farmode_bounds
#print axioms witness_float64_torus_farmode_bridge

end Sintiez.Float64TorusFarModeBridge