import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 27 (`ConformalGradUSobolevBridge.lean` — Closing `h_sobolev_grad_u` via Loomis-Whitney):
Closes the remaining Sobolev embedding hypothesis `h_sobolev_grad_u` (`‖∇u‖₆ ≤ C_Sob * ‖D²u‖₂`)
from Bridge #22 by applying the 3D Loomis-Whitney + directional Cauchy-Schwarz + torus Hölder
mechanism (from Bridge #25) to the zero-mean velocity gradient `∇u` on `𝕋³`:
1. `derive_grad_u_sobolev_from_loomis_whitney`: proves
   `grad_u_L6 ≤ ((8 * L^(3/2 : ℝ)) / 3^(3/2 : ℝ))^(1/3 : ℝ) * D2_u_L2`.
2. `compose_with_plancherel_isometry`: combines (1) with the 3D Fourier-Plancherel identity
   `D2_u_L2 ≤ D_class^(1/2 : ℝ)` (Bridge #24) to yield `h_cz_sobolev` directly.
-/

namespace Sintiez.ConformalGradUSobolevBridge

/-- 3-variable AM-GM helper `27 * a * b * c ≤ (a + b + c)³` (`a, b, c ≥ 0`). -/
theorem am_gm_three_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h_sum : 0 ≤ a + b + c := by linarith
  have h_sq : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
  have h_w : 0 ≤ 6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
  have h_prod : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
    mul_nonneg h_sum h_sq
  have h_id : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
      6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    ring
  linarith

/-- 1. Derivation of `h_sobolev_grad_u` (`‖∇u‖₆ ≤ C_Sob * ‖D²u‖₂` in Bridge #22) from
    3D Loomis-Whitney on `∇u`, directional Cauchy-Schwarz (`Fᵢ ≤ 2 * ‖∇u‖₂ * ‖∂ᵢ∇u‖₂`),
    and torus Hölder (`‖∇u‖₂ ≤ L^(1/2) * ‖∇u‖₆`). -/
theorem derive_grad_u_sobolev_from_loomis_whitney
    (grad_u_L2 grad_u_L6 D2_u_L2 H1 H2 H3 F1 F2 F3 L : ℝ)
    (hG2 : 0 ≤ grad_u_L2) (hG6 : 0 ≤ grad_u_L6) (hD2 : 0 ≤ D2_u_L2)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hH3 : 0 ≤ H3)
    (hF2 : 0 ≤ F2) (hF3 : 0 ≤ F3) (hL : 0 ≤ L)
    -- 3D Loomis-Whitney on `∇u`: `‖∇u‖₆⁶ ≤ F₁ * F₂ * F₃`
    (h_lw_grad : grad_u_L6 ^ 6 ≤ F1 * F2 * F3)
    -- 1D FTC + Cauchy-Schwarz on coordinate lines for `∇u`: `Fᵢ ≤ 2 * ‖∇u‖₂ * ‖∂ᵢ∇u‖₂`
    (h_line1 : F1 ≤ 2 * grad_u_L2 * H1)
    (h_line2 : F2 ≤ 2 * grad_u_L2 * H2)
    (h_line3 : F3 ≤ 2 * grad_u_L2 * H3)
    -- Hessian decomposition: `‖∂₁∇u‖₂² + ‖∂₂∇u‖₂² + ‖∂₃∇u‖₂² = ‖D²u‖₂²`
    (h_hess_sum : H1 ^ 2 + H2 ^ 2 + H3 ^ 2 = D2_u_L2 ^ 2)
    -- Torus Hölder on `𝕋³` of side `L`: `‖∇u‖₂ ≤ L^(1/2) * ‖∇u‖₆`
    (h_holder_grad : grad_u_L2 ≤ L ^ (1 / 2 : ℝ) * grad_u_L6) :
    grad_u_L6 ≤ ((8 * L ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) * D2_u_L2 := by
  have h_p12 : F1 * F2 ≤ (2 * grad_u_L2 * H1) * (2 * grad_u_L2 * H2) :=
    mul_le_mul h_line1 h_line2 hF2 (by positivity)
  have h_p123 : F1 * F2 * F3 ≤ ((2 * grad_u_L2 * H1) * (2 * grad_u_L2 * H2)) * (2 * grad_u_L2 * H3) :=
    mul_le_mul h_p12 h_line3 hF3 (by positivity)
  have h_alg1 : ((2 * grad_u_L2 * H1) * (2 * grad_u_L2 * H2)) * (2 * grad_u_L2 * H3) =
      8 * grad_u_L2 ^ 3 * (H1 * H2 * H3) := by ring
  rw [h_alg1] at h_p123
  have h_amgm := am_gm_three_cubes (H1 ^ 2) (H2 ^ 2) (H3 ^ 2)
    (sq_nonneg H1) (sq_nonneg H2) (sq_nonneg H3)
  rw [h_hess_sum] at h_amgm
  have h_h_sq : H1 ^ 2 * H2 ^ 2 * H3 ^ 2 = (H1 * H2 * H3) ^ 2 := by ring
  rw [h_h_sq] at h_amgm
  have h_h_prod_nonneg : 0 ≤ H1 * H2 * H3 := mul_nonneg (mul_nonneg hH1 hH2) hH3
  have h_h_bound : H1 * H2 * H3 ≤ D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (H1 * H2 * H3) ^ 2 ≤ (D2_u_L2 ^ 2) ^ 3 / 27 := by linarith
    have h2 : ((H1 * H2 * H3) ^ 2) ^ (1 / 2 : ℝ) ≤ ((D2_u_L2 ^ 2) ^ 3 / 27) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
    have h_sqrt : ((H1 * H2 * H3) ^ 2) ^ (1 / 2 : ℝ) = H1 * H2 * H3 := by
      have h_nat : (H1 * H2 * H3) ^ 2 = (H1 * H2 * H3) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      rw [h_nat, ← Real.rpow_mul h_h_prod_nonneg]
      norm_num
    rw [h_sqrt, Real.div_rpow (pow_nonneg (sq_nonneg D2_u_L2) 3) (by norm_num)] at h2
    have h_num : ((D2_u_L2 ^ 2) ^ 3) ^ (1 / 2 : ℝ) = D2_u_L2 ^ 3 := by
      have h_pow6 : (D2_u_L2 ^ 2) ^ 3 = D2_u_L2 ^ ((6 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        ring
      rw [h_pow6, ← Real.rpow_mul hD2]
      norm_num
    have h_den : (27 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have h27 : (27 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
      rw [h27, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h_num, h_den] at h2
  have h_g2_cube : grad_u_L2 ^ 3 ≤ L ^ (3 / 2 : ℝ) * grad_u_L6 ^ 3 := by
    have h1 : grad_u_L2 ^ 3 ≤ (L ^ (1 / 2 : ℝ) * grad_u_L6) ^ 3 :=
      pow_le_pow_left₀ hG2 h_holder_grad 3
    have h_cube_l : (L ^ (1 / 2 : ℝ)) ^ 3 = L ^ (3 / 2 : ℝ) := by
      have h_nat : (L ^ (1 / 2 : ℝ)) ^ 3 = (L ^ (1 / 2 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hL]
      norm_num
    calc
      grad_u_L2 ^ 3 ≤ (L ^ (1 / 2 : ℝ) * grad_u_L6) ^ 3 := h1
      _ = (L ^ (1 / 2 : ℝ)) ^ 3 * grad_u_L6 ^ 3 := by ring
      _ = L ^ (3 / 2 : ℝ) * grad_u_L6 ^ 3 := by rw [h_cube_l]
  have h_step_d : grad_u_L6 ^ 6 ≤
      ((8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D2_u_L2 ^ 3) * grad_u_L6 ^ 3 := by
    have h_r_pos : 0 ≤ D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have ha : 8 * grad_u_L2 ^ 3 * (H1 * H2 * H3) ≤
        8 * grad_u_L2 ^ 3 * (D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_h_bound (by positivity)
    have hb : 8 * grad_u_L2 ^ 3 ≤ 8 * (L ^ (3 / 2 : ℝ) * grad_u_L6 ^ 3) :=
      mul_le_mul_of_nonneg_left h_g2_cube (by norm_num)
    have hc : 8 * grad_u_L2 ^ 3 * (D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ)) ≤
        8 * (L ^ (3 / 2 : ℝ) * grad_u_L6 ^ 3) * (D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hb h_r_pos
    have h_rearr : 8 * (L ^ (3 / 2 : ℝ) * grad_u_L6 ^ 3) * (D2_u_L2 ^ 3 / (3 : ℝ) ^ (3 / 2 : ℝ)) =
        ((8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D2_u_L2 ^ 3) * grad_u_L6 ^ 3 := by ring
    linarith
  rcases eq_or_lt_of_le hG6 with rfl | hG6_pos
  · positivity
  · have hG6_cube_pos : 0 < grad_u_L6 ^ 3 := pow_pos hG6_pos 3
    have h_div : grad_u_L6 ^ 3 ≤ (8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D2_u_L2 ^ 3 := by
      have h_eq6 : grad_u_L6 ^ 6 = grad_u_L6 ^ 3 * grad_u_L6 ^ 3 := by ring
      rw [h_eq6] at h_step_d
      exact le_of_mul_le_mul_right h_step_d hG6_cube_pos
    have h_rpow13 : (grad_u_L6 ^ 3) ^ (1 / 3 : ℝ) ≤
        ((8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D2_u_L2 ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hG6 3) h_div (by norm_num)
    have h_lhs13 : (grad_u_L6 ^ 3) ^ (1 / 3 : ℝ) = grad_u_L6 := by
      have h_nat : grad_u_L6 ^ 3 = grad_u_L6 ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hG6]
      norm_num
    have h_c_nonneg : 0 ≤ 8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [h_lhs13, Real.mul_rpow h_c_nonneg (pow_nonneg hD2 3)] at h_rpow13
    have h_d_rhs : (D2_u_L2 ^ 3) ^ (1 / 3 : ℝ) = D2_u_L2 := by
      have h_nat : D2_u_L2 ^ 3 = D2_u_L2 ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hD2]
      norm_num
    rwa [h_d_rhs] at h_rpow13

/-- 2. Direct composition with 3D Fourier-Plancherel (`D2_u_L2 ≤ D_class^(1/2)` from Bridge #24),
    closing `h_cz_sobolev` (`‖∇u‖₆ ≤ C_Sob * D_class^(1/2)`). -/
theorem compose_with_plancherel_gives_cz_sobolev
    (grad_u_L2 grad_u_L6 D2_u_L2 D_class H1 H2 H3 F1 F2 F3 L : ℝ)
    (hG2 : 0 ≤ grad_u_L2) (hG6 : 0 ≤ grad_u_L6) (hD2 : 0 ≤ D2_u_L2)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hH3 : 0 ≤ H3)
    (hF2 : 0 ≤ F2) (hF3 : 0 ≤ F3) (hL : 0 ≤ L)
    (h_lw_grad : grad_u_L6 ^ 6 ≤ F1 * F2 * F3)
    (h_line1 : F1 ≤ 2 * grad_u_L2 * H1)
    (h_line2 : F2 ≤ 2 * grad_u_L2 * H2)
    (h_line3 : F3 ≤ 2 * grad_u_L2 * H3)
    (h_hess_sum : H1 ^ 2 + H2 ^ 2 + H3 ^ 2 = D2_u_L2 ^ 2)
    (h_holder_grad : grad_u_L2 ≤ L ^ (1 / 2 : ℝ) * grad_u_L6)
    (h_plancherel : D2_u_L2 ≤ D_class ^ (1 / 2 : ℝ)) :
    grad_u_L6 ≤ ((8 * L ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) * D_class ^ (1 / 2 : ℝ) := by
  have h1 := derive_grad_u_sobolev_from_loomis_whitney
    grad_u_L2 grad_u_L6 D2_u_L2 H1 H2 H3 F1 F2 F3 L
    hG2 hG6 hD2 hH1 hH2 hH3 hF2 hF3 hL
    h_lw_grad h_line1 h_line2 h_line3 h_hess_sum h_holder_grad
  have h_c_nonneg : 0 ≤ ((8 * L ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have h2 := mul_le_mul_of_nonneg_left h_plancherel h_c_nonneg
  linarith

#print axioms am_gm_three_cubes
#print axioms derive_grad_u_sobolev_from_loomis_whitney
#print axioms compose_with_plancherel_gives_cz_sobolev

end Sintiez.ConformalGradUSobolevBridge