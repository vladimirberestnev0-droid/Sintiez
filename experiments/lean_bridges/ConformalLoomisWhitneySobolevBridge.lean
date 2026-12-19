import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 25 (`ConformalLoomisWhitneySobolevBridge.lean` — Closing `h_sobolev_6` via 3D Loomis-Whitney):
Derives the 3D Sobolev embedding `H¹(𝕋³) ↪ L⁶(𝕋³)` (`‖ω‖₆ ≤ C_Sob * D_class^(1/2 : ℝ)`)
used as `h_sobolev_6` in Bridges #20 and #22 from:
1. `am_gm_three_nonneg_cubes`: algebraic 3-variable AM-GM inequality
   `27 * (a * b * c) ≤ (a + b + c)³` for `a, b, c ≥ 0` (via sum of squares).
2. `loomis_whitney_sextic_assembly`: combines the 3D Loomis-Whitney projection bound
   `‖ω‖₆⁶ ≤ F₁ * F₂ * F₃`, the 1D fundamental-theorem-of-calculus + Cauchy-Schwarz line bounds
   `Fᵢ ≤ 2 * W_L2 * Gᵢ`, and 3D torus Hölder `W_L2 ≤ L^(1/2 : ℝ) * W_L6` to derive
   `W_L6 ≤ ((8 * L^(3/2 : ℝ)) / 3^(3/2 : ℝ))^(1/3 : ℝ) * D_class^(1/2 : ℝ)` (`h_sobolev_6`).
-/

namespace Sintiez.ConformalLoomisWhitneySobolevBridge

/-- 1. Exact 3-variable AM-GM inequality `27 * a * b * c ≤ (a + b + c)³` for `a, b, c ≥ 0`
    via explicit non-negative polynomial decomposition:
    `(a + b + c)³ - 27*a*b*c = (a + b + c)*((a - b)² + (b - c)² + (c - a)²)/2 + ...`
    Specifically: `2 * ((a + b + c)³ - 27*a*b*c) = (a + b + c)*((a - b)² + (b - c)² + (c - a)²)
    + 3*(a*(b - c)² + b*(c - a)² + c*(a - b)²) ≥ 0`. -/
theorem am_gm_three_nonneg_cubes
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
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

/-- 2. 3D Gagliardo-Nirenberg-Sobolev `H¹(𝕋³) ↪ L⁶(𝕋³)` derivation (`h_sobolev_6`):
    from Loomis-Whitney `W_L6⁶ ≤ F₁ * F₂ * F₃`, directional Cauchy-Schwarz `Fᵢ ≤ 2 * W_L2 * Gᵢ`
    (with `G₁² + G₂² + G₃² = D_class`), and torus Hölder `W_L2 ≤ L^(1/2) * W_L6`,
    proves `W_L6 ≤ ((8 * L^(3/2)) / 3^(3/2))^(1/3) * D_class^(1/2)`. -/
theorem derive_3d_sobolev_l6_from_loomis_whitney
    (W_L2 W_L6 D_class G1 G2 G3 F1 F2 F3 L : ℝ)
    (hW2 : 0 ≤ W_L2) (hW6 : 0 ≤ W_L6) (hD : 0 ≤ D_class)
    (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hG3 : 0 ≤ G3)
    (hF2 : 0 ≤ F2) (hF3 : 0 ≤ F3) (hL : 0 ≤ L)
    -- 3D Loomis-Whitney projection bound: `‖ω‖₆⁶ ≤ ‖F₁‖₂ * ‖F₂‖₂ * ‖F₃‖₂`
    (h_lw : W_L6 ^ 6 ≤ F1 * F2 * F3)
    -- 1D FTC + Cauchy-Schwarz on coordinate lines: `Fᵢ ≤ 2 * ‖ω‖₂ * ‖∂ᵢω‖₂`
    (h_line1 : F1 ≤ 2 * W_L2 * G1)
    (h_line2 : F2 ≤ 2 * W_L2 * G2)
    (h_line3 : F3 ≤ 2 * W_L2 * G3)
    -- Gradient energy decomposition: `‖∂₁ω‖₂² + ‖∂₂ω‖₂² + ‖∂₃ω‖₂² = D_class`
    (h_grad_sum : G1 ^ 2 + G2 ^ 2 + G3 ^ 2 = D_class)
    -- Hölder on `𝕋³` of side `L` (volume `L³`): `‖ω‖₂ ≤ L^(1/2) * ‖ω‖₆`
    (h_holder_torus : W_L2 ≤ L ^ (1 / 2 : ℝ) * W_L6) :
    W_L6 ≤ ((8 * L ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) * D_class ^ (1 / 2 : ℝ) := by
  -- Step A: `F1 * F2 * F3 ≤ 8 * W_L2^3 * (G1 * G2 * G3)`
  have h_p12 : F1 * F2 ≤ (2 * W_L2 * G1) * (2 * W_L2 * G2) :=
    mul_le_mul h_line1 h_line2 hF2 (by positivity)
  have h_p123 : F1 * F2 * F3 ≤ ((2 * W_L2 * G1) * (2 * W_L2 * G2)) * (2 * W_L2 * G3) :=
    mul_le_mul h_p12 h_line3 hF3 (by positivity)
  have h_alg1 : ((2 * W_L2 * G1) * (2 * W_L2 * G2)) * (2 * W_L2 * G3) =
      8 * W_L2 ^ 3 * (G1 * G2 * G3) := by ring
  rw [h_alg1] at h_p123
  -- Step B: AM-GM gives `27 * (G1 * G2 * G3)^2 ≤ D_class^3`
  have h_amgm := am_gm_three_nonneg_cubes (G1 ^ 2) (G2 ^ 2) (G3 ^ 2)
    (sq_nonneg G1) (sq_nonneg G2) (sq_nonneg G3)
  rw [h_grad_sum] at h_amgm
  have h_g_sq : G1 ^ 2 * G2 ^ 2 * G3 ^ 2 = (G1 * G2 * G3) ^ 2 := by ring
  rw [h_g_sq] at h_amgm
  have h_g_prod_nonneg : 0 ≤ G1 * G2 * G3 := mul_nonneg (mul_nonneg hG1 hG2) hG3
  have h_g_rpow : G1 * G2 * G3 ≤ (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) := by
    have h1 : (G1 * G2 * G3) ^ 2 ≤ D_class ^ 3 / 27 := by linarith
    have h2 : ((G1 * G2 * G3) ^ 2) ^ (1 / 2 : ℝ) ≤ (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
    have h_sqrt : ((G1 * G2 * G3) ^ 2) ^ (1 / 2 : ℝ) = G1 * G2 * G3 := by
      have h_nat : (G1 * G2 * G3) ^ 2 = (G1 * G2 * G3) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      rw [h_nat, ← Real.rpow_mul h_g_prod_nonneg]
      norm_num
    rwa [h_sqrt] at h2
  -- Step C: Torus Hölder `W_L2^3 ≤ L^(3/2) * W_L6^3`
  have h_w2_cube : W_L2 ^ 3 ≤ L ^ (3 / 2 : ℝ) * W_L6 ^ 3 := by
    have h1 : W_L2 ^ 3 ≤ (L ^ (1 / 2 : ℝ) * W_L6) ^ 3 :=
      pow_le_pow_left₀ hW2 h_holder_torus 3
    have hL12 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL _
    have h_cube_l : (L ^ (1 / 2 : ℝ)) ^ 3 = L ^ (3 / 2 : ℝ) := by
      have h_nat : (L ^ (1 / 2 : ℝ)) ^ 3 = (L ^ (1 / 2 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hL]
      norm_num
    calc
      W_L2 ^ 3 ≤ (L ^ (1 / 2 : ℝ) * W_L6) ^ 3 := h1
      _ = (L ^ (1 / 2 : ℝ)) ^ 3 * W_L6 ^ 3 := by ring
      _ = L ^ (3 / 2 : ℝ) * W_L6 ^ 3 := by rw [h_cube_l]
  -- Step D: Combine `W_L6^6 ≤ (8 * L^(3/2) / 3^(3/2)) * D_class^(3/2) * W_L6^3`
  have h_step_d : W_L6 ^ 6 ≤ (8 * L ^ (3 / 2 : ℝ) * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ)) * W_L6 ^ 3 := by
    have h_m1 : 8 * W_L2 ^ 3 * (G1 * G2 * G3) ≤
        8 * (L ^ (3 / 2 : ℝ) * W_L6 ^ 3) * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) := by
      have h_l_pos : 0 ≤ 8 * W_L2 ^ 3 := by positivity
      have h_r_pos : 0 ≤ (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      have ha : 8 * W_L2 ^ 3 * (G1 * G2 * G3) ≤ 8 * W_L2 ^ 3 * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h_g_rpow h_l_pos
      have hb : 8 * W_L2 ^ 3 ≤ 8 * (L ^ (3 / 2 : ℝ) * W_L6 ^ 3) :=
        mul_le_mul_of_nonneg_left h_w2_cube (by norm_num)
      have hc : 8 * W_L2 ^ 3 * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) ≤
          8 * (L ^ (3 / 2 : ℝ) * W_L6 ^ 3) * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hb h_r_pos
      linarith
    have h_rearr : 8 * (L ^ (3 / 2 : ℝ) * W_L6 ^ 3) * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) =
        (8 * L ^ (3 / 2 : ℝ) * (D_class ^ 3 / 27) ^ (1 / 2 : ℝ)) * W_L6 ^ 3 := by ring
    linarith
  -- Simplify `(D_class^3 / 27)^(1/2) = D_class^(3/2) / 3^(3/2)`
  have h_d327 : (D_class ^ 3 / 27) ^ (1 / 2 : ℝ) = D_class ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (pow_nonneg hD 3) (by norm_num)]
    have h_num : (D_class ^ 3) ^ (1 / 2 : ℝ) = D_class ^ (3 / 2 : ℝ) := by
      have h_nat : D_class ^ 3 = D_class ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hD]
      norm_num
    have h_den : (27 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have h27 : (27 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
      rw [h27, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h_num, h_den]
  rw [h_d327] at h_step_d
  -- Step E: Divide by `W_L6^3` (or `W_L6 = 0`) and take cube root (`1/3`)
  rcases eq_or_lt_of_le hW6 with rfl | hW6_pos
  · positivity
  · have hW6_cube_pos : 0 < W_L6 ^ 3 := pow_pos hW6_pos 3
    have h_div : W_L6 ^ 3 ≤ (8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D_class ^ (3 / 2 : ℝ) := by
      have h_eq6 : W_L6 ^ 6 = W_L6 ^ 3 * W_L6 ^ 3 := by ring
      rw [h_eq6] at h_step_d
      have h_rearr2 : (8 * L ^ (3 / 2 : ℝ) * (D_class ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ))) * W_L6 ^ 3 =
          ((8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D_class ^ (3 / 2 : ℝ)) * W_L6 ^ 3 := by ring
      rw [h_rearr2] at h_step_d
      exact le_of_mul_le_mul_right h_step_d hW6_cube_pos
    have h_rpow13 : (W_L6 ^ 3) ^ (1 / 3 : ℝ) ≤
        ((8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) * D_class ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hW6 3) h_div (by norm_num)
    have h_lhs13 : (W_L6 ^ 3) ^ (1 / 3 : ℝ) = W_L6 := by
      have h_nat : W_L6 ^ 3 = W_L6 ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h_nat, ← Real.rpow_mul hW6]
      norm_num
    have h_c_nonneg : 0 ≤ 8 * L ^ (3 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h_d32_nonneg : 0 ≤ D_class ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
    rw [h_lhs13, Real.mul_rpow h_c_nonneg h_d32_nonneg] at h_rpow13
    have h_d12 : (D_class ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) = D_class ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hD]
      norm_num
    rwa [h_d12] at h_rpow13

#print axioms am_gm_three_nonneg_cubes
#print axioms derive_3d_sobolev_l6_from_loomis_whitney

end Sintiez.ConformalLoomisWhitneySobolevBridge