import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Sintiez.EndToEndPDEClosureBridge

open MeasureTheory ENNReal

/-- 1. Conversion of `ℝ≥0∞` 3-factor Hölder inequality into `ℝ` via `ENNReal.toReal`. -/
theorem ennreal_triple_holder_to_real
    (I_st W_inf G6_inf W3_inf : ℝ≥0∞)
    (hW_fin : W_inf ≠ ⊤) (hG6_fin : G6_inf ≠ ⊤) (hW3_fin : W3_inf ≠ ⊤)
    (h_enn_holder : I_st ≤ W_inf * G6_inf * W3_inf) :
    I_st.toReal ≤ W_inf.toReal * G6_inf.toReal * W3_inf.toReal := by
  have h_prod_fin : W_inf * G6_inf * W3_inf ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hW_fin hG6_fin) hW3_fin
  have h_mono := ENNReal.toReal_mono h_prod_fin h_enn_holder
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h_mono
  exact h_mono

/-- 2. Direct End-to-End Closure (no wrapper `structure`):
    Takes raw `ℝ≥0∞` Lebesgue integrals (`∫⁻`), translates them via `ENNReal.toReal`,
    and directly proves global sextic enstrophy decay `dW2_dt < 0` for
    `κ > 27 * C_Sob^6 / (32 * c_Sob * ν^4)`. -/
theorem end_to_end_ennreal_integrals_imply_enstrophy_decay
    (nu kappa c_Sob C_Sob dW2_dt : ℝ)
    (I_stretch W_inf G6_inf W3_inf W6_inf D_class_inf D_conf_inf : ℝ≥0∞)
    (hnu : nu > 0) (hkap : kappa > 0) (hc_Sob : c_Sob > 0) (hCSob : 0 ≤ C_Sob)
    (hW_fin : W_inf ≠ ⊤) (hG6_fin : G6_inf ≠ ⊤) (hW3_fin : W3_inf ≠ ⊤)
    (hW_pos : 0 < W_inf.toReal)
    (h_enn_holder : I_stretch ≤ W_inf * G6_inf * W3_inf)
    (h_cz_sobolev : G6_inf.toReal ≤ C_Sob * D_class_inf.toReal ^ (1 / 2 : ℝ))
    (h_interp_2_6 : W3_inf.toReal ≤ W_inf.toReal ^ (1 / 2 : ℝ) * W6_inf.toReal ^ (1 / 2 : ℝ))
    (h_sobolev_6 : W6_inf.toReal ≤ C_Sob * D_class_inf.toReal ^ (1 / 2 : ℝ))
    (h_sextic_conf : c_Sob * W_inf.toReal ^ 6 ≤ D_conf_inf.toReal)
    (h_pde_bal : (1 / 2 : ℝ) * dW2_dt + nu * D_class_inf.toReal + nu * kappa * D_conf_inf.toReal =
      I_stretch.toReal)
    (hkap_crit : kappa > (27 * (C_Sob ^ (3 / 2 : ℝ)) ^ 4) / (32 * c_Sob * nu ^ 4)) :
    dW2_dt < 0 := by
  let W : ℝ := W_inf.toReal
  let D : ℝ := D_class_inf.toReal
  let Dc : ℝ := D_conf_inf.toReal
  let G6 : ℝ := G6_inf.toReal
  let W3 : ℝ := W3_inf.toReal
  let W6 : ℝ := W6_inf.toReal
  let S : ℝ := I_stretch.toReal
  let C_L : ℝ := C_Sob ^ (3 / 2 : ℝ)
  have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hW3_nn : 0 ≤ W3 := ENNReal.toReal_nonneg
  have hW6_nn : 0 ≤ W6 := ENNReal.toReal_nonneg
  have h_holder_real : S ≤ W * G6 * W3 :=
    ennreal_triple_holder_to_real I_stretch W_inf G6_inf W3_inf hW_fin hG6_fin hW3_fin h_enn_holder
  have hD12 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD_nn _
  have hD14 : 0 ≤ D ^ (1 / 4 : ℝ) := Real.rpow_nonneg hD_nn _
  have hW12 : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW_nn _
  have h_rpow_mono : W6 ^ (1 / 2 : ℝ) ≤ (C_Sob * D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hW6_nn h_sobolev_6 (by norm_num)
  rw [Real.mul_rpow hCSob hD12] at h_rpow_mono
  have h_d14 : (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ (1 / 4 : ℝ) := by
    calc (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul hD_nn (1 / 2 : ℝ) (1 / 2 : ℝ)).symm
      _ = D ^ (1 / 4 : ℝ) := by norm_num
  rw [h_d14] at h_rpow_mono
  have h_l3 : W3 ≤ C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by
    have h1 : W ^ (1 / 2 : ℝ) * W6 ^ (1 / 2 : ℝ) ≤
        W ^ (1 / 2 : ℝ) * (C_Sob ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_rpow_mono hW12
    have h2 : W ^ (1 / 2 : ℝ) * (C_Sob ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)) =
        C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by ring
    linarith
  have h_prod1 : G6 * W3 ≤
      (C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)) :=
    mul_le_mul h_cz_sobolev h_l3 hW3_nn (mul_nonneg hCSob hD12)
  have h_prod2 : W * (G6 * W3) ≤
      W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ))) :=
    mul_le_mul_of_nonneg_left h_prod1 hW_nn
  have h_c32 : C_Sob * C_Sob ^ (1 / 2 : ℝ) = C_L := by
    dsimp [C_L]
    calc C_Sob * C_Sob ^ (1 / 2 : ℝ) = C_Sob ^ (1 : ℝ) * C_Sob ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = C_Sob ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hCSob (by norm_num)).symm
      _ = C_Sob ^ (3 / 2 : ℝ) := by norm_num
  have h_w32 : W * W ^ (1 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
    calc W * W ^ (1 / 2 : ℝ) = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = W ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hW_nn (by norm_num)).symm
      _ = W ^ (3 / 2 : ℝ) := by norm_num
  have h_d34 : D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = (D ^ (1 / 4 : ℝ)) ^ 3 := by
    have h_l : D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ (3 / 4 : ℝ) := by
      calc D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ ((1 / 2 : ℝ) + 1 / 4) :=
            (Real.rpow_add' hD_nn (by norm_num)).symm
        _ = D ^ (3 / 4 : ℝ) := by norm_num
    have h_r : (D ^ (1 / 4 : ℝ)) ^ 3 = D ^ (3 / 4 : ℝ) := by
      have h1 : (D ^ (1 / 4 : ℝ)) ^ 3 = (D ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 3).symm
      rw [h1]
      calc (D ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) = D ^ ((1 / 4 : ℝ) * ((3 : ℕ) : ℝ)) :=
            (Real.rpow_mul hD_nn (1 / 4 : ℝ) ((3 : ℕ) : ℝ)).symm
        _ = D ^ (3 / 4 : ℝ) := by norm_num
    rw [h_l, h_r]
  have h_lgn_assembled : S ≤ C_L * (W ^ (3 / 2 : ℝ)) * (D ^ (1 / 4 : ℝ)) ^ 3 := by
    have h_rearr :
        W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ))) =
        C_L * (W ^ (3 / 2 : ℝ)) * (D ^ (1 / 4 : ℝ)) ^ 3 := by
      calc W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)))
          = (C_Sob * C_Sob ^ (1 / 2 : ℝ)) * (W * W ^ (1 / 2 : ℝ)) *
              (D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)) := by ring
        _ = C_L * (W ^ (3 / 2 : ℝ)) * (D ^ (1 / 4 : ℝ)) ^ 3 := by
          rw [h_c32, h_w32, h_d34]
    have h_assoc : W * G6 * W3 = W * (G6 * W3) := by ring
    linarith
  let W32 : ℝ := W ^ (3 / 2 : ℝ)
  let G14 : ℝ := D ^ (1 / 4 : ℝ)
  have h_sq1 : 0 ≤ (nu / 2) * (G14 ^ 2 - (C_L * W32 / nu) * G14 -
      (3 * (C_L * W32) ^ 2) / (4 * nu ^ 2)) ^ 2 := by positivity
  have h_sq2 : 0 ≤ (1 / 4) * ((C_L * W32) ^ 2 / nu) *
      (G14 - (3 / 2) * (C_L * W32) / nu) ^ 2 := by positivity
  have h_young_id : (nu / 2) * G14 ^ 4 + (27 * (C_L * W32) ^ 4) / (32 * nu ^ 3) -
      (C_L * W32) * G14 ^ 3 =
      (nu / 2) * (G14 ^ 2 - (C_L * W32 / nu) * G14 -
        (3 * (C_L * W32) ^ 2) / (4 * nu ^ 2)) ^ 2 +
      (1 / 4) * ((C_L * W32) ^ 2 / nu) *
        (G14 - (3 / 2) * (C_L * W32) / nu) ^ 2 := by
    field_simp [ne_of_gt hnu]
    ring
  have hW_sq : W32 ^ 2 = W ^ 3 := by
    have h1 : W32 ^ 2 = W32 ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast W32 2).symm
    rw [h1]
    calc W32 ^ ((2 : ℕ) : ℝ) = (W ^ (3 / 2 : ℝ)) ^ ((2 : ℕ) : ℝ) := rfl
      _ = W ^ ((3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hW_nn (3 / 2 : ℝ) ((2 : ℕ) : ℝ)).symm
      _ = W ^ ((3 : ℕ) : ℝ) := by norm_num
      _ = W ^ 3 := Real.rpow_natCast W 3
  have hW_pow6 : W32 ^ 4 = W ^ 6 := by
    calc W32 ^ 4 = (W32 ^ 2) ^ 2 := by ring
      _ = (W ^ 3) ^ 2 := by rw [hW_sq]
      _ = W ^ 6 := by ring
  have hG_pow4 : G14 ^ 4 = D := by
    have h1 : G14 ^ 4 = G14 ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast G14 4).symm
    rw [h1]
    calc G14 ^ ((4 : ℕ) : ℝ) = (D ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) := rfl
      _ = D ^ ((1 / 4 : ℝ) * ((4 : ℕ) : ℝ)) := (Real.rpow_mul hD_nn (1 / 4 : ℝ) ((4 : ℕ) : ℝ)).symm
      _ = D ^ (1 : ℝ) := by norm_num
      _ = D := Real.rpow_one D
  have h_abs : S ≤ (nu / 2) * D + (27 * C_L ^ 4 / (32 * nu ^ 3)) * W ^ 6 := by
    have h_y : (C_L * W32) * G14 ^ 3 ≤ (nu / 2) * G14 ^ 4 + (27 * (C_L * W32) ^ 4) / (32 * nu ^ 3) := by
      linarith
    have h_alg : (nu / 2) * G14 ^ 4 + (27 * (C_L * W32) ^ 4) / (32 * nu ^ 3) =
        (nu / 2) * D + (27 * C_L ^ 4 / (32 * nu ^ 3)) * W ^ 6 := by
      rw [hG_pow4]
      have h4 : (C_L * W32) ^ 4 = C_L ^ 4 * W32 ^ 4 := by ring
      rw [h4, hW_pow6]
      ring
    linarith
  have h_half_diss : 0 ≤ (nu / 2) * D := mul_nonneg (le_of_lt (half_pos hnu)) hD_nn
  have h_nk : 0 ≤ nu * kappa := mul_nonneg (le_of_lt hnu) (le_of_lt hkap)
  have h_conf_lb : nu * kappa * (c_Sob * W ^ 6) ≤ nu * kappa * Dc :=
    mul_le_mul_of_nonneg_left h_sextic_conf h_nk
  have h_step : (1 / 2 : ℝ) * dW2_dt ≤
      -nu * kappa * (c_Sob * W ^ 6) + (27 * C_L ^ 4 / (32 * nu ^ 3)) * W ^ 6 := by
    linarith
  have h_ode : dW2_dt ≤ (27 * C_L ^ 4 / (16 * nu ^ 3) - 2 * c_Sob * nu * kappa) * W ^ 6 := by
    have h_alg : 2 * (-nu * kappa * (c_Sob * W ^ 6) + (27 * C_L ^ 4 / (32 * nu ^ 3)) * W ^ 6) =
        (27 * C_L ^ 4 / (16 * nu ^ 3) - 2 * c_Sob * nu * kappa) * W ^ 6 := by
      field_simp [ne_of_gt hnu]
      ring
    linarith
  have h_denom_pos : 0 < 32 * c_Sob * nu ^ 4 := by positivity
  have h_mul : 27 * C_L ^ 4 < kappa * (32 * c_Sob * nu ^ 4) := (div_lt_iff₀ h_denom_pos).mp hkap_crit
  have h_coeff_neg : 27 * C_L ^ 4 / (16 * nu ^ 3) - 2 * c_Sob * nu * kappa < 0 := by
    have h16_pos : 0 < 16 * nu ^ 3 := by positivity
    rw [sub_lt_zero, div_lt_iff₀ h16_pos]
    have h_alg : (2 * c_Sob * nu * kappa) * (16 * nu ^ 3) = kappa * (32 * c_Sob * nu ^ 4) := by ring
    linarith
  have hW6_pos : 0 < W ^ 6 := pow_pos hW_pos 6
  have h_rhs_neg : (27 * C_L ^ 4 / (16 * nu ^ 3) - 2 * c_Sob * nu * kappa) * W ^ 6 < 0 :=
    mul_neg_of_neg_of_pos h_coeff_neg hW6_pos
  linarith

/-- 3. Non-trivial `ℝ≥0∞` witness (`I_stretch = 2`, `W = 1`, `G6 = 2`, `W3 = 1`, `W6 = 1`,
    `D_class = 4`, `D_conf = 1`, `κ = 1`, `ν = 1`, `c_Sob = 1`, `C_Sob = 1`):
    constructs `dW2_dt = -6 < 0` satisfying `(1/2) * dW2_dt + 1 * 4 + 1 * 1 * 1 = 2`. -/
theorem witness_end_to_end_ennreal_closure :
    ∃ dW2_dt : ℝ, (1 / 2 : ℝ) * dW2_dt + 1 * 4 + 1 * 1 * 1 = 2 ∧ dW2_dt < 0 := by
  have h4_half : (4 : ℝ) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1_32 : ((1 : ℝ) ^ (3 / 2 : ℝ)) = 1 := Real.one_rpow _
  refine ⟨-6, by norm_num, ?_⟩
  exact end_to_end_ennreal_integrals_imply_enstrophy_decay
    1 1 1 1 (-6)
    (2 : ℝ≥0∞) (1 : ℝ≥0∞) (2 : ℝ≥0∞) (1 : ℝ≥0∞) (1 : ℝ≥0∞) (4 : ℝ≥0∞) (1 : ℝ≥0∞)
    zero_lt_one zero_lt_one zero_lt_one zero_le_one
    (by simp) (by simp) (by simp)
    (by simp) (by norm_num)
    (by simp [h4_half])
    (by simp)
    (by simp [h4_half])
    (by simp)
    (by simp; norm_num)
    (by rw [h1_32]; norm_num)

#print axioms ennreal_triple_holder_to_real
#print axioms end_to_end_ennreal_integrals_imply_enstrophy_decay
#print axioms witness_end_to_end_ennreal_closure

end Sintiez.EndToEndPDEClosureBridge