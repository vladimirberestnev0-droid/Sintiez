import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 20 (`ConformalL3SobolevBridge.lean` — Closing `h_l3_interp` via `L²-L⁶` Interpolation & Sobolev):
Derives the `L³` vorticity interpolation bound `h_l3_interp` used in Bridge #19
(`ConformalLGNStretchingBridge.lean`) from:
1. Lebesgue `L²-L⁶` interpolation (`1/3 = (1/2)/2 + (1/2)/6`):
   `‖ω‖₃ ≤ ‖ω‖₂^(1/2 : ℝ) * ‖ω‖₆^(1/2 : ℝ)`.
2. 3D Poincaré-Sobolev embedding `H¹(𝕋³) ↪ L⁶(𝕋³)` for zero-mean vorticity:
   `‖ω‖₆ ≤ C_Sob * D_class^(1/2 : ℝ)`.
3. Exact `Real.rpow` algebra (`Real.mul_rpow`, `Real.rpow_mul`) yielding
   `‖ω‖₃ ≤ (C_Sob ^ (1/2 : ℝ)) * (W ^ (1/2 : ℝ)) * (D_class ^ (1/4 : ℝ))`.
-/

namespace Sintiez.ConformalL3SobolevBridge

/-- 1. Exact `Real.rpow` simplification for `(C_Sob * D^(1/2))^(1/2) = C_Sob^(1/2) * D^(1/4)`. -/
theorem rpow_sobolev_half_split (C_Sob D : ℝ) (hC : 0 ≤ C_Sob) (hD : 0 ≤ D) :
    (C_Sob * D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = C_Sob ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by
  have hD12 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD _
  rw [Real.mul_rpow hC hD12]
  have h_pow : (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ (1 / 4 : ℝ) := by
    calc
      (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
        (Real.rpow_mul hD (1 / 2 : ℝ) (1 / 2 : ℝ)).symm
      _ = D ^ (1 / 4 : ℝ) := by norm_num
  rw [h_pow]

/-- 2. Derivation of `h_l3_interp` (Bridge #19 hypothesis) from `L²-L⁶` interpolation
    and 3D Sobolev `H¹(𝕋³) ↪ L⁶(𝕋³)` (`‖ω‖₆ ≤ C_Sob * D_class^(1/2)`). -/
theorem derive_l3_interp_from_l2_l6_sobolev
    (W D_class omega_L3 omega_L6 C_Sob : ℝ)
    (hW : 0 ≤ W) (hD : 0 ≤ D_class) (h_w6 : 0 ≤ omega_L6) (hCSob : 0 ≤ C_Sob)
    -- Lebesgue interpolation `1/3 = (1/2)/2 + (1/2)/6`: `‖ω‖₃ ≤ ‖ω‖₂^(1/2) * ‖ω‖₆^(1/2)`
    (h_interp_2_6 : omega_L3 ≤ W ^ (1 / 2 : ℝ) * omega_L6 ^ (1 / 2 : ℝ))
    -- 3D Sobolev embedding `H¹(𝕋³) ↪ L⁶(𝕋³)`: `‖ω‖₆ ≤ C_Sob * D_class^(1/2)`
    (h_sobolev_6 : omega_L6 ≤ C_Sob * D_class ^ (1 / 2 : ℝ)) :
    omega_L3 ≤ C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ) := by
  have hW12_nonneg : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW _
  have h_half_pos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h_rpow_mono : omega_L6 ^ (1 / 2 : ℝ) ≤ (C_Sob * D_class ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow h_w6 h_sobolev_6 h_half_pos
  rw [rpow_sobolev_half_split C_Sob D_class hCSob hD] at h_rpow_mono
  have h_mul : W ^ (1 / 2 : ℝ) * omega_L6 ^ (1 / 2 : ℝ) ≤
      W ^ (1 / 2 : ℝ) * (C_Sob ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left h_rpow_mono hW12_nonneg
  have h_comm : W ^ (1 / 2 : ℝ) * (C_Sob ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ)) =
      C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ) := by
    ring
  linarith

#print axioms rpow_sobolev_half_split
#print axioms derive_l3_interp_from_l2_l6_sobolev

end Sintiez.ConformalL3SobolevBridge