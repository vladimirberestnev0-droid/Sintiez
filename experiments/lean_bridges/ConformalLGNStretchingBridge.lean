import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 19 (`ConformalLGNStretchingBridge.lean` — 3D Holder + Sobolev Derivation of `lgn_stretch`):
Derives the exact 3D Ladyzhenskaya-Gagliardo-Nirenberg stretching hypothesis `lgn_stretch`
used in Bridge #18 (`ConformalStretchingAbsorptionBridge.lean`) from:
1. Three-factor Hölder inequality (`1/2 + 1/6 + 1/3 = 1`):
   `S_stretch ≤ ‖ω‖₂ * ‖∇u‖₆ * ‖ω‖₃`.
2. Calderón-Zygmund / Sobolev `H¹(𝕋³) ↪ L⁶(𝕋³)` bound for `div u = 0, curl u = ω`:
   `‖∇u‖₆ ≤ C_CZ * D_class^(1/2 : ℝ)`.
3. `L³` Lebesgue interpolation + Poincaré-Sobolev (`‖ω‖₆ ≤ C_Sob * D_class^(1/2 : ℝ)`):
   `‖ω‖₃ ≤ (C_Sob ^ (1/2 : ℝ)) * (W ^ (1/2 : ℝ)) * (D_class ^ (1/4 : ℝ))`.
4. Exact exponent assembly via `Real.rpow_add` and `Real.rpow_mul` yielding
   `S_stretch ≤ (C_CZ * C_Sob ^ (1/2 : ℝ)) * (W ^ (3/2 : ℝ)) * (D_class ^ (1/4 : ℝ)) ^ 3`.
-/

namespace Sintiez.ConformalLGNStretchingBridge

/-- 1. Exact `Real.rpow` exponent assembly for `W * W^(1/2) = W^(3/2)` (`W ≥ 0`). -/
theorem rpow_one_plus_half (W : ℝ) (hW : 0 ≤ W) :
    W * W ^ (1 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
  calc
    W * W ^ (1 / 2 : ℝ) = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    _ = W ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hW (by norm_num)).symm
    _ = W ^ (3 / 2 : ℝ) := by norm_num

/-- 2. Exact `Real.rpow` exponent assembly for `D^(1/2) * D^(1/4) = (D^(1/4))^3` (`D ≥ 0`). -/
theorem rpow_half_times_quarter_eq_cube (D : ℝ) (hD : 0 ≤ D) :
    D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = (D ^ (1 / 4 : ℝ)) ^ 3 := by
  have h_lhs : D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ (3 / 4 : ℝ) := by
    calc
      D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ ((1 / 2 : ℝ) + 1 / 4) :=
        (Real.rpow_add' hD (by norm_num)).symm
      _ = D ^ (3 / 4 : ℝ) := by norm_num
  have h_rhs : (D ^ (1 / 4 : ℝ)) ^ 3 = D ^ (3 / 4 : ℝ) := by
    have h1 : (D ^ (1 / 4 : ℝ)) ^ 3 = (D ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
      (Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 3).symm
    rw [h1]
    calc
      (D ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) = D ^ ((1 / 4 : ℝ) * ((3 : ℕ) : ℝ)) :=
        (Real.rpow_mul hD (1 / 4 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = D ^ (3 / 4 : ℝ) := by norm_num
  rw [h_lhs, h_rhs]

/-- 3. Derivation of `lgn_stretch` (Bridge #18 input) from 3D Hölder (`L² × L⁶ × L³`),
    Calderón-Zygmund `‖∇u‖₆ ≤ C_CZ * D_class^(1/2)`, and `L³` Sobolev interpolation
    `‖ω‖₃ ≤ C_Sob^(1/2) * W^(1/2) * D_class^(1/4)`. -/
theorem derive_3d_lgn_stretching_from_holder_sobolev
    (W D_class grad_u_L6 omega_L3 S_stretch C_CZ C_Sob : ℝ)
    (hW : 0 ≤ W) (hD : 0 ≤ D_class)
    (h_w3 : 0 ≤ omega_L3)
    (hCCZ : 0 ≤ C_CZ) (hCSob : 0 ≤ C_Sob)
    -- 3-factor Hölder `(1/2 + 1/6 + 1/3 = 1)`: `S_stretch ≤ ‖ω‖₂ * ‖∇u‖₆ * ‖ω‖₃`. -/
    (h_holder_3 : S_stretch ≤ W * grad_u_L6 * omega_L3)
    -- Calderón-Zygmund + Sobolev `H¹ ↪ L⁶`: `‖∇u‖₆ ≤ C_CZ * ‖∇ω‖₂`. -/
    (h_cz_sobolev : grad_u_L6 ≤ C_CZ * D_class ^ (1 / 2 : ℝ))
    -- L³ interpolation + Poincaré-Sobolev: `‖ω‖₃ ≤ C_Sob^(1/2) * ‖ω‖₂^(1/2) * ‖∇ω‖₂^(1/2)`. -/
    (h_l3_interp : omega_L3 ≤ C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ)) :
    S_stretch ≤ (C_CZ * C_Sob ^ (1 / 2 : ℝ)) * (W ^ (3 / 2 : ℝ)) * (D_class ^ (1 / 4 : ℝ)) ^ 3 := by
  have hD12_nonneg : 0 ≤ D_class ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD _
  have hD14_nonneg : 0 ≤ D_class ^ (1 / 4 : ℝ) := Real.rpow_nonneg hD _
  have hW12_nonneg : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW _
  have hCS12_nonneg : 0 ≤ C_Sob ^ (1 / 2 : ℝ) := Real.rpow_nonneg hCSob _
  have h_rhs1_nonneg : 0 ≤ C_CZ * D_class ^ (1 / 2 : ℝ) := mul_nonneg hCCZ hD12_nonneg
  have h_prod1 : grad_u_L6 * omega_L3 ≤
      (C_CZ * D_class ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ)) :=
    mul_le_mul h_cz_sobolev h_l3_interp h_w3 h_rhs1_nonneg
  have h_prod2 : W * (grad_u_L6 * omega_L3) ≤
      W * ((C_CZ * D_class ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ))) :=
    mul_le_mul_of_nonneg_left h_prod1 hW
  have h_rearrange :
      W * ((C_CZ * D_class ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ))) =
      (C_CZ * C_Sob ^ (1 / 2 : ℝ)) * (W * W ^ (1 / 2 : ℝ)) * (D_class ^ (1 / 2 : ℝ) * D_class ^ (1 / 4 : ℝ)) := by
    ring
  rw [rpow_one_plus_half W hW, rpow_half_times_quarter_eq_cube D_class hD] at h_rearrange
  have h_assoc : W * grad_u_L6 * omega_L3 = W * (grad_u_L6 * omega_L3) := by ring
  linarith

#print axioms rpow_one_plus_half
#print axioms rpow_half_times_quarter_eq_cube
#print axioms derive_3d_lgn_stretching_from_holder_sobolev

end Sintiez.ConformalLGNStretchingBridge