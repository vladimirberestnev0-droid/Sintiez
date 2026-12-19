import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sintiez.ConformalCalderonZygmundBridge

/-- 1. End-to-end 3D vortex-stretching assembly with exact `Real.rpow` exponents:
    Combines `S_stretch ≤ W * G6 * W3`, `G6 ≤ C_Sob * D^(1/2)`, `W3 ≤ W^(1/2) * W6^(1/2)`,
    and `W6 ≤ C_Sob * D^(1/2)` into `S_stretch ≤ C_Sob^(3/2) * W^(3/2) * D^(3/4)`. -/
theorem assemble_3d_lgn_stretching_rpow
    (S_stretch W G6 W3 W6 D C_Sob : ℝ)
    (hW : 0 ≤ W) (hW3 : 0 ≤ W3) (hW6 : 0 ≤ W6) (hD : 0 ≤ D) (hCSob : 0 ≤ C_Sob)
    (h_holder : S_stretch ≤ W * G6 * W3)
    (h_cz_sob : G6 ≤ C_Sob * D ^ (1 / 2 : ℝ))
    (h_interp : W3 ≤ W ^ (1 / 2 : ℝ) * W6 ^ (1 / 2 : ℝ))
    (h_sob6 : W6 ≤ C_Sob * D ^ (1 / 2 : ℝ)) :
    S_stretch ≤ (C_Sob ^ (3 / 2 : ℝ)) * (W ^ (3 / 2 : ℝ)) * (D ^ (3 / 4 : ℝ)) := by
  have hD12 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD _
  have hD14 : 0 ≤ D ^ (1 / 4 : ℝ) := Real.rpow_nonneg hD _
  have hW12 : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW _
  have h_rpow_mono : W6 ^ (1 / 2 : ℝ) ≤ (C_Sob * D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hW6 h_sob6 (by norm_num)
  rw [Real.mul_rpow hCSob hD12] at h_rpow_mono
  have h_d14 : (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ (1 / 4 : ℝ) := by
    calc (D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = D ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul hD (1 / 2 : ℝ) (1 / 2 : ℝ)).symm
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
    mul_le_mul h_cz_sob h_l3 hW3 (mul_nonneg hCSob hD12)
  have h_prod2 : W * (G6 * W3) ≤
      W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ))) :=
    mul_le_mul_of_nonneg_left h_prod1 hW
  have h_c32 : C_Sob * C_Sob ^ (1 / 2 : ℝ) = C_Sob ^ (3 / 2 : ℝ) := by
    calc C_Sob * C_Sob ^ (1 / 2 : ℝ) = C_Sob ^ (1 : ℝ) * C_Sob ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = C_Sob ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hCSob (by norm_num)).symm
      _ = C_Sob ^ (3 / 2 : ℝ) := by norm_num
  have h_w32 : W * W ^ (1 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
    calc W * W ^ (1 / 2 : ℝ) = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = W ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hW (by norm_num)).symm
      _ = W ^ (3 / 2 : ℝ) := by norm_num
  have h_d34 : D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ (3 / 4 : ℝ) := by
    calc D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) = D ^ ((1 / 2 : ℝ) + 1 / 4) :=
          (Real.rpow_add' hD (by norm_num)).symm
      _ = D ^ (3 / 4 : ℝ) := by norm_num
  have h_rearr :
      W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ))) =
      (C_Sob ^ (3 / 2 : ℝ)) * (W ^ (3 / 2 : ℝ)) * (D ^ (3 / 4 : ℝ)) := by
    calc W * ((C_Sob * D ^ (1 / 2 : ℝ)) * (C_Sob ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)))
        = (C_Sob * C_Sob ^ (1 / 2 : ℝ)) * (W * W ^ (1 / 2 : ℝ)) *
            (D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ)) := by ring
      _ = (C_Sob ^ (3 / 2 : ℝ)) * (W ^ (3 / 2 : ℝ)) * (D ^ (3 / 4 : ℝ)) := by
        rw [h_c32, h_w32, h_d34]
  have h_assoc : W * G6 * W3 = W * (G6 * W3) := by ring
  linarith

/-- 2. Non-trivial numerical witness (`W = 4, D = 16, C_Sob = 1, S_stretch = 64`):
    verifies `64 ≤ 1^(3/2) * 4^(3/2) * 16^(3/4) = 1 * 8 * 8 = 64`. -/
theorem witness_3d_lgn_stretching_exact :
    (64 : ℝ) ≤ ((1 : ℝ) ^ (3 / 2 : ℝ)) * ((4 : ℝ) ^ (3 / 2 : ℝ)) * ((16 : ℝ) ^ (3 / 4 : ℝ)) := by
  have h1 : (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := Real.one_rpow _
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  have h16 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1, h4, h16]
  norm_num

#print axioms assemble_3d_lgn_stretching_rpow
#print axioms witness_3d_lgn_stretching_exact

end Sintiez.ConformalCalderonZygmundBridge