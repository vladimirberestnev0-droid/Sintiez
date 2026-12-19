import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import NavierStokesMathlib.Layer4_RicciEinsteinPlanck.EinsteinAndWeyl.PlanckScaleRenormalization

/-!
# Direction 33: Planck-Scale O(3) Vorticity Rotation <-> Cell Radial Projection & Moment Repair
Constructive bridge linking `NavierStokesPlanckRenorm.rotateVorticity3D` (`Q.mulVec w`)
with nonsingular matrix-vector moment inversion (`B⁻¹.mulVec d` in
`NavierStokes.MomentRepair.coefficients` and `RadialProjBoundInternal.sol`).
-/

namespace Sintiez.PlanckVorticityMomentRepairBridge

open Matrix NavierStokesPlanckRenorm NavierStokesEinsteinBounce

noncomputable def momentCoefficients3D
    (B : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  B⁻¹.mulVec d

noncomputable def vorticityMomentRepair3D
    (B : Matrix (Fin 3) (Fin 3) ℝ) (u target : Fin 3 → ℝ) : Fin 3 → ℝ :=
  u + momentCoefficients3D B (target - B.mulVec u)

theorem moment_repair_exact_3D
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0) (u target : Fin 3 → ℝ) :
    B.mulVec (vorticityMomentRepair3D B u target) = target := by
  unfold vorticityMomentRepair3D momentCoefficients3D
  rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), one_mulVec]
  ext i
  simp [Pi.sub_apply]

theorem vorticity_repair_equivariant_under_O3
    (Q B : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hB : B.det ≠ 0)
    (u target : Fin 3 → ℝ) :
    rotateVorticity3D Q (vorticityMomentRepair3D B u target) =
      vorticityMomentRepair3D (Q * B * Q.transpose)
        (rotateVorticity3D Q u) (rotateVorticity3D Q target) := by
  have hQ_det : IsUnit Q.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hdet := congrArg Matrix.det hQ
    simp [det_mul, det_transpose, h0] at hdet
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ_det
  have hQt_unit : IsUnit Q.transpose := (Matrix.isUnit_iff_isUnit_det Q.transpose).mpr (by
    rw [det_transpose]
    exact hQ_det)
  have hQ_inv : Q⁻¹ = Q.transpose := inv_eq_left_inv hQ
  have hQt_inv : Q.transpose⁻¹ = Q := inv_eq_right_inv hQ
  have hB_unit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  have hQBQt_inv : (Q * B * Q.transpose)⁻¹ = Q * B⁻¹ * Q.transpose := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQ_inv, hQt_inv, Matrix.mul_assoc]
  unfold rotateVorticity3D vorticityMomentRepair3D momentCoefficients3D
  rw [mulVec_add, hQBQt_inv]
  congr 1
  have h_sub : Q.mulVec target - (Q * B * Q.transpose).mulVec (Q.mulVec u) =
      Q.mulVec (target - B.mulVec u) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one, mulVec_sub]
  rw [h_sub]
  simp only [mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]

theorem planck_ricci_scalar_preserved_by_orthogonal_repair
    (p : EinsteinPlanckConstants)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB_orth : B.transpose * B = 1)
    (target : Fin 3 → ℝ) :
    vortexRicciScalar p (Real.sqrt (∑ i : Fin 3, (momentCoefficients3D B target i) ^ 2)) =
      vortexRicciScalar p (Real.sqrt (∑ i : Fin 3, (target i) ^ 2)) := by
  have hB_inv : B⁻¹ = B.transpose := inv_eq_left_inv hB_orth
  have hBt_orth : (B.transpose).transpose * B.transpose = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp hB_orth
  unfold momentCoefficients3D
  rw [hB_inv]
  exact vortex_ricci_scalar_frame_invariant p B.transpose hBt_orth target

theorem witness_planck_vorticity_moment_repair :
    let p : EinsteinPlanckConstants := {
      G := 1, c := 1, hbar := 1
      hG_pos := zero_lt_one, hc_pos := zero_lt_one, hhbar_pos := zero_lt_one
    }
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let target : Fin 3 → ℝ := fun _ => 1
    vorticityMomentRepair3D B 0 target = target ∧
    vortexRicciScalar p (Real.sqrt (∑ i : Fin 3, (momentCoefficients3D B target i) ^ 2)) = 6 := by
  intro p B target
  refine ⟨?_, ?_⟩
  · unfold vorticityMomentRepair3D momentCoefficients3D
    simp [B]
  · rw [planck_ricci_scalar_preserved_by_orthogonal_repair p B (by simp [B]) target]
    unfold vortexRicciScalar target
    simp only [Fin.sum_univ_three]
    have h_nn : (0 : ℝ) ≤ 1 ^ 2 + 1 ^ 2 + 1 ^ 2 := by norm_num
    rw [Real.sq_sqrt h_nn]
    dsimp [p]
    norm_num

#print axioms moment_repair_exact_3D
#print axioms vorticity_repair_equivariant_under_O3
#print axioms planck_ricci_scalar_preserved_by_orthogonal_repair
#print axioms witness_planck_vorticity_moment_repair

end Sintiez.PlanckVorticityMomentRepairBridge