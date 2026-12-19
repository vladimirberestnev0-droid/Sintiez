import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direction 6: Leray Projector Equivalence Bridge
Connects idempotent self-adjoint Leray projection (`NavierStokesMathlib`:
`fourierLeray_idem`, `LerayOrthogonalityL2`) with Hilbert-space solenoidal pairing
`inner_solenoidalProjection` (`NavierStokesAndEuler`: `CompactProjectedPairing.lean`),
verified on a concrete 3D wavevector `k = (1, 0, 0)` witness.
-/

namespace Sintiez.LerayBridge

open InnerProductSpace
open scoped RealInnerProductSpace

/-- Solenoidal subspace defined as the range of a Leray projector `P`. -/
def InLerayRange {H : Type*} (P : H → H) (φ : H) : Prop :=
  ∃ u : H, P u = φ

/-- 1. Idempotency implies `P` fixes every solenoidal field (`explicitLeray_fixes_solenoidal`). -/
theorem leray_fixes_range {H : Type*} {P : H → H}
    (h_idem : ∀ v : H, P (P v) = P v)
    {φ : H} (hφ : InLerayRange P φ) :
    P φ = φ := by
  rcases hφ with ⟨u, rfl⟩
  exact h_idem u

section HilbertBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- 2. Core Bridge Theorem: Any idempotent symmetric operator `P` satisfies the
    `NavierStokesAndEuler` pairing identity `⟪φ, P b⟫_ℝ = ⟪φ, b⟫_ℝ` for all `φ ∈ range(P)`. -/
theorem inner_leray_eq_inner_of_range {P : H → H}
    (h_idem : ∀ v : H, P (P v) = P v)
    (h_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {φ : H} (hφ : InLerayRange P φ) (b : H) :
    ⟪φ, P b⟫_ℝ = ⟪φ, b⟫_ℝ := by
  calc
    ⟪φ, P b⟫_ℝ = ⟪P φ, b⟫_ℝ := (h_symm φ b).symm
    _ = ⟪φ, b⟫_ℝ := by rw [leray_fixes_range h_idem hφ]

/-- 3. Helmholtz-Hodge gradient remainder `b - P b` is strictly orthogonal to `range(P)`. -/
theorem gradient_remainder_orthogonal_to_leray_range {P : H → H}
    (h_idem : ∀ v : H, P (P v) = P v)
    (h_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {φ : H} (hφ : InLerayRange P φ) (b : H) :
    ⟪φ, b - P b⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_leray_eq_inner_of_range h_idem h_symm hφ b, sub_self]

end HilbertBridge

/-- 4. Non-trivial 3D Fourier-mode Leray witness at wavevector `k = (1, 0, 0)`:
    `P_k(v_0, v_1, v_2) = (0, v_1, v_2)`. -/
abbrev Mode3R := EuclideanSpace ℝ (Fin 3)

noncomputable def wavevectorK100 : Mode3R :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)

noncomputable def lerayModeK100 (v : Mode3R) : Mode3R :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 0 else v.ofLp i)

theorem lerayModeK100_idem (v : Mode3R) :
    lerayModeK100 (lerayModeK100 v) = lerayModeK100 v := by
  ext i
  fin_cases i <;> simp [lerayModeK100]

theorem lerayModeK100_symm (x y : Mode3R) :
    ⟪lerayModeK100 x, y⟫_ℝ = ⟪x, lerayModeK100 y⟫_ℝ := by
  simp [PiLp.inner_apply, lerayModeK100, Fin.sum_univ_three]

theorem lerayModeK100_solenoidal (v : Mode3R) :
    ⟪wavevectorK100, lerayModeK100 v⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, wavevectorK100, lerayModeK100]

noncomputable def witnessRawForce : Mode3R :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 3 else if i = 1 then 4 else -5)

theorem witness_lerayModeK100_nontrivial :
    lerayModeK100 witnessRawForce ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : Mode3R => v.ofLp 1) h
  simp [lerayModeK100, witnessRawForce] at h1

#print axioms leray_fixes_range
#print axioms inner_leray_eq_inner_of_range
#print axioms gradient_remainder_orthogonal_to_leray_range
#print axioms lerayModeK100_idem
#print axioms lerayModeK100_symm
#print axioms lerayModeK100_solenoidal
#print axioms witness_lerayModeK100_nontrivial

end Sintiez.LerayBridge
