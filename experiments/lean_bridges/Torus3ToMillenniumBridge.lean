import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Direction 1: Formal interface_bridge (Torus3 <-> Millennium)
Constructive isomorphism between coordinate spaces and equivalence of periodicity
conditions across NavierStokesMathlib, NavierStokesAndEuler, and LeanMillenniumPrizeProblems.
-/

namespace Sintiez.Torus3Bridge

abbrev Vec3 := Fin 3 → ℝ
abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

def Cube3 (L : ℝ) : Set Vec3 :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc 0 L}

def IsOnePeriodic {α : Sort*} (f : Euc3 → α) : Prop :=
  ∀ (x : Euc3) (i : Fin 3), f (x + EuclideanSpace.single i 1) = f x

def IsIntPeriodic {α : Sort*} (f : Euc3 → α) : Prop :=
  ∀ (x : Euc3) (i : Fin 3) (n : ℤ), f (x + (n : ℝ) • EuclideanSpace.single i 1) = f x

def IsLatticePeriodicVec3 {α : Sort*} (L : ℝ) (g : Vec3 → α) : Prop :=
  ∀ (x : Vec3) (i : Fin 3) (n : ℤ),
    g (Function.update x i (x i + (n : ℝ) * L)) = g x

noncomputable def vec3ToEuc3Equiv : Vec3 ≃ₗ[ℝ] Euc3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm

theorem mem_cube3_one_iff (x : Vec3) :
    x ∈ Cube3 1 ↔ ∀ i : Fin 3, 0 ≤ vec3ToEuc3Equiv x i ∧ vec3ToEuc3Equiv x i ≤ 1 := by
  rfl

theorem isOnePeriodic_iff_isIntPeriodic {α : Sort*} (f : Euc3 → α) :
    IsOnePeriodic f ↔ IsIntPeriodic f := by
  constructor
  · intro h1 x i n
    induction n using Int.induction_on with
    | zero =>
      simp
    | succ k ih =>
      have hstep :
          x + (((k + 1 : ℤ) : ℝ) • EuclideanSpace.single i (1 : ℝ)) =
            (x + ((k : ℤ) : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [hstep, h1, ih]
    | pred k ih =>
      have hstep :
          (x + (((-k - 1 : ℤ) : ℝ) • EuclideanSpace.single i (1 : ℝ))) +
              EuclideanSpace.single i 1 =
            x + ((-k : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [← h1 (x + (((-k - 1 : ℤ) : ℝ) • EuclideanSpace.single i (1 : ℝ))) i, hstep, ih]
  · intro hint x i
    simpa using hint x i 1

theorem interface_bridge_periodic_unit_cube {α : Sort*} (f : Euc3 → α) :
    IsOnePeriodic f ↔ IsLatticePeriodicVec3 1 (fun x : Vec3 => f (vec3ToEuc3Equiv x)) := by
  rw [isOnePeriodic_iff_isIntPeriodic]
  constructor
  · intro hint x i n
    dsimp only
    have hvec :
        vec3ToEuc3Equiv (Function.update x i (x i + (n : ℝ) * 1)) =
          vec3ToEuc3Equiv x + (n : ℝ) • EuclideanSpace.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [vec3ToEuc3Equiv]
      · simp [vec3ToEuc3Equiv, hji]
    rw [hvec]
    exact hint (vec3ToEuc3Equiv x) i n
  · intro hlat y i n
    let x : Vec3 := vec3ToEuc3Equiv.symm y
    have hy : vec3ToEuc3Equiv x = y := vec3ToEuc3Equiv.apply_symm_apply y
    rw [← hy]
    have hvec :
        vec3ToEuc3Equiv x + (n : ℝ) • EuclideanSpace.single i 1 =
          vec3ToEuc3Equiv (Function.update x i (x i + (n : ℝ) * 1)) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [vec3ToEuc3Equiv]
      · simp [vec3ToEuc3Equiv, hji]
    rw [hvec]
    exact hlat x i n

noncomputable def witnessOscillatingField (x : Euc3) : Euc3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Real.cos (2 * Real.pi * x.ofLp 0) else 0)

theorem witness_oscillating_isOnePeriodic : IsOnePeriodic witnessOscillatingField := by
  intro x i
  ext j
  simp only [witnessOscillatingField]
  fin_cases i <;> fin_cases j <;> simp
  have harg : 2 * Real.pi * (x.ofLp 0 + 1) = 2 * Real.pi * x.ofLp 0 + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

theorem witness_oscillating_nontrivial :
    witnessOscillatingField 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Euc3 => v.ofLp 0) h
  simp [witnessOscillatingField] at h0

#print axioms isOnePeriodic_iff_isIntPeriodic
#print axioms interface_bridge_periodic_unit_cube
#print axioms witness_oscillating_isOnePeriodic
#print axioms witness_oscillating_nontrivial

end Sintiez.Torus3Bridge
