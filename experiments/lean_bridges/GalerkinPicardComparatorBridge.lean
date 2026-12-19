import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Direction 5: Galerkin ODE Cross-Compilation Bridge
Connects globally Lipschitz autonomous flows (`NavierStokesAndEuler` / `BoundedLipschitzFlow`)
with local ball-bounded/ball-Lipschitz `GalerkinConformalVectorField` (`NavierStokesMathlib` /
`GalerkinExistence.lean`), and constructs a non-trivial 2-mode viscous ODE witness.
-/

namespace Sintiez.GalerkinBridge

abbrev GalerkinSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `GalerkinConformalVectorField` from `NavierStokesMathlib` (`GalerkinExistence.lean:21`). -/
structure GalerkinConformalVectorField (N : ℕ) (F : GalerkinSpace N → GalerkinSpace N) : Prop where
  bounded_on_ball : ∀ (ω0 : GalerkinSpace N) (R : ℝ), 0 < R →
    ∃ M : NNReal, ∀ ω ∈ Metric.closedBall ω0 R, ‖F ω‖ ≤ M
  lipschitz_on_ball : ∀ (ω0 : GalerkinSpace N) (R : ℝ), 0 < R →
    ∃ K : NNReal, LipschitzOnWith K F (Metric.closedBall ω0 R)

/-- 1. Constructive embedding: any globally Lipschitz vector field (`NavierStokesAndEuler` flow format)
    satisfies `GalerkinConformalVectorField` with explicit ball bound `M = ‖F ω0‖ + K * R`. -/
theorem lipschitzWith_implies_galerkinConformalVectorField
    (N : ℕ) (F : GalerkinSpace N → GalerkinSpace N)
    (K : NNReal) (hLip : LipschitzWith K F) :
    GalerkinConformalVectorField N F := by
  refine ⟨?_, ?_⟩
  · intro ω0 R hR
    let M_real : ℝ := ‖F ω0‖ + (K : ℝ) * R
    have hM_nonneg : 0 ≤ M_real := by
      dsimp [M_real]
      positivity
    refine ⟨⟨M_real, hM_nonneg⟩, ?_⟩
    intro ω hω
    rw [Metric.mem_closedBall, dist_eq_norm] at hω
    have h_diff : ‖F ω - F ω0‖ ≤ (K : ℝ) * ‖ω - ω0‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul ω ω0
    have h_kr : (K : ℝ) * ‖ω - ω0‖ ≤ (K : ℝ) * R :=
      mul_le_mul_of_nonneg_left hω K.coe_nonneg
    calc
      ‖F ω‖ = ‖(F ω - F ω0) + F ω0‖ := by
        congr 1
        abel
      _ ≤ ‖F ω - F ω0‖ + ‖F ω0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * R + ‖F ω0‖ := by linarith
      _ = M_real := by dsimp [M_real]; ring
  · intro ω0 R _hR
    exact ⟨K, hLip.lipschitzOnWith⟩

/-- 2. Linear viscous Galerkin operator on `GalerkinSpace 2` with eigenvalues `λ_0 = 1, λ_1 = 4`. -/
noncomputable def linearGalerkinOp2 (nu : ℝ) (w : GalerkinSpace 2) : GalerkinSpace 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -nu * w.ofLp 0 else -(4 * nu) * w.ofLp 1)

/-- 3. Non-trivial 2-mode analytical trajectory `w(t) = (exp(-ν t), (1/2) * exp(-4 ν t))`. -/
noncomputable def witnessTwoModeTrajectory (nu t : ℝ) : GalerkinSpace 2 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then Real.exp (-nu * t) else (1 / 2 : ℝ) * Real.exp (-(4 * nu) * t))

theorem witness_two_mode_nontrivial (nu : ℝ) :
    witnessTwoModeTrajectory nu 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : GalerkinSpace 2 => v.ofLp 0) h
  simp [witnessTwoModeTrajectory] at h0

theorem witness_two_mode_component0_hasDerivAt (nu t : ℝ) :
    HasDerivAt (fun s => (witnessTwoModeTrajectory nu s).ofLp 0)
      ((linearGalerkinOp2 nu (witnessTwoModeTrajectory nu t)).ofLp 0) t := by
  have h_lin : HasDerivAt (fun s : ℝ => -nu * s) (-nu) t := by
    simpa using (hasDerivAt_id t).const_mul (-nu)
  have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-nu * s)) (Real.exp (-nu * t) * (-nu)) t :=
    (Real.hasDerivAt_exp (-nu * t)).comp t h_lin
  have h_fn : (fun s => (witnessTwoModeTrajectory nu s).ofLp 0) = (fun s => Real.exp (-nu * s)) := by
    ext s
    simp [witnessTwoModeTrajectory]
  rw [h_fn]
  convert h_exp using 1
  simp [linearGalerkinOp2, witnessTwoModeTrajectory]
  ring

theorem witness_two_mode_component1_hasDerivAt (nu t : ℝ) :
    HasDerivAt (fun s => (witnessTwoModeTrajectory nu s).ofLp 1)
      ((linearGalerkinOp2 nu (witnessTwoModeTrajectory nu t)).ofLp 1) t := by
  have h_lin : HasDerivAt (fun s : ℝ => -(4 * nu) * s) (-(4 * nu)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(4 * nu))
  have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-(4 * nu) * s))
      (Real.exp (-(4 * nu) * t) * (-(4 * nu))) t :=
    (Real.hasDerivAt_exp (-(4 * nu) * t)).comp t h_lin
  have h_scaled := h_exp.const_mul (1 / 2 : ℝ)
  have h_fn :
      (fun s => (witnessTwoModeTrajectory nu s).ofLp 1) =
        (fun s => (1 / 2 : ℝ) * Real.exp (-(4 * nu) * s)) := by
    ext s
    simp [witnessTwoModeTrajectory]
  rw [h_fn]
  have h_eq_d :
      (1 / 2 : ℝ) * (Real.exp (-(4 * nu) * t) * -(4 * nu)) =
        (linearGalerkinOp2 nu (witnessTwoModeTrajectory nu t)).ofLp 1 := by
    simp [linearGalerkinOp2, witnessTwoModeTrajectory]
    ring
  rwa [h_eq_d] at h_scaled

#print axioms lipschitzWith_implies_galerkinConformalVectorField
#print axioms witness_two_mode_nontrivial
#print axioms witness_two_mode_component0_hasDerivAt
#print axioms witness_two_mode_component1_hasDerivAt

end Sintiez.GalerkinBridge
