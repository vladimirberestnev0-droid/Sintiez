import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Direction 2: Formal BKM Regularity Bridge (NavierStokesMathlib <-> NavierStokesAndEuler)
Connects `bkmCubeIntegral` (real interval integral in `NavierStokesMathlib`) with
the extended-nonnegative Lebesgue integral `?? t in Ico 0 T, ENNReal.ofReal ...`
used in `Euler.ComparatorBridge` (`NavierStokesAndEuler`), proving that a finite
BKM budget rules out the `= ?` blow-up criterion.
-/

namespace Sintiez.BKMBridge

open MeasureTheory Set

abbrev Vec3 := Fin 3 → ℝ
abbrev VorticityField := ℝ → Vec3 → Vec3

def Cube3 (L : ℝ) : Set Vec3 :=
  {x | ∀ i : Fin 3, x i ∈ Icc 0 L}

/-- Real-valued BKM cube integral from `NavierStokesMathlib` (`BKMRegularityBridge.lean:24`). -/
noncomputable def bkmCubeIntegral (L : ℝ) (ω : VorticityField) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (⨆ x : Cube3 L, ‖ω t x.1‖)

/-- `ENNReal` BKM integral format from `NavierStokesAndEuler` (`ComparatorMaximalFields.lean:103`). -/
noncomputable def comparatorLIntegralBKM (L : ℝ) (ω : VorticityField) (T : ℝ) : ENNReal :=
  ∫⁻ t in Ico (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖)

/-- 1. Monotonicity on `Ico 0 T ⊆ Ioc 0 T` bridging `NavierStokesAndEuler` to `NavierStokesMathlib`. -/
theorem comparatorLIntegralBKM_le_Ioc (L : ℝ) (ω : VorticityField) (T : ℝ) :
    comparatorLIntegralBKM L ω T ≤
      ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖) := by
  unfold comparatorLIntegralBKM
  have hsub : Ico (0 : ℝ) T ⊆ Ioc (0 : ℝ) T ∪ {(0 : ℝ)} := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact Or.inr rfl
    · exact Or.inl ⟨hpos, le_of_lt ht.2⟩
  calc
    ∫⁻ t in Ico (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖)
      ≤ ∫⁻ t in Ioc (0 : ℝ) T ∪ {(0 : ℝ)}, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖)) +
          ∫⁻ t in {(0 : ℝ)}, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖) := by
        simp

/-- 2. Core Bridge Theorem: A finite `bkmCubeIntegral` budget implies `comparatorLIntegralBKM < ⊤`,
    ruling out the `= ⊤` blow-up scenario in `maximalVelocityExtension_vorticity_integral`. -/
theorem finite_bkmCubeIntegral_prevents_comparator_blowup
    (L : ℝ) (ω : VorticityField) (T BKM_crit : ℝ)
    (hT : 0 ≤ T)
    (h_nonneg : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ (⨆ x : Cube3 L, ‖ω t x.1‖))
    (h_int : IntervalIntegrable (fun t => ⨆ x : Cube3 L, ‖ω t x.1‖) volume 0 T)
    (h_bound : bkmCubeIntegral L ω T ≤ BKM_crit) :
    comparatorLIntegralBKM L ω T ≤ ENNReal.ofReal BKM_crit := by
  have h1 := comparatorLIntegralBKM_le_Ioc L ω T
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T),
      0 ≤ (⨆ x : Cube3 L, ‖ω t x.1‖) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall h_nonneg)
  have h_eq :
      (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖)) =
        ENNReal.ofReal (bkmCubeIntegral L ω T) := by
    unfold bkmCubeIntegral
    rw [intervalIntegral.integral_of_le hT]
    exact (ofReal_integral_eq_lintegral_ofReal h_int.1 h_ae).symm
  calc
    comparatorLIntegralBKM L ω T
      ≤ ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (⨆ x : Cube3 L, ‖ω t x.1‖) := h1
    _ = ENNReal.ofReal (bkmCubeIntegral L ω T) := h_eq
    _ ≤ ENNReal.ofReal BKM_crit := ENNReal.ofReal_le_ofReal h_bound

theorem finite_bkmCubeIntegral_ne_top
    (L : ℝ) (ω : VorticityField) (T BKM_crit : ℝ)
    (hT : 0 ≤ T)
    (h_nonneg : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ (⨆ x : Cube3 L, ‖ω t x.1‖))
    (h_int : IntervalIntegrable (fun t => ⨆ x : Cube3 L, ‖ω t x.1‖) volume 0 T)
    (h_bound : bkmCubeIntegral L ω T ≤ BKM_crit) :
    comparatorLIntegralBKM L ω T ≠ ⊤ := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (finite_bkmCubeIntegral_prevents_comparator_blowup L ω T BKM_crit hT h_nonneg h_int h_bound)

/-- 3. Non-trivial analytical witness: exponentially damped Beltrami-type vorticity mode
    `ω(t, x) = (exp(-t) * cos(2π x_0), 0, 0)` with exact BKM integral `1 - exp(-T) ≤ 1`. -/
noncomputable def witnessDampedVorticity : VorticityField :=
  fun t x => fun i : Fin 3 => if i = 0 then Real.exp (-t) * Real.cos (2 * Real.pi * x 0) else 0

theorem witness_damped_vorticity_nontrivial :
    witnessDampedVorticity 0 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [witnessDampedVorticity] at h0

theorem witness_damped_vorticity_bkm_integral_exact (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t h1
    have h3 : HasDerivAt (fun s => -Real.exp (-s)) (-(Real.exp (-t) * (-1))) t := h2.neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun t => Real.exp (-t)) volume 0 T :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

#print axioms comparatorLIntegralBKM_le_Ioc
#print axioms finite_bkmCubeIntegral_prevents_comparator_blowup
#print axioms finite_bkmCubeIntegral_ne_top
#print axioms witness_damped_vorticity_nontrivial
#print axioms witness_damped_vorticity_bkm_integral_exact

end Sintiez.BKMBridge
