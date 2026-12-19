import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import NavierStokesMathlib.Layer1_Foundations.GeometryAndPoincare.Cube3PoincareClosed

/-!
# Direction 35: Formal interface_bridge (4D Cylinder [0, 1] × Cube3 1 Measurable Change of Variables & Fubini Reduction)
Constructive bridge linking `NavierStokesCube3PoincareClosed.measurable_prodToCube`
and `volume_preserving_cubeToProd` with the time-periodic fractional-part measurable map
`fractTimeSpace` (`Breakdown.Coercive.Internal.SolenoidalPart.measurable_fractPair`),
reducing Euclidean $L^2$ cylinder integrals via `MeasureTheory.integral_prod` to
iterated 1D integrals over `[0, 1]`.
-/

namespace Sintiez.Cube3SolenoidalMeasurabilityBridge

open Real MeasureTheory Set NavierStokesCube3PoincareClosed

/-- Euclidean squared norm `∑ i : Fin 3, (v i)^2` on `Vec3 = Fin 3 → ℝ`
    (matching the pointwise kinetic/vorticity density in `Cube3PoincareClosed`). -/
def euclidNormSq3 (v : Vec3) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Mirror of `Breakdown.Coercive.Internal.SolenoidalPart.measurable_fractPair`
    acting on time-space coordinates `ℝ × Vec3`. -/
noncomputable def fractTimeSpace (z : ℝ × Vec3) : ℝ × Vec3 :=
  (Int.fract z.1, z.2)

theorem measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have h : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := by
    funext x
    rfl
  rw [h]
  exact measurable_id.sub (measurable_from_top.comp (Monotone.measurable Int.floor_mono))

theorem measurable_fractTimeSpace : Measurable fractTimeSpace :=
  (measurable_fract_real.comp measurable_fst).prodMk measurable_snd

/-- 4D measurable coordinate map from `(τ, (x₀, (x₁, x₂)))` to `ℝ × Vec3`,
    unifying time-slicing with `NavierStokesCube3PoincareClosed.prodToCube`. -/
def spaceTimeProdToCube (q : ℝ × (ℝ × CrossSection)) : ℝ × Vec3 :=
  (q.1, prodToCube q.2)

def spaceTimeCubeToProd (z : ℝ × Vec3) : ℝ × (ℝ × CrossSection) :=
  (z.1, cubeToProd z.2)

theorem measurable_spaceTimeProdToCube : Measurable spaceTimeProdToCube :=
  measurable_fst.prodMk (measurable_prodToCube.comp measurable_snd)

theorem measurable_spaceTimeCubeToProd : Measurable spaceTimeCubeToProd :=
  measurable_fst.prodMk (measurable_cubeToProd.comp measurable_snd)

/-- Composition of the 4D product-to-cube map with time-periodic fractional wrapping
    is jointly measurable. -/
theorem measurable_fract_spaceTimeProdToCube :
    Measurable (fun q : ℝ × (ℝ × CrossSection) => fractTimeSpace (spaceTimeProdToCube q)) :=
  measurable_fractTimeSpace.comp measurable_spaceTimeProdToCube

/-- Measure preservation on the unit 4D space-time cylinder `[0, 1] × Cube3 1`. -/
theorem volume_preserving_spaceTimeCubeToProd :
    MeasurePreserving spaceTimeCubeToProd
      ((volume : Measure (ℝ × Vec3)).restrict ((Icc (0 : ℝ) 1) ×ˢ Cube3 1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod
        ((volume.restrict (Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))))) := by
  have h_full :
      MeasurePreserving spaceTimeCubeToProd
        (volume : Measure (ℝ × Vec3))
        ((volume : Measure ℝ).prod
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod volume_preserving_cubeToProd
  have h_pre :
      spaceTimeCubeToProd ⁻¹' ((Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)))) =
        (Icc (0 : ℝ) 1) ×ˢ Cube3 1 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, spaceTimeCubeToProd, cubeToProd, mem_Cube3_iff]
  have h_mset :
      MeasurableSet ((Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)))) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have h_res := h_full.restrict_preimage h_mset
  rw [h_pre] at h_res
  simp_rw [← Measure.prod_restrict] at h_res
  exact h_res

/-- Bridge Theorem 35 (Change of Variables + Fubini Reduction via `MeasureTheory.integral_prod`):
    Reduces the 4D Euclidean $L^2$ energy integral over `[0, 1] × Cube3 1` for a time-wrapped
    field `X (Int.fract t) x` to an iterated integral over `t, x₀, x₁, x₂ ∈ [0, 1]`. -/
theorem spaceTimeCube_l2_eq_iterated_integral
    (X : ℝ → Vec3 → Vec3)
    (h_int : Integrable (fun q : ℝ × (ℝ × CrossSection) => euclidNormSq3 (X (Int.fract q.1) (prodToCube q.2)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod
        ((volume.restrict (Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))))))
    (h_int_t : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Integrable (fun r : ℝ × CrossSection => euclidNormSq3 (X (Int.fract t) (prodToCube r)))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))))
    (h_int_tx0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ∀ᵐ x₀ ∂(volume.restrict (Icc (0 : ℝ) 1)),
        Integrable (fun y : CrossSection => euclidNormSq3 (X (Int.fract t) ![x₀, y.1, y.2]))
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    (∫ z : ℝ × Vec3 in (Icc (0 : ℝ) 1) ×ˢ Cube3 1, euclidNormSq3 (X (Int.fract z.1) z.2)) =
      ∫ t : ℝ in Icc (0 : ℝ) 1,
        ∫ x₀ : ℝ in Icc (0 : ℝ) 1,
          ∫ x₁ : ℝ in Icc (0 : ℝ) 1,
            ∫ x₂ : ℝ in Icc (0 : ℝ) 1,
              euclidNormSq3 (X (Int.fract t) ![x₀, x₁, x₂]) := by
  have h_emb : MeasurableEmbedding spaceTimeCubeToProd := by
    let e : (ℝ × Vec3) ≃ᵐ (ℝ × (ℝ × CrossSection)) := {
      toFun := spaceTimeCubeToProd
      invFun := spaceTimeProdToCube
      left_inv := fun z => by
        rcases z with ⟨t, x⟩
        simp [spaceTimeCubeToProd, spaceTimeProdToCube, cubeToProd_left_inv]
      right_inv := fun q => by
        rcases q with ⟨t, p⟩
        simp [spaceTimeCubeToProd, spaceTimeProdToCube, cubeToProd_right_inv]
      measurable_toFun := measurable_spaceTimeCubeToProd
      measurable_invFun := measurable_spaceTimeProdToCube
    }
    exact e.measurableEmbedding
  have h_comp := volume_preserving_spaceTimeCubeToProd.integral_comp h_emb
    (fun q : ℝ × (ℝ × CrossSection) => euclidNormSq3 (X (Int.fract q.1) (prodToCube q.2)))
  have h_simp :
      (fun z : ℝ × Vec3 => euclidNormSq3 (X (Int.fract (spaceTimeCubeToProd z).1) (prodToCube (spaceTimeCubeToProd z).2))) =
        (fun z : ℝ × Vec3 => euclidNormSq3 (X (Int.fract z.1) z.2)) := by
    funext z
    simp [spaceTimeCubeToProd, cubeToProd_left_inv]
  rw [h_simp] at h_comp
  rw [h_comp, MeasureTheory.integral_prod _ h_int]
  refine integral_congr_ae ?_
  filter_upwards [h_int_t, h_int_tx0] with t ht htx0
  rw [MeasureTheory.integral_prod _ ht]
  refine integral_congr_ae ?_
  filter_upwards [htx0] with x₀ hx₀
  exact MeasureTheory.integral_prod _ hx₀

/-- Non-trivial space-time witness: `X τ x = (τ, x₁, 0)` depends genuinely on both
    `Int.fract t` and spatial coordinate `x₁` via `prodToCube`, yielding `∫ (τ² + x₁²) = 2/3`. -/
theorem witness_cube3_spaceTime_fubini_bridge :
    let X : ℝ → Vec3 → Vec3 := fun τ x => ![τ, x 1, 0]
    (∫ z : ℝ × Vec3 in (Icc (0 : ℝ) 1) ×ˢ Cube3 1, euclidNormSq3 (X (Int.fract z.1) z.2)) = 2 / 3 := by
  intro X
  let μ1 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
  have h_mu1_real : μ1.real univ = 1 := by
    simp [μ1, Measure.real_def]
  have h_const_Icc : ∀ c : ℝ, (∫ _ : ℝ in Icc (0 : ℝ) 1, c) = c := by
    intro c
    rw [setIntegral_const, smul_eq_mul]
    simp [Measure.real_def]
  have h_ae_fract : ∀ᵐ t ∂μ1, Int.fract t = t := by
    have h_eq : μ1 = volume.restrict (Ico (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ico_ae_eq_Icc.symm
    rw [h_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact Int.fract_eq_self.mpr ht
  have h_sq_int : Integrable (fun s : ℝ => s ^ 2) μ1 :=
    (continuous_pow 2).continuousOn.integrableOn_Icc
  have h_sq_val : (∫ s : ℝ in Icc (0 : ℝ) 1, s ^ 2) = 1 / 3 := by
    rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have h_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      intro t _
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h_slope : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ,
          h⁻¹ • ((t + h) ^ 3 / 3 - t ^ 3 / 3) = t ^ 2 + t * h + h ^ 2 / 3 := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hne : h ≠ 0 := hh
        rw [smul_eq_mul]
        field_simp
        ring
      rw [Filter.tendsto_congr' h_slope]
      have h_cont : Continuous (fun h : ℝ => t ^ 2 + t * h + h ^ 2 / 3) := by fun_prop
      have h_lim : Filter.Tendsto (fun h : ℝ => t ^ 2 + t * h + h ^ 2 / 3) (nhdsWithin 0 {0}ᶜ)
          (nhds (t ^ 2 + t * 0 + 0 ^ 2 / 3)) :=
        h_cont.continuousWithinAt
      simpa using h_lim
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  have h_int : Integrable (fun q : ℝ × (ℝ × CrossSection) => euclidNormSq3 (X (Int.fract q.1) (prodToCube q.2)))
      (μ1.prod (μ1.prod (μ1.prod μ1))) := by
    have h_dom : Integrable (fun _ : ℝ × (ℝ × CrossSection) => (2 : ℝ)) (μ1.prod (μ1.prod (μ1.prod μ1))) :=
      integrable_const 2
    refine h_dom.mono' ?_ ?_
    · have hm : Measurable (fun q : ℝ × (ℝ × CrossSection) => euclidNormSq3 (X (Int.fract q.1) (prodToCube q.2))) := by
        have h_eq : (fun q : ℝ × (ℝ × CrossSection) => euclidNormSq3 (X (Int.fract q.1) (prodToCube q.2))) =
            fun q => (Int.fract q.1) ^ 2 + q.2.2.1 ^ 2 := by
          funext q
          simp [X, euclidNormSq3, prodToCube, Fin.sum_univ_three]
        rw [h_eq]
        exact ((measurable_fract_real.comp measurable_fst).pow_const 2).add
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).pow_const 2)
      exact hm.aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h_ae_fract,
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Icc)))] with q hq hx1
      have ht_mem : q.1 ∈ Icc (0 : ℝ) 1 := by
        have h0 := Int.fract_nonneg q.1
        have h1 := Int.fract_lt_one q.1
        rw [hq] at h0 h1
        exact ⟨h0, le_of_lt h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold euclidNormSq3; positivity)]
      simp only [X, euclidNormSq3, prodToCube, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hq]
      nlinarith [ht_mem.1, ht_mem.2, hx1.1, hx1.2]
  have h_int_t : ∀ᵐ t ∂μ1,
      Integrable (fun r : ℝ × CrossSection => euclidNormSq3 (X (Int.fract t) (prodToCube r)))
        (μ1.prod (μ1.prod μ1)) :=
    h_int.prod_right_ae
  have h_int_tx0 : ∀ᵐ t ∂μ1, ∀ᵐ x₀ ∂μ1,
      Integrable (fun y : CrossSection => euclidNormSq3 (X (Int.fract t) ![x₀, y.1, y.2]))
        (μ1.prod μ1) := by
    filter_upwards [h_int_t] with t ht
    have h_eq_fn : (fun r : ℝ × CrossSection => euclidNormSq3 (X (Int.fract t) (prodToCube r))) =
        fun r => euclidNormSq3 (X (Int.fract t) ![r.1, r.2.1, r.2.2]) := rfl
    rw [h_eq_fn] at ht
    exact ht.prod_right_ae
  rw [spaceTimeCube_l2_eq_iterated_integral X h_int h_int_t h_int_tx0]
  have h_eval : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ x₀ : ℝ in Icc (0 : ℝ) 1,
        ∫ x₁ : ℝ in Icc (0 : ℝ) 1,
          ∫ x₂ : ℝ in Icc (0 : ℝ) 1,
            euclidNormSq3 (X (Int.fract t) ![x₀, x₁, x₂])) =
      (Int.fract t) ^ 2 + 1 / 3 := by
    intro t _
    have h_inner : ∀ x₀ x₁ : ℝ,
        (∫ x₂ : ℝ in Icc (0 : ℝ) 1, euclidNormSq3 (X (Int.fract t) ![x₀, x₁, x₂])) =
          (Int.fract t) ^ 2 + x₁ ^ 2 := by
      intro x₀ x₁
      have h_eq_c : (fun _ : ℝ => (Int.fract t) ^ 2 + x₁ ^ 2) =
          (fun x₂ : ℝ => euclidNormSq3 (X (Int.fract t) ![x₀, x₁, x₂])) := by
        funext x₂
        simp [X, euclidNormSq3, Fin.sum_univ_three]
      rw [← h_eq_c, h_const_Icc]
    simp_rw [h_inner]
    have h_x1 : (∫ x₁ : ℝ in Icc (0 : ℝ) 1, ((Int.fract t) ^ 2 + x₁ ^ 2)) =
        (Int.fract t) ^ 2 + 1 / 3 := by
      rw [integral_add (integrable_const _) h_sq_int, h_const_Icc, h_sq_val]
    simp_rw [h_x1, h_const_Icc]
  rw [setIntegral_congr_fun measurableSet_Icc h_eval]
  have h_t_eq : (fun t : ℝ => (Int.fract t) ^ 2 + 1 / 3) =ᵐ[μ1] (fun t : ℝ => t ^ 2 + 1 / 3) := by
    filter_upwards [h_ae_fract] with t ht
    rw [ht]
  rw [integral_congr_ae h_t_eq, integral_add h_sq_int (integrable_const _), h_sq_val, h_const_Icc]
  norm_num

#print axioms measurable_fract_spaceTimeProdToCube
#print axioms volume_preserving_spaceTimeCubeToProd
#print axioms spaceTimeCube_l2_eq_iterated_integral
#print axioms witness_cube3_spaceTime_fubini_bridge

end Sintiez.Cube3SolenoidalMeasurabilityBridge