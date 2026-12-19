import Mathlib.Topology.Instances.ENNReal.Lemmas
import NavierStokesMathlib.Layer3_ConformalRegularity.CantorLimit.WeakPDESolutionLimit

/-!
# Direction 32: Galerkin Weak PDE Limit <-> Solenoidal Curl Graph Mollification
Constructive bridge connecting `NavierStokesWeakPDELimit.GalerkinToWeakPDESystem`
with the `Tendsto ... atTop (nhds 0)` mollifier radius vanishing law
(`Breakdown.Coercive.Internal.CurlGraphMollify.tendsto_inv_succ`).
-/

namespace Sintiez.GalerkinCurlMollifyBridge

open Filter Topology NavierStokesWeakPDELimit

noncomputable def mollifierRadiusENNReal (k : ℕ) : ENNReal :=
  ((k + 1 : ℕ) : ENNReal)⁻¹

noncomputable def mollifierRadiusReal (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k : ℝ) + 1)

theorem mollifierRadiusENNReal_tendsto_zero :
    Tendsto mollifierRadiusENNReal atTop (nhds 0) := by
  unfold mollifierRadiusENNReal
  exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

theorem mollifierRadiusENNReal_eq_ofReal (k : ℕ) :
    mollifierRadiusENNReal k = ENNReal.ofReal (mollifierRadiusReal k) := by
  unfold mollifierRadiusENNReal mollifierRadiusReal
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one, one_div,
    ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]

theorem galerkin_limit_from_curl_mollifier_bound
    (timeTermN viscTermN nonlinMainN nonlinTailN : ℕ → ℝ)
    (timeTermLim viscTermLim nonlinMainLim C : ℝ)
    (h_eq : ∀ N : ℕ, timeTermN N + viscTermN N + (nonlinMainN N + nonlinTailN N) = 0)
    (h_time : Tendsto timeTermN atTop (nhds timeTermLim))
    (h_visc : Tendsto viscTermN atTop (nhds viscTermLim))
    (h_main : Tendsto nonlinMainN atTop (nhds nonlinMainLim))
    (h_tail_bound : ∀ k : ℕ, |nonlinTailN k| ≤ C * mollifierRadiusReal k) :
    timeTermLim + viscTermLim + nonlinMainLim = 0 := by
  have h_upper : Tendsto (fun k : ℕ => C * mollifierRadiusReal k) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => C * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_nat_add_one
    simpa [mollifierRadiusReal] using h1
  have h_lower : Tendsto (fun k : ℕ => -(C * mollifierRadiusReal k)) atTop (nhds 0) := by
    simpa using h_upper.neg
  have h_tail_zero : Tendsto nonlinTailN atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower h_upper
      (fun k => (abs_le.mp (h_tail_bound k)).1)
      (fun k => (abs_le.mp (h_tail_bound k)).2)
  let sys : GalerkinToWeakPDESystem := {
    timeTermN := timeTermN
    timeTermLim := timeTermLim
    viscTermN := viscTermN
    viscTermLim := viscTermLim
    nonlinTermN := fun N => nonlinMainN N + nonlinTailN N
    nonlinTermLim := nonlinMainLim
    h_galerkin_eq := h_eq
    subseq := id
    h_time_tendsto := h_time
    h_visc_tendsto := h_visc
    nonlinMainN := nonlinMainN
    nonlinMainLim := nonlinMainLim
    nonlinTailN := nonlinTailN
    h_nonlin_split := fun _ => rfl
    h_main_tendsto := h_main
    h_tail_vanishes := h_tail_zero
  }
  exact galerkin_cantor_limit_satisfies_weak_pde sys rfl

theorem witness_galerkin_curl_mollify_bridge :
    ∃ (C : ℝ), 0 < C ∧
      Tendsto mollifierRadiusENNReal atTop (nhds 0) ∧
      (1 : ℝ) + (-1 : ℝ) + (0 : ℝ) = 0 := by
  refine ⟨1, zero_lt_one, mollifierRadiusENNReal_tendsto_zero, ?_⟩
  exact galerkin_limit_from_curl_mollifier_bound
    (fun _ => 1)
    (fun k => -1 - mollifierRadiusReal k)
    (fun _ => 0)
    mollifierRadiusReal
    1 (-1) 0 1
    (fun k => by unfold mollifierRadiusReal; ring)
    tendsto_const_nhds
    (by simpa [mollifierRadiusReal] using Filter.Tendsto.sub (tendsto_const_nhds (x := (-1 : ℝ))) tendsto_inv_nat_add_one)
    tendsto_const_nhds
    (fun k => by
      unfold mollifierRadiusReal
      have hp : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      rw [abs_of_nonneg hp, one_mul])

#print axioms mollifierRadiusENNReal_tendsto_zero
#print axioms mollifierRadiusENNReal_eq_ofReal
#print axioms galerkin_limit_from_curl_mollifier_bound
#print axioms witness_galerkin_curl_mollify_bridge

end Sintiez.GalerkinCurlMollifyBridge