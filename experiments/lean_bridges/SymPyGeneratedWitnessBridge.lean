import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Directions 81-86: SymPy-Synthesized Anti-Vacuum Witness Verified in Lean 4
Auto-generated from symbolic ODE check (`df/dt + 2*f = 0`, `f(0) = 1 != 0`)
and verified end-to-end via the live Python <-> Lean 4 frontend bridge.
-/

namespace Sintiez.SymPyWitnessBridge

noncomputable def sympyDecayWitness (t : ℝ) : ℝ :=
  Real.exp (-(2 : ℝ) * t)

theorem sympy_witness_nontrivial_initial :
    sympyDecayWitness 0 ≠ 0 := by
  unfold sympyDecayWitness
  simp

theorem sympy_witness_hasDerivAt (t : ℝ) :
    HasDerivAt sympyDecayWitness (-(2 : ℝ) * sympyDecayWitness t) t := by
  unfold sympyDecayWitness
  have h1 : HasDerivAt (fun s : ℝ => -(2 : ℝ) * s) (-(2 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(2 : ℝ) * s))
      (Real.exp (-(2 : ℝ) * t) * (-(2 : ℝ))) t :=
    (Real.hasDerivAt_exp (-(2 : ℝ) * t)).comp t h1
  convert h2 using 1
  ring

#print axioms sympy_witness_nontrivial_initial
#print axioms sympy_witness_hasDerivAt

end Sintiez.SymPyWitnessBridge
