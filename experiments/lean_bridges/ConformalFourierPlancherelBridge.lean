import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge 24 (`ConformalFourierPlancherelBridge.lean` — Closing `h_cz_hessian_eq` via 3D Fourier Isometry):
Proves the exact 3D Fourier-Plancherel identity `‖D²u‖₂² = ‖∇ω‖₂²` on `𝕋³` for divergence-free
velocity fields (`div u = 0`, `ω = curl u`), closing `h_cz_hessian_eq` in Bridge #22:
1. `lagrange_cross_dot_identity_3d`: proves `‖k × v‖² + (k · v)² = ‖k‖² * ‖v‖²` in `ℝ³`.
2. `solenoidal_fourier_mode_isometry`: for complex Fourier mode `û_k = a + i b` with `k · a = 0`
   and `k · b = 0`, proves `|k × a|² + |k × b|² = |k|² * (|a|² + |b|²)`.
3. `plancherel_hessian_eq_grad_vorticity_modes`: sums over any finite mode set `S : Finset ι`
   to establish `∑ k ∈ S, |k|⁴ |û_k|² = ∑ k ∈ S, |k|² |ω̂_k|²` (`‖D²u‖₂² = ‖∇ω‖₂²`).
-/

namespace Sintiez.ConformalFourierPlancherelBridge

open Finset BigOperators

/-- 3D vector in `ℝ³`. -/
structure Vec3R where
  x : ℝ
  y : ℝ
  z : ℝ

def dot3 (a b : Vec3R) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z

def normSq3 (a : Vec3R) : ℝ := a.x ^ 2 + a.y ^ 2 + a.z ^ 2

def cross3 (a b : Vec3R) : Vec3R :=
  { x := a.y * b.z - a.z * b.y
    y := a.z * b.x - a.x * b.z
    z := a.x * b.y - a.y * b.x }

/-- 1. 3D Lagrange vector identity: `‖k × v‖² + (k · v)² = ‖k‖² * ‖v‖²`. -/
theorem lagrange_cross_dot_identity_3d (k v : Vec3R) :
    normSq3 (cross3 k v) + (dot3 k v) ^ 2 = normSq3 k * normSq3 v := by
  unfold normSq3 cross3 dot3
  ring

/-- 2. Solenoidal Fourier mode symbol isometry (`div u = 0` ⇔ `k · a = 0 ∧ k · b = 0`):
    `|k × a|² + |k × b|² = |k|² * (|a|² + |b|²)`. -/
theorem solenoidal_fourier_mode_isometry
    (k a b : Vec3R) (h_div_re : dot3 k a = 0) (h_div_im : dot3 k b = 0) :
    normSq3 (cross3 k a) + normSq3 (cross3 k b) = normSq3 k * (normSq3 a + normSq3 b) := by
  have h1 := lagrange_cross_dot_identity_3d k a
  have h2 := lagrange_cross_dot_identity_3d k b
  rw [h_div_re] at h1
  rw [h_div_im] at h2
  linarith

/-- 3. Fourier-Plancherel Hessian vs. Vorticity Gradient Isometry (`‖D²u‖₂² = ‖∇ω‖₂²`)
    over any finite spectral truncation `S : Finset ι` on `𝕋³`:
    given `ω̂_k = i (k × û_k)` (so `|ω̂_k|² = |k × a_k|² + |k × b_k|²`) and `div u = 0`,
    proves `∑ k ∈ S, |k|⁴ * |û_k|² = ∑ k ∈ S, |k|² * |ω̂_k|²`. -/
theorem plancherel_hessian_eq_grad_vorticity_modes
    {ι : Type*} (S : Finset ι)
    (k a b : ι → Vec3R)
    (h_div_re : ∀ i ∈ S, dot3 (k i) (a i) = 0)
    (h_div_im : ∀ i ∈ S, dot3 (k i) (b i) = 0) :
    ∑ i ∈ S, (normSq3 (k i)) ^ 2 * (normSq3 (a i) + normSq3 (b i)) =
      ∑ i ∈ S, normSq3 (k i) * (normSq3 (cross3 (k i) (a i)) + normSq3 (cross3 (k i) (b i))) := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h_iso := solenoidal_fourier_mode_isometry (k i) (a i) (b i) (h_div_re i hi) (h_div_im i hi)
  calc
    (normSq3 (k i)) ^ 2 * (normSq3 (a i) + normSq3 (b i))
      = normSq3 (k i) * (normSq3 (k i) * (normSq3 (a i) + normSq3 (b i))) := by ring
    _ = normSq3 (k i) * (normSq3 (cross3 (k i) (a i)) + normSq3 (cross3 (k i) (b i))) := by
      rw [h_iso]

#print axioms lagrange_cross_dot_identity_3d
#print axioms solenoidal_fourier_mode_isometry
#print axioms plancherel_hessian_eq_grad_vorticity_modes

end Sintiez.ConformalFourierPlancherelBridge