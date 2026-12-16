import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.MatrixNorm
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)
variable {f : E n → E m} {x : E n} {A : E n →L[ℝ] E m}

theorem partials_9_16 (f : E n → E m) (x : E n) :
    f x = ∑ i, f x i • vec i := (definition_9_1_standard _ _).symm
noncomputable abbrev ComponentExpansion := @partials_9_16

theorem partials_9_16_limit (f : E n → E m) (x : E n) (i : Fin m) (j : Fin n) (a : ℝ) :
    HasLineDerivAt ℝ (fun y => f y i) a x (vec j) ↔
    Tendsto (fun t : ℝ => (f (x + t • vec j) i - f x i) / t) (𝓝[≠] 0) (𝓝 a) := by
  simp only [hasLineDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul]
noncomputable abbrev PartialLimit := @partials_9_16_limit

theorem theorem_9_17 (h : HasFDerivAt f A x) (i : Fin m) (j : Fin n) :
    HasLineDerivAt ℝ (fun y => f y i) (helper_entries A i j) x (vec j) := by
  let p : E m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) i
  exact (p.hasFDerivAt.comp x h).hasLineDerivAt (vec j)
noncomputable abbrev DerivativeColumns := @theorem_9_17

theorem theorem_9_17_action (h : HasFDerivAt f A x) (v : E n) :
    A v = ∑ i, (∑ j, lineDeriv ℝ (fun y => f y i) x (vec j) * v j) • vec i := by
  conv_lhs => rw [← definition_9_1_standard m (A v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q := congrArg A (definition_9_1_standard n v)
  rw [map_sum] at q
  conv_lhs => rw [← q]
  simp [fun j => (theorem_9_17 h i j).lineDeriv, helper_entries, mul_comm]
noncomputable abbrev JacobianAction := @theorem_9_17_action

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
