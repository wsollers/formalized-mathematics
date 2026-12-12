import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.PowerRegularity
import Mathlib.Analysis.Convex.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_5_14 (h : DifferentiableOn ℝ f (Ioo a b)) :
    ConvexOn ℝ (Ioo a b) f ↔ MonotoneOn (deriv f) (Ioo a b) := by
  refine ⟨fun H => H.monotoneOn_deriv fun x hx =>
    h.differentiableAt (isOpen_Ioo.mem_nhds hx),fun H => ?_⟩
  exact MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) h.continuousOn
    (h.mono interior_subset) (H.mono interior_subset)
noncomputable abbrev ConvexityEquivalentToMonotoneDerivative := @exercise_5_14

theorem exercise_5_14_second (h : DifferentiableOn ℝ f (Ioo a b))
    (k : DifferentiableOn ℝ (deriv f) (Ioo a b)) :
    ConvexOn ℝ (Ioo a b) f ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x := by
  refine ⟨fun H x hx => ?_,fun H => convexOn_of_deriv2_nonneg' (convex_Ioo _ _) h k H⟩
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
  exact ((exercise_5_14 h).mp H).derivWithin_nonneg
noncomputable abbrev ConvexityEquivalentToNonnegativeSecondDerivative := @exercise_5_14_second

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
