import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Set

/-- Continuous real-valued functions with the closed interval as domain. -/
abbrev IntervalFunctions (a b : ℝ) := C(Icc a b, ℝ)

private lemma uniformDistance {a b : ℝ} (f g : IntervalFunctions a b) :
    dist f g = ⨆ x, |f x - g x| := by
  simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq]

/-- The continuous absolute difference has compact range and hence a
finite upper bound. Its supremum therefore dominates each value. -/
theorem p234_l13 {a b : ℝ} (f g : IntervalFunctions a b) :
    Continuous (fun x => |f x - g x|) ∧ ∀ x, |f x - g x| ≤ dist f g := by
  have continuous := (f.continuous.sub g.continuous).abs
  refine ⟨continuous, fun x => ?_⟩
  rw [uniformDistance]
  exact le_ciSup (isCompact_range continuous).bddAbove x
abbrev BoundedAbsoluteDifference := @p234_l13 -- 234:13-34

/-- Example A.1.6. Use the pointwise absolute-value estimates first,
then take their supremum. If the interval is empty the only function
has distance zero from itself, as covered by the real supremum bounds. -/
theorem example_A_1_6 (a b : ℝ) :
    MetricConditions (dist (α := IntervalFunctions a b)) ∧
    ∀ f g : IntervalFunctions a b, dist f g = ⨆ x, |f x - g x| ∧ dist f g = ‖f - g‖ := by
  have nonnegative (f g : IntervalFunctions a b) : 0 ≤ dist f g := by
    rw [uniformDistance]
    exact Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨⟨nonnegative, ?_, ?_, ?_⟩, fun f g => ⟨uniformDistance f g, dist_eq_norm f g⟩⟩
  · intro f g
    constructor
    · intro zero
      apply ContinuousMap.ext
      intro x
      have bound := (p234_l13 f g).2 x
      rw [zero] at bound
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))
    · rintro rfl
      refine le_antisymm ?_ (nonnegative f f)
      rw [uniformDistance]
      exact Real.iSup_le (fun _ => by simp) le_rfl
  · intro f g
    rw [uniformDistance, uniformDistance g f]
    exact iSup_congr fun x => abs_sub_comm (f x) (g x)
  · intro f h g
    rw [uniformDistance f g]
    apply Real.iSup_le _ (add_nonneg (nonnegative f h) (nonnegative h g))
    intro x
    exact (example_A_1_2.2.2.2 (f x) (h x) (g x)).trans
      (add_le_add ((p234_l13 f h).2 x) ((p234_l13 h g).2 x))
abbrev SegmentSupDistance := @example_A_1_6 -- 234:3-83

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
