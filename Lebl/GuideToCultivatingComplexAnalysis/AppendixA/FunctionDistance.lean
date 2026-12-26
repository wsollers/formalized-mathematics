import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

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

/-- The interval integral uses a function on ℝ. Projecting onto
[0, 1] leaves every point in the interval fixed. -/
def weightedDifference (weight f g : IntervalFunctions 0 1) (x : ℝ) : ℝ :=
  let t := projIcc (0 : ℝ) 1 zero_le_one x
  |f t - g t| * weight t

/-- Weighted distance from Exercise A.1.4. -/
def weightedIntegralDistance (weight f g : IntervalFunctions 0 1) : ℝ :=
  ∫ x in (0 : ℝ)..1, weightedDifference weight f g x

open MeasureTheory in
/-- Supplied solution of Exercise A.1.4. A point of disagreement
gives a positive value of the continuous integrand, even if the
point is an endpoint. Integrate the weighted pointwise triangle
inequality to obtain the last metric law. -/
theorem exercise_A_1_4 (weight : IntervalFunctions 0 1)
    (positive : ∀ t, 0 < weight t) : MetricConditions (weightedIntegralDistance weight) := by
  have continuous (f g : IntervalFunctions 0 1) : Continuous (weightedDifference weight f g) :=
    ((f.continuous.comp continuous_projIcc).sub
      (g.continuous.comp continuous_projIcc)).abs.mul (weight.continuous.comp continuous_projIcc)
  have integrable (f g : IntervalFunctions 0 1) :
      IntervalIntegrable (weightedDifference weight f g) volume 0 1 :=
    (continuous f g).intervalIntegrable 0 1
  have nonnegative (f g : IntervalFunctions 0 1) (x : ℝ) :
      0 ≤ weightedDifference weight f g x :=
    mul_nonneg (abs_nonneg _) (positive _).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    exact intervalIntegral.integral_nonneg zero_le_one (fun x _ => nonnegative f g x)
  · intro f g
    constructor
    · intro vanishes
      apply ContinuousMap.ext
      intro t
      by_contra different
      have atPoint : 0 < weightedDifference weight f g t.val := by
        simp only [weightedDifference, projIcc_val]
        exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr different)) (positive t)
      exact (intervalIntegral.integral_pos zero_lt_one (continuous f g).continuousOn
        (fun x _ => nonnegative f g x) ⟨t.val, t.property, atPoint⟩).ne' vanishes
    · rintro rfl
      simp [weightedIntegralDistance, weightedDifference]
  · intro f g
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg (fun u => u * weight (projIcc 0 1 zero_le_one x)) (abs_sub_comm _ _)
  · intro f h g
    unfold weightedIntegralDistance
    rw [← intervalIntegral.integral_add (integrable f h) (integrable h g)]
    apply intervalIntegral.integral_mono_on zero_le_one (integrable f g)
      ((integrable f h).add (integrable h g))
    intro x _
    let t := projIcc (0 : ℝ) 1 zero_le_one x
    change |f t - g t| * weight t ≤ |f t - h t| * weight t + |h t - g t| * weight t
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (RealLineMetric.2.2.2 (f t) (h t) (g t)) (positive t).le
abbrev WeightedAreaDistance := @exercise_A_1_4 -- 235:39-51

/-- A continuously differentiable function on a nondegenerate
closed interval, recorded together with its continuous derivative.
At either endpoint the derivative is taken within the interval. -/
abbrev ContinuousDerivativeGraph {a b : ℝ} (ordered : a < b) :=
  {pair : IntervalFunctions a b × IntervalFunctions a b //
    ∀ t : Icc a b, HasDerivWithinAt (IccExtend ordered.le pair.1)
      (pair.2 t) (Icc a b) t.val}

/-- Supplied solution of Exercise A.1.8. The value map determines
the derivative uniquely, so a graph represents a single function.
Apply Exercise A.1.3(a) to the uniform metrics of Example A.1.6
and restrict the sum to the graphs. -/
theorem exercise_A_1_8 {a b : ℝ} (ordered : a < b) :
    Function.Injective (fun f : ContinuousDerivativeGraph ordered => f.val.1) ∧
    MetricConditions (fun f g : ContinuousDerivativeGraph ordered =>
      ‖f.val.1 - g.val.1‖ + ‖f.val.2 - g.val.2‖) := by
  constructor
  · intro f g same
    apply Subtype.ext
    refine Prod.ext same ?_
    apply ContinuousMap.ext
    intro t
    have unique := uniqueDiffOn_Icc ordered t.val t.property
    have first := (f.property t).derivWithin unique
    have second := (g.property t).derivWithin unique
    change f.val.1 = g.val.1 at same
    rw [same] at first
    exact first.symm.trans second
  · have uniform (f g : IntervalFunctions a b) : dist f g = ‖f - g‖ :=
      ((SegmentSupDistance a b).2 f g).2
    have productMetric := AddFactorDistances (IntervalFunctions a b) (IntervalFunctions a b)
    simp only [uniform] at productMetric
    refine ⟨fun f g => productMetric.1 f.val g.val, ?_, ?_, ?_⟩
    · intro f g
      exact (productMetric.2.1 f.val g.val).trans Subtype.val_injective.eq_iff
    · intro f g
      exact productMetric.2.2.1 f.val g.val
    · intro f h g
      exact productMetric.2.2.2 f.val h.val g.val
abbrev FunctionAndDerivativeDistance := @exercise_A_1_8 -- 236:39-42

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
