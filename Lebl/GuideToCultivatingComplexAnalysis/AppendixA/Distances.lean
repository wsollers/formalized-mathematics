import Lebl.BasicAnalysis1.Chapter07.FunctionMetrics

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set Metric

abbrev definition_A_1_1 := @definition_7_1_1
abbrev MetricConditions := @definition_A_1_1 -- 231:13-232:11

abbrev example_A_1_2 := @example_7_1_2
abbrev RealLineMetric := @example_A_1_2 -- 232:18-26

abbrev p232_l27 := @p257_l26
abbrev RealCoordinates := @p232_l27 -- 232:27-30

abbrev lemma_A_1_3 := @lemma_7_1_4
abbrev FiniteCauchySchwarz := @lemma_A_1_3 -- 232:31-233:81

theorem p233_l03 {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ ∑ j, ∑ k, (x j*y k - x k*y j)^2 ∧
    (∑ j, ∑ k, (x j*y k - x k*y j)^2) =
      2 * ((∑ j, x j^2) * (∑ k, y k^2) - (∑ j, x j*y j)^2) := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ j, ∑ k, (x j^2*y k^2 + y j^2*x k^2 - 2*((x j*y j)*(x k*y k))) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
abbrev DoubleSumOfSquaredMinors := @p233_l03 -- 233:3-80

abbrev example_A_1_4 := @example_7_1_5
abbrev EuclideanDistanceFormula := @example_A_1_4 -- 233:82-150

abbrev p233_l89 := @p258_l90
abbrev EuclideanLine := @p233_l89 -- 233:89-90

theorem p233_l92 {n : ℕ} (x y z : E n) :
    dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 +
      2 * ∑ i, (x i - y i) * (y i - z i) ∧
    dist x z ^ 2 ≤ (dist x y + dist y z)^2 := by
  have e (u v : E n) : dist u v ^ 2 = ∑ i, (u i - v i)^2 := by
    rw [(example_7_1_5 n).2, Real.sq_sqrt (by positivity)]
  constructor
  · rw [e, e, e, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · exact pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
abbrev SquaredEuclideanTriangle := @p233_l92 -- 233:90-150

theorem example_A_1_5 :
    definition_7_1_1 (dist (α := ℂ)) ∧
    ∀ z w : ℂ, dist z w = Real.sqrt ((z.re - w.re)^2 + (z.im - w.im)^2) :=
  ⟨laws ℂ, fun z w => (example_7_1_6 z w).2.2.2.2.1⟩
abbrev PlaneMetricInCoordinates := @example_A_1_5 -- 233:151-152

abbrev example_A_1_6 := @example_7_1_8
abbrev SegmentSupDistance := @example_A_1_6 -- 234:3-83

theorem p234_l13 {a b : ℝ} (f g : Segment a b) :
    Continuous (fun x => |f x - g x|) ∧ ∀ x, |f x - g x| ≤ dist f g := by
  refine ⟨(f.continuous.sub g.continuous).abs, fun x => ?_⟩
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist x
abbrev BoundedAbsoluteDifference := @p234_l13 -- 234:13-34

abbrev example_A_1_7 := @example_7_1_9
abbrev SphericalAngleDistance := @example_A_1_7 -- 234:84-105

abbrev proposition_A_1_8 := @proposition_7_1_10
abbrev RestrictedDistance := @proposition_A_1_8 -- 235:3-4

abbrev definition_A_1_9 := @definition_7_1_11
abbrev InducedMetric := @definition_A_1_9 -- 235:5-8

abbrev definition_A_1_10 := @definition_7_1_12
abbrev BoundedAboutSomePoint := @definition_A_1_10 -- 235:9-13

theorem p235_l14 : ¬definition_7_1_12 (univ : Set ℝ) ∧
    ∃ c : ℝ, ∀ x : ℝ, example_7_1_7 c x ≤ 1 := by
  refine ⟨p261_l19.1, 0, fun x => ?_⟩
  unfold example_7_1_7
  split <;> norm_num
abbrev TwoMetricsOnTheLine := @p235_l14 -- 235:14-16

abbrev p235_l15 := @example_7_1_7
abbrev UnitOffDiagonal := @p235_l15 -- 235:15-16

abbrev p235_l16_counterexample := @p261_l24_counterexample
abbrev EmptySpaceHasNoCenter := @p235_l16_counterexample -- 235:16-17

abbrev p235_l16_corrected := @p261_l24_corrected
abbrev NonemptyDiscreteBound := @p235_l16_corrected -- 235:16-17

abbrev p235_l18 := @p261_l25
abbrev BoundednessCriteria := @p235_l18 -- 235:18-22

abbrev p235_l20 := @p261_l34
abbrev DiameterBySupremum := @p235_l20 -- 235:20-22

abbrev exercise_A_1_1 := @exercise_7_1_1
abbrev UnitOffDiagonalIsMetric := @exercise_A_1_1 -- 235:23-24

open scoped NNReal in
theorem exercise_A_1_2 {X : Type*} [MetricSpace X] {φ : ℝ≥0 → ℝ} (m : Monotone φ)
    (p : ∀ t, 0 ≤ φ t) (z : ∀ t, φ t = 0 ↔ t = 0)
    (s : ∀ a b, φ (a+b) ≤ φ a + φ b) :
    definition_7_1_1 (fun x y : X => φ (nndist x y)) :=
  ⟨fun _ _ => p _, fun x y => (z _).trans nndist_eq_zero,
    fun x y => congrArg φ (nndist_comm x y), fun x y w =>
      (m (nndist_triangle x y w)).trans (s _ _)⟩
abbrev TransformDistance := @exercise_A_1_2 -- 235:25-29

abbrev exercise_A_1_3_a := @exercise_7_1_6_a
abbrev AddFactorDistances := @exercise_A_1_3_a -- 235:30-34

abbrev exercise_A_1_3_b := @exercise_7_1_6_b
abbrev MaxFactorDistances := @exercise_A_1_3_b -- 235:35-38

abbrev exercise_A_1_4 := @exercise_7_1_7
abbrev WeightedAreaDistance := @exercise_A_1_4 -- 235:39-51

abbrev p236_l03 := @p262_l32
abbrev DirectedAndSymmetricDistances := @p236_l03 -- 236:3-19

abbrev p236_l20 := @p262_l49
abbrev UnboundedHausdorffDistance := @p236_l20 -- 236:20-20

abbrev exercise_A_1_5_a := @exercise_7_1_8_a
abbrev HausdorffPseudometricLaws := @exercise_A_1_5_a -- 236:21-26

abbrev exercise_A_1_5_b := @exercise_7_1_8_b
abbrev DirectedDistancesCanDiffer := @exercise_A_1_5_b -- 236:27-27

abbrev exercise_A_1_5_c := @exercise_7_1_8_c
abbrev DistinctSetsAtZeroDistance := @exercise_A_1_5_c -- 236:28-29

abbrev exercise_A_1_6_a := @exercise_7_1_9_a
abbrev RecenterBound := @exercise_A_1_6_a -- 236:30-32

abbrev exercise_A_1_6_b := @exercise_7_1_9_b
abbrev BoundedByDiameter := @exercise_A_1_6_b -- 236:33-33

abbrev exercise_A_1_7_a := @exercise_7_1_11_a
abbrev UnboundedNaturals := @exercise_A_1_7_a -- 236:34-35

abbrev exercise_A_1_7_b := @exercise_7_1_11_b
abbrev BoundedNaturals := @exercise_A_1_7_b -- 236:36-36

abbrev exercise_A_1_7_c := @exercise_7_1_11_c
abbrev NaturalsWithoutIsolatedPoints := @exercise_A_1_7_c -- 236:37-38

abbrev exercise_A_1_8 := @exercise_7_1_12
abbrev FunctionAndDerivativeDistance := @exercise_A_1_8 -- 236:39-42

abbrev p236_l43 := @p263_l12
abbrev SquareSumCondition := @p236_l43 -- 236:43-46

abbrev exercise_A_1_9_a := @exercise_7_1_13_a
abbrev InfiniteCauchySchwarz := @exercise_A_1_9_a -- 236:47-67

abbrev exercise_A_1_9_b := @exercise_7_1_13_b
abbrev HilbertDistance := @exercise_A_1_9_b -- 236:68-71

abbrev p236_l70 := @p263_l41
abbrev FiniteSquareDifferenceSum := @p236_l70 -- 236:70-71

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
