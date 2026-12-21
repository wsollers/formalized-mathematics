import OSearcoid.MetricSpaces.Chapter09.Uniform
import OSearcoid.MetricSpaces.Chapter08.FunctionSpaces
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Filter Bornology Chapter01 Chapter07
open scoped NNReal Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {f : X → Y} {g : Y → Z} {S : Set X} {k l : ℝ}

def definition_9_4_1 (k : ℝ) (f : X → Y) :=
  0 < k ∧ ∀ x y, dist (f x) (f y) ≤ k * dist x y
abbrev PositiveLipschitzConstant {X Y : Type*} [MetricSpace X] [MetricSpace Y] :=
  @definition_9_4_1 X Y _ _

def controlsOn (k : ℝ) (f : X → Y) (S : Set X) :=
  0 < k ∧ ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ k * dist x y

abbrev hasConstant (f : X → Y) := ∃ k, PositiveLipschitzConstant k f
abbrev hasConstantOn (f : X → Y) (S : Set X) := ∃ k, controlsOn k f S

theorem asLipschitz (bound : PositiveLipschitzConstant k f) :
    LipschitzWith ⟨k, bound.1.le⟩ f := LipschitzWith.of_dist_le_mul bound.2

theorem p171_l33 (bound : PositiveLipschitzConstant k f) (larger : k < l) :
    PositiveLipschitzConstant l f :=
  ⟨bound.1.trans larger, fun x y => (bound.2 x y).trans
    (mul_le_mul_of_nonneg_right larger.le dist_nonneg)⟩
abbrev EveryLargerPositiveConstantAlsoWorks := @p171_l33

theorem theorem_9_4_2_i (bound : controlsOn k f S) :
    UniformContinuousOn f S ∧ ∀ ε > 0, 0 < ε/k ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y < ε/k → dist (f x) (f y) < ε := by
  have radius (ε : ℝ) (positive : 0 < ε) : 0 < ε/k ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y < ε/k → dist (f x) (f y) < ε := by
    refine ⟨div_pos positive bound.1, fun x first y second near => ?_⟩
    apply (bound.2 x first y second).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ bound.1).mp near
  exact ⟨definition_9_1_1.mpr fun ε positive => ⟨_, radius ε positive⟩, radius⟩
abbrev DividingToleranceByTheConstantGivesAUniformRadius := @theorem_9_4_2_i

theorem theorem_9_4_2_ii (bound : PositiveLipschitzConstant k f) (S : Set X) :
    PositiveLipschitzConstant k (S.restrict f) :=
  ⟨bound.1, fun x y => bound.2 x.val y.val⟩
abbrev RestrictionKeepsTheSameLipschitzConstant := @theorem_9_4_2_ii

theorem theorem_9_4_3 (bound : PositiveLipschitzConstant k f) (bounded : IsBounded S) :
    IsBounded (f '' S) ∧ diam (f '' S) ≤ k * diam S :=
  ⟨(asLipschitz bound).isBounded_image bounded, (asLipschitz bound).diam_image_le S bounded⟩
abbrev LipschitzImagesAreBoundedWithControlledDiameter := @theorem_9_4_3

theorem example_9_4_4 (copy : Isometry f) : PositiveLipschitzConstant 1 f :=
  ⟨zero_lt_one, fun x y => by rw [copy.dist_eq, one_mul]⟩
abbrev IsometriesHaveUnitLipschitzConstant := @example_9_4_4

theorem example_9_4_5_pointlike {profile : X → ℝ} (pointlike : Pointlike profile) :
    PositiveLipschitzConstant 1 profile := by
  refine ⟨zero_lt_one, fun x y => ?_⟩
  rw [one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [(pointlike.2 y x).1, dist_comm x y], (pointlike.2 x y).1⟩
abbrev PointlikeProfilesHaveUnitLipschitzConstant := @example_9_4_5_pointlike

theorem example_9_4_5 (center : X) : PositiveLipschitzConstant 1 (PointFunction center) :=
  example_9_4_5_pointlike (pointIsPointlike center)
abbrev DistanceToAFixedPointHasUnitLipschitzConstant := @example_9_4_5

def p172_l15 {D : Type*} (family : Set (BMap D Y)) (point : D) (member : family) :=
  member.val.val point
abbrev EvaluateFamilyMemberAt := @p172_l15

theorem example_9_4_6 {D : Type*} [Nonempty D] (family : Set (BMap D Y)) (point : D) :
    PositiveLipschitzConstant 1 (p172_l15 family point) :=
  ⟨zero_lt_one, fun x y => by rw [one_mul]; exact evalGap x.val y.val point⟩
abbrev EvaluationsDoNotExpandTheSupremumMetric := @example_9_4_6

theorem p174_l05 (bound : controlsOn k f S) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ε/δ = k ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → dist (f x) (f y) < ε := by
  obtain ⟨above, near⟩ := (theorem_9_4_2_i bound).2 ε positive
  have nonzero := bound.1.ne'
  exact ⟨ε/k, above, by field_simp, near⟩
abbrev UniformRadiiCanKeepTheToleranceRatioConstant := @p174_l05

theorem theorem_9_6_1_i (inner : UniformContinuous f) (outer : UniformContinuousOn g (range f)) :
    UniformContinuous (g ∘ f) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  obtain ⟨γ, above, second⟩ := definition_9_1_1.mp outer ε positive
  obtain ⟨δ, radius, first⟩ := Metric.uniformContinuous_iff.mp inner γ above
  exact ⟨δ, radius, fun {x y} near =>
    second _ (mem_range_self x) _ (mem_range_self y) (first near)⟩
abbrev UniformCompositionNeedsOuterControlOnlyOnTheRange := @theorem_9_6_1_i

theorem theorem_9_6_1_ii (inner : PositiveLipschitzConstant k f)
    (outer : controlsOn l g (range f)) : PositiveLipschitzConstant (k*l) (g ∘ f) := by
  refine ⟨mul_pos inner.1 outer.1, fun x y => ?_⟩
  apply (outer.2 _ (mem_range_self x) _ (mem_range_self y)).trans
  rw [mul_comm k l, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inner.2 x y) outer.1.le
abbrev CompositionMultipliesRangeRestrictedConstants := @theorem_9_6_1_ii

theorem exercise_9_2 (closed : IsClosed S) (inhabited : S.Nonempty) :
    UniformContinuous (fun x => infDist x S) :=
  (lipschitz_infDist_pt S).uniformContinuous
abbrev DistanceToANonemptyClosedSetIsUniform := @exercise_9_2

theorem exercise_9_12 {sequence : ℕ → X → Y} (uniform : ∀ n, UniformContinuous (sequence n))
    (limit : UniformLimit sequence f) : UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  obtain ⟨n, small⟩ := (limit.2.eventually (gt_mem_nhds (show 0 < ε/3 by linarith))).exists
  obtain ⟨δ, radius, controls⟩ := Metric.uniformContinuous_iff.mp (uniform n) (ε/3) (by linarith)
  refine ⟨δ, radius, ?_⟩
  intro x y near
  exact Chapter08.p159_l34 f (sequence n) x y
    ((dist_comm _ _).trans_lt ((errorAt limit n x).trans_lt small))
    (controls near) ((errorAt limit n y).trans_lt small)
abbrev UniformLimitsPreserveUniformContinuity := @exercise_9_12

theorem p304_l07 {sequence : ℕ → X → Y} (bounds : ∀ n, PositiveLipschitzConstant k (sequence n))
    (limit : UniformLimit sequence f) {ε : ℝ} (positive : 0 < ε) :
    ∃ m, (∀ x, dist (sequence m x) (f x) < ε/2) ∧
      ∀ x y, dist (f x) (f y) < ε + k * dist x y := by
  obtain ⟨m, small⟩ := (limit.2.eventually (gt_mem_nhds (half_pos positive))).exists
  have accuracy (x) := (errorAt limit m x).trans_lt small
  refine ⟨m, accuracy, fun x y => ?_⟩
  linarith [accuracy x, accuracy y, (bounds m).2 x y, dist_comm (f x) (sequence m x),
    dist_triangle (f x) (sequence m x) (f y), dist_triangle (sequence m x) (sequence m y) (f y)]
abbrev OneApproximantGivesTheCommonBoundWithArbitrarySlack := @p304_l07

theorem exercise_9_13 {sequence : ℕ → X → Y} (bounds : ∀ n, PositiveLipschitzConstant k (sequence n))
    (limit : UniformLimit sequence f) : PositiveLipschitzConstant k f := by
  refine ⟨(bounds 0).1, fun x y => ?_⟩
  by_contra! larger
  obtain ⟨_, _, estimate⟩ := p304_l07 bounds limit (sub_pos.mpr larger)
  linarith [estimate x y]
abbrev ACommonLipschitzConstantSurvivesUniformLimits := @exercise_9_13

end OSearcoid.MetricSpaces.Chapter09
