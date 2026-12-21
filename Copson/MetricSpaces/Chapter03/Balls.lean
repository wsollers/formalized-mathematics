import Copson.MetricSpaces.Chapter02.RealLines
import Copson.MetricSpaces.Chapter02.ComplexSpaces
import Mathlib.Tactic.NormNum

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter03
open Chapter02

variable {X : Type*} [MetricSpace X]

abbrev p035_l04 (center : X) (radius : ℝ) (_positive : 0 < radius) :=
  ball center radius
abbrev SphericalNeighborhood := @p035_l04

abbrev p035_l09 (center : X) (radius : ℝ) (_positive : 0 < radius) :=
  sphere center radius
abbrev SphericalSurface := @p035_l09

theorem p035_l16 (center : ℂ) (radius : ℝ) (_positive : 0 < radius) :
    ball center radius = {z | ‖z - center‖ < radius} := by
  ext z
  rw [mem_ball, dist_eq_norm, mem_setOf_eq]
abbrev ComplexDisc := p035_l16

theorem p035_l26 (center radius : ℝ) (_positive : 0 < radius) :
    ball center radius = Ioo (center - radius) (center + radius) :=
  Real.ball_eq_Ioo center radius
abbrev RealBallInterval := p035_l26

abbrev UnitSegment := Icc (0 : ℝ) 1

private lemma segmentBall (center : UnitSegment) (radius : ℝ) (x : UnitSegment) :
    x ∈ ball center radius ↔ (center : ℝ) - radius < x.val ∧
      x.val < (center : ℝ) + radius := by
  change x.val ∈ ball center.val radius ↔ _
  rw [Real.ball_eq_Ioo, mem_Ioo]

theorem p035_l28 :
    ball (⟨1/2, by norm_num [UnitSegment]⟩ : UnitSegment) (1/4) =
      {x | 1/4 < x.val ∧ x.val < 3/4} := by
  ext x
  rw [segmentBall, mem_setOf_eq]
  norm_num
abbrev MiddleQuarterRadius := p035_l28

theorem p035_l29 :
    ball (⟨0, by norm_num [UnitSegment]⟩ : UnitSegment) (1/4) =
      {x | 0 ≤ x.val ∧ x.val < 1/4} := by
  ext x
  rw [segmentBall, mem_setOf_eq]
  change (0 - 1/4 < x.val ∧ x.val < 0 + 1/4) ↔ _
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith [x.property.1]
abbrev LeftEndpointBall := p035_l29

theorem p035_l29_b :
    ball (⟨1/16, by norm_num [UnitSegment]⟩ : UnitSegment) (3/16) =
      {x | 0 ≤ x.val ∧ x.val < 1/4} := by
  ext x
  rw [segmentBall, mem_setOf_eq]
  change (1/16 - 3/16 < x.val ∧ x.val < 1/16 + 3/16) ↔ _
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith [x.property.1]
abbrev ShiftedEndpointBall := p035_l29_b

theorem p035_l32 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0)^2 + (x 1 - y 1)^2) := by
  rw [p030_l02, Fin.sum_univ_two]
abbrev EuclideanPlaneDistance := p035_l32

theorem p036_l04 (center : EuclideanSpace ℝ (Fin 2)) {radius : ℝ} (positive : 0 < radius) :
    ball center radius =
      {x | (x 0 - center 0)^2 + (x 1 - center 1)^2 < radius^2} := by
  ext x
  rw [mem_ball, p035_l32, mem_setOf_eq, Real.sqrt_lt' positive]
abbrev CircularNeighborhood := p036_l04

theorem p036_l04_b (center : ℝ × ℝ) (radius : ℝ) (_positive : 0 < radius) :
    ball center radius =
      {x | |x.1 - center.1| < radius ∧ |x.2 - center.2| < radius} := by
  ext x
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, mem_setOf_eq]
abbrev SquareNeighborhood := p036_l04_b

theorem p036_l07 {Y : Type*} (center : Y) {radius : ℝ}
    (positive : 0 < radius) (small : radius ≤ 1) :
    {y | DiscreteDistance y center < radius} = {center} := by
  ext y
  by_cases same : y = center <;> simp [DiscreteDistance, p028_l25, same, positive, small.not_gt]
abbrev SmallDiscreteBall := @p036_l07

theorem p036_l09 {Y : Type*} (center : Y) {radius : ℝ} (large : 1 < radius) :
    {y | DiscreteDistance y center < radius} = univ := by
  ext y
  by_cases same : y = center <;>
    simp [DiscreteDistance, p028_l25, same, large, zero_lt_one.trans large]
abbrev LargeDiscreteBall := @p036_l09

abbrev p036_l11 (center : X) (radius : ℝ) (_positive : 0 < radius) :=
  closedBall center radius
abbrev ClosedSphericalNeighborhood := @p036_l11

end Copson.MetricSpaces.Chapter03
