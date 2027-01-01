import Copson.MetricSpaces.Chapter02.MetricLaws
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Set
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter02

variable {X : Type*} [MetricSpace X] {A B : Set X}

abbrev p027_l13 (A : Set X) : ℝ≥0∞ := Metric.ediam A
abbrev Diameter (A : Set X) := p027_l13 A

theorem p027_l16_counterexample :
    BddAbove (image2 dist (∅ : Set ℝ) ∅) ∧
      ¬ ∃ value : ℝ, IsLUB (image2 dist (∅ : Set ℝ) ∅) value := by
  simp only [image2_empty_left]
  refine ⟨bddAbove_empty, ?_⟩
  rintro ⟨value, least⟩
  have impossible : value ≤ value - 1 := least.2 (by simp [upperBounds])
  linarith
abbrev EmptyDistancesHaveNoRealSupremum := p027_l16_counterexample

-- `nonempty` added because of Errata Copson-010.
theorem p027_l16_corrected (nonempty : A.Nonempty) (bounded : BddAbove (image2 dist A A)) :
    IsLUB (image2 dist A A) (Diameter A).toReal := by
  obtain ⟨bound, upper⟩ := bounded
  have finite : Bornology.IsBounded A :=
    Metric.isBounded_iff.mpr ⟨bound, fun x hx y hy => upper ⟨x, hx, y, hy, rfl⟩⟩
  constructor
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Metric.dist_le_diam_of_mem finite hx hy
  · intro candidate controls
    exact Metric.diam_le_of_forall_dist_le_of_nonempty nonempty
      fun x hx y hy => controls ⟨x, hx, y, hy, rfl⟩
abbrev FiniteDiameterSupremum := @p027_l16_corrected

theorem p027_l17 (A : Set X) : Diameter A = ∞ ↔ ¬ BddAbove (image2 dist A A) := by
  rw [Diameter, p027_l13, Metric.ediam_eq_top_iff_unbounded]
  apply not_congr
  rw [Metric.isBounded_iff]
  constructor
  · rintro ⟨bound, upper⟩
    refine ⟨bound, ?_⟩
    rintro _ ⟨_, first, _, second, rfl⟩
    exact upper first second
  · rintro ⟨bound, upper⟩
    exact ⟨bound, fun x hx y hy => upper ⟨x, hx, y, hy, rfl⟩⟩
abbrev InfiniteDiameter := @p027_l17

theorem p027_l19 (nonempty : A.Nonempty) : Diameter A = 0 ↔ ∃ point, A = {point} := by
  rw [Diameter, p027_l13, Metric.ediam_eq_zero_iff]
  constructor
  · obtain ⟨point, member⟩ := nonempty
    exact fun unique => ⟨point, (subsingleton_iff_singleton member).mp unique⟩
  · rintro ⟨point, rfl⟩
    exact subsingleton_singleton
abbrev ZeroDiameterSingleton := @p027_l19

theorem p027_l22 (X : Type*) [MetricSpace X] :
    Diameter (univ : Set X) ≠ ∞ ↔ IsBoundedMetric (dist : X → X → ℝ) :=
  Metric.isBounded_iff_ediam_ne_top.symm.trans boundedUnivIff
abbrev FiniteDiameterIffBounded := p027_l22

theorem p027_l23 (A : Set X) : Diameter A ≤ Diameter (univ : Set X) :=
  Metric.ediam_mono (subset_univ A)
abbrev DiameterAtMostAmbient := @p027_l23

theorem p027_l26 (A B : Set X) : 0 ∈ lowerBounds (image2 dist A B) := by
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg
abbrev CrossDistancesNonnegative := @p027_l26

def p027_l28 (A B : Set X) := sInf (image2 dist A B)
abbrev SetDistance (A B : Set X) := p027_l28 A B

theorem p027_l29_counterexample :
    ¬ ∃ value : ℝ, IsGLB (image2 dist (∅ : Set ℝ) {0}) value := by
  rintro ⟨value, greatest⟩
  have impossible : value + 1 ≤ value := greatest.2 (by simp [lowerBounds])
  linarith
abbrev EmptyCrossDistancesHaveNoInfimum := p027_l29_counterexample

-- `first` and `second` (nonempty sets) added because of Errata Copson-010.
theorem p027_l29_corrected (first : A.Nonempty) (second : B.Nonempty) :
    IsGLB (image2 dist A B) (SetDistance A B) :=
  isGLB_csInf (image2_nonempty_iff.mpr ⟨first, second⟩) ⟨0, p027_l26 A B⟩
abbrev SetDistanceInfimum := @p027_l29_corrected

theorem p028_l02 (A B : Set X) : SetDistance A B = SetDistance B A :=
  congrArg sInf (image2_comm (fun x y : X => dist_comm x y))
abbrev SetDistanceSymmetry := @p028_l02

theorem p028_l04 :
    Disjoint (Ioi (0 : ℝ)) (Iio 0) ∧ SetDistance (Ioi (0 : ℝ)) (Iio 0) = 0 := by
  refine ⟨disjoint_left.mpr fun _ positive negative =>
    lt_asymm (mem_Ioi.mp positive) (mem_Iio.mp negative), ?_⟩
  have greatest := p027_l29_corrected (A := Ioi (0 : ℝ)) (B := Iio 0) nonempty_Ioi nonempty_Iio
  apply le_antisymm _ (greatest.2 (p027_l26 _ _))
  by_contra! positive
  let gap := SetDistance (Ioi (0 : ℝ)) (Iio 0)
  change 0 < gap at positive
  have upper : gap ≤ dist (gap / 4) (-(gap / 4)) :=
    greatest.1 ⟨_, show 0 < gap / 4 by positivity, _, show -(gap / 4) < 0 by linarith, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at upper
  linarith
abbrev DisjointRaysAtZeroDistance := p028_l04

theorem p028_l08 (point : X) (B : Set X) : SetDistance {point} B = Metric.infDist point B := by
  rw [SetDistance, p027_l28, image2_singleton_left, image_eq_range, Metric.infDist_eq_iInf] <;> rfl
abbrev SingletonSetDistance := @p028_l08

abbrev p028_l10 (point : X) (B : Set X) := Metric.infDist point B
abbrev PointDistance := @p028_l10

theorem p028_l11 : (0 : ℝ) ∉ Ioi 0 ∧ Metric.infDist (0 : ℝ) (Ioi 0) = 0 :=
  ⟨by simp, Metric.infDist_zero_of_mem_closure (by rw [closure_Ioi]; exact self_mem_Ici)⟩
abbrev ZeroDistanceOutsideSet := p028_l11

theorem p028_l13 (a b : X) : SetDistance {a} {b} = dist a b := by
  rw [p028_l08, Metric.infDist_singleton]
abbrev TwoSingletonDistance := @p028_l13

abbrev p028_l16 (A : Set X) (_proper : A ⊂ univ) : MetricSpace A := inferInstance
abbrev InducedMetric := @p028_l16

theorem p028_l21 (A : Set X) (_proper : A ⊂ univ) :
    IsMetric (fun x y : A => dist (x : X) (y : X)) ∧
      ∀ x y : A, dist x y = dist (x : X) (y : X) :=
  ⟨p025_l13 (X := A), fun _ _ => rfl⟩
abbrev SubspaceDistance := @p028_l21

end Copson.MetricSpaces.Chapter02
