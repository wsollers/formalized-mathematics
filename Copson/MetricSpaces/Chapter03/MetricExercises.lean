import Copson.MetricSpaces.Chapter03.Subspaces
import Copson.MetricSpaces.Chapter02.Exercises
import Copson.MetricSpaces.Chapter02.Compression
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open Metric Set TopologicalSpace
namespace Copson.MetricSpaces.Chapter03
open Chapter02

variable {X : Type*} [MetricSpace X] {A B C : Set X}

theorem exercise_3_1 {center : X} {radius : ℝ} (_positive : 0 < radius)
    (meeting : (A ∩ ball center radius).Nonempty) (small : Diameter A < ENNReal.ofReal radius) :
    A ⊆ ball center (2 * radius) := by
  obtain ⟨y, member, near⟩ := meeting
  intro x inside
  have close := edist_lt_ofReal.mp ((edist_le_ediam_of_mem inside member).trans_lt small)
  rw [mem_ball]
  linarith [mem_ball.mp near, dist_triangle x y center]
abbrev DoubleRadiusEnclosure := @exercise_3_1

theorem exercise_3_2 (A : Set X) : Diameter A = Diameter (closure A) :=
  (Metric.ediam_closure A).symm
abbrev ClosurePreservesDiameter := @exercise_3_2

theorem exercise_3_3 {Y : Type*} {distance : Y → Y → ℝ} (laws : IsMetric distance) :
    IsMetric (Compressed distance) ∧ EquivalentMetrics distance (Compressed distance) :=
  ⟨p027_l02 laws, p027_l08 laws⟩
abbrev CompressedMetricEquivalence := @exercise_3_3

private def planeLength (x y : ℝ × ℝ) := Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)
private def planeMaximum (x y : ℝ × ℝ) := max |x.1 - y.1| |x.2 - y.2|

private lemma planeBounds (x y : ℝ × ℝ) :
    planeMaximum x y ≤ planeLength x y ∧ planeLength x y ≤ 2 * planeMaximum x y := by
  let a := x.1 - y.1
  let b := x.2 - y.2
  change max |a| |b| ≤ Real.sqrt (a^2 + b^2) ∧
    Real.sqrt (a^2 + b^2) ≤ 2 * max |a| |b|
  constructor
  · apply max_le
    · exact (Real.sqrt_sq_eq_abs a).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b)))
    · exact (Real.sqrt_sq_eq_abs b).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a)))
  · let largest := max |a| |b|
    have first : |a| ≤ largest := le_max_left _ _
    have second : |b| ≤ largest := le_max_right _ _
    have nonnegative := (abs_nonneg a).trans first
    calc
      Real.sqrt (a^2 + b^2) ≤ Real.sqrt ((2 * largest)^2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_abs a, sq_abs b, mul_self_le_mul_self (abs_nonneg a) first,
          mul_self_le_mul_self (abs_nonneg b) second, sq_nonneg largest]
      _ = 2 * largest := Real.sqrt_sq (by positivity)

theorem exercise_3_4 :
    IsMetric (fun x y : ℝ × ℝ => Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)) ∧
    IsMetric (fun x y : ℝ × ℝ => max |x.1 - y.1| |x.2 - y.2|) ∧
    EquivalentMetrics (fun x y : ℝ × ℝ => Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2))
      (fun x y => max |x.1 - y.1| |x.2 - y.2|) := by
  refine ⟨?_, exercise_2_1, ?_⟩
  · simpa only [Real.dist_eq, sq_abs] using (exercise_2_6_iii (X := ℝ) (Y := ℝ))
  · change EquivalentMetrics planeLength planeMaximum
    intro region
    constructor
    · intro opened center member
      obtain ⟨radius, positive, inside⟩ := opened center member
      refine ⟨radius / 2, half_pos positive, fun point near => inside point ?_⟩
      linarith [(planeBounds point center).2]
    · intro opened center member
      obtain ⟨radius, positive, inside⟩ := opened center member
      exact ⟨radius, positive, fun point near =>
        inside point ((planeBounds point center).1.trans_lt near)⟩
abbrev EuclideanAndMaximumPlaneEquivalent := exercise_3_4

theorem exercise_3_5 (A : Set X) : IsClosed (derivedSet A) := isClosed_derivedSet A
abbrev AccumulationSetClosed := @exercise_3_5

theorem exercise_3_6 (first : DenseWithRespectTo A B) (second : DenseWithRespectTo B C) :
    DenseWithRespectTo A C :=
  Set.Subset.trans second (closure_minimal first isClosed_closure)
abbrev RelativeDensityTransitive := @exercise_3_6

theorem exercise_3_7_i (A : Set X) : Dense A ↔ closure A = univ := p043_l30 A
abbrev DensityByFullClosure := @exercise_3_7_i

theorem exercise_3_7_ii (A : Set X) :
    Dense A ↔ ∀ F : Set X, IsClosed F → A ⊆ F → F = univ := by
  constructor
  · intro dense F closed contains
    exact eq_univ_of_forall fun x => closure_minimal contains closed (dense x)
  · exact fun maximal => dense_iff_closure_eq.mpr (maximal _ isClosed_closure subset_closure)
abbrev DensityByClosedSupersets := @exercise_3_7_ii

theorem exercise_3_7_iii (A : Set X) :
    Dense A ↔ ∀ U : Set X, IsOpen U → Disjoint U A → U = ∅ := by
  rw [dense_iff_inter_open]
  constructor
  · intro meets U opened apart
    exact subset_empty_iff.mp fun x member => by
      obtain ⟨y, inside, inA⟩ := meets U opened ⟨x, member⟩
      exact (disjoint_left.mp apart inside inA).elim
  · intro empty U opened inhabited
    by_contra missed
    exact inhabited.ne_empty (empty U opened
      (disjoint_left.mpr fun x inside inA => missed ⟨x, inside, inA⟩))
abbrev DensityByDisjointOpenSets := @exercise_3_7_iii

theorem exercise_3_7_iv (A : Set X) :
    Dense A ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (U ∩ A).Nonempty :=
  dense_iff_inter_open
abbrev DensityByOpenIntersections := @exercise_3_7_iv

theorem exercise_3_7_v (A : Set X) :
    Dense A ↔ ∀ x, ∀ radius > 0, (ball x radius ∩ A).Nonempty :=
  Metric.dense_iff
abbrev DensityByBallIntersections := @exercise_3_7_v

theorem exercise_3_8 (A : Set X) :
    IsNowhereDense A ↔ ∀ x, ∀ radius > 0,
      ∃ y, ∃ inner > 0, ball y inner ⊆ ball x radius ∧ Disjoint (ball y inner) A := by
  rw [p043_l31, Metric.dense_iff]
  constructor
  · intro dense x radius positive
    obtain ⟨y, near, outside⟩ := dense x radius positive
    obtain ⟨inner, innerPos, contained⟩ :=
      Metric.isOpen_iff.mp (isOpen_ball.inter (p042_l31 A)) y ⟨near, outside⟩
    exact ⟨y, inner, innerPos, fun _ member => (contained member).1,
      disjoint_left.mpr fun _ member inA => interior_subset (contained member).2 inA⟩
  · intro holes x radius positive
    obtain ⟨y, inner, innerPos, contained, separated⟩ := holes x radius positive
    exact ⟨y, contained (mem_ball_self innerPos), (p042_l33 y A).mpr ⟨_, innerPos, separated⟩⟩
abbrev NowhereDenseBySubballs := @exercise_3_8

theorem exercise_3_9 [SeparableSpace X] (S : Set X) : SeparableSpace S := by
  letI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  infer_instance
abbrev SeparableMetricSubspace := @exercise_3_9

def nearer (A B : Set X) := {x | infDist x A < infDist x B}

theorem exercise_3_10_i (A B : Set X) :
    IsOpen (nearer A B) ∧ IsOpen (nearer B A) ∧ Disjoint (nearer A B) (nearer B A) :=
  ⟨isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt B),
    isOpen_lt (continuous_infDist_pt B) (continuous_infDist_pt A),
    disjoint_left.mpr fun x first second =>
      lt_asymm (show infDist x A < infDist x B from first)
        (show infDist x B < infDist x A from second)⟩
abbrev StrictDistanceRegionsDisjointOpen := @exercise_3_10_i

theorem exercise_3_10_ii_counterexample :
    IsClosed ({0} : Set ℝ) ∧ IsClosed (∅ : Set ℝ) ∧ Disjoint ({0} : Set ℝ) ∅ ∧
      ¬ ({0} : Set ℝ) ⊆ nearer {0} ∅ := by
  refine ⟨isClosed_singleton, isClosed_empty, by simp, fun contains => ?_⟩
  have nearerZero := contains (mem_singleton (0 : ℝ))
  simp [nearer, infDist_singleton, infDist_empty] at nearerZero
abbrev EmptyCompetitorPreventsContainment := exercise_3_10_ii_counterexample

-- `inhabitedA` and `inhabitedB` added because of Errata Copson-010.
theorem exercise_3_10_ii_corrected (closedA : IsClosed A) (closedB : IsClosed B)
    (apart : Disjoint A B) (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty) :
    A ⊆ nearer A B ∧ B ⊆ nearer B A := by
  constructor
  · intro x member
    change infDist x A < infDist x B
    rw [infDist_zero_of_mem member]
    exact (closedB.notMem_iff_infDist_pos inhabitedB).mp (disjoint_left.mp apart member)
  · intro x member
    change infDist x B < infDist x A
    rw [infDist_zero_of_mem member]
    exact (closedA.notMem_iff_infDist_pos inhabitedA).mp (disjoint_left.mp apart.symm member)
abbrev StrictDistanceRegionsContainClosedSets := @exercise_3_10_ii_corrected

end Copson.MetricSpaces.Chapter03
