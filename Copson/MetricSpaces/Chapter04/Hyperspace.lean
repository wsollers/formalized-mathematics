import Copson.MetricSpaces.Chapter03.DirectedDistance
import Copson.MetricSpaces.Chapter04.WeightedProducts
import Mathlib.Topology.MetricSpace.Closeds

noncomputable section
open Set Metric Filter Topology TopologicalSpace
namespace Copson.MetricSpaces.Chapter04
open Chapter02 Chapter03

variable {X : Type*} [MetricSpace X]

def closedDistance (A B : ClosedMembers X) :=
  max (DirectedDistance A.val B.val) (DirectedDistance B.val A.val)

def asClosed (A : ClosedMembers X) : Closeds X := ⟨A.val, A.property.1⟩

variable (bounded : IsBoundedMetric (dist : X → X → ℝ))
include bounded

lemma finiteHausdorff (A B : ClosedMembers X) : hausdorffEDist A.val B.val ≠ ⊤ := by
  obtain ⟨bound, _, upper⟩ := bounded
  have small (C : ClosedMembers X) : Bornology.IsBounded C.val := by
    obtain ⟨center, _⟩ := C.property.2
    exact (isBounded_iff_subset_closedBall center).mpr ⟨bound, fun x _ => upper x center⟩
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded A.property.2 B.property.2 (small A) (small B)

theorem exercise_4_10_distance (A B : ClosedMembers X) :
    closedDistance A B = hausdorffDist A.val B.val := by
  have directed (C D : ClosedMembers X) :
      IsLUB ((fun x => infDist x C.val) '' D.val) (DirectedDistance C.val D.val) := by
    refine isLUB_csSup (D.property.2.image _) ?_
    refine ⟨hausdorffDist D.val C.val, ?_⟩
    rintro _ ⟨x, member, rfl⟩
    exact infDist_le_hausdorffDist_of_mem member (finiteHausdorff bounded D C)
  apply le_antisymm
  · apply max_le
    · rw [hausdorffDist_comm]
      apply (directed A B).2
      rintro _ ⟨x, member, rfl⟩
      exact infDist_le_hausdorffDist_of_mem member (finiteHausdorff bounded B A)
    · apply (directed B A).2
      rintro _ ⟨x, member, rfl⟩
      exact infDist_le_hausdorffDist_of_mem member (finiteHausdorff bounded A B)
  · exact hausdorffDist_le_of_infDist (p025_l25 (exercise_3_19_iv bounded) A B)
      (fun x member => ((directed B A).1 ⟨x, member, rfl⟩).trans (le_max_right _ _))
      (fun x member => ((directed A B).1 ⟨x, member, rfl⟩).trans (le_max_left _ _))
abbrev DirectedMaximumIsHausdorff := @exercise_4_10_distance

private lemma hyperspaceComplete [CompleteSpace X] :
    CompleteFor (closedDistance (X := X)) := by
  letI : MetricSpace (ClosedMembers X) := metricOfLaws (exercise_3_19_iv bounded)
  have preserves : Isometry (asClosed (X := X)) := by
    intro A B
    rw [edist_dist A B]
    change hausdorffEDist A.val B.val = ENNReal.ofReal (closedDistance A B)
    rw [exercise_4_10_distance bounded, hausdorffDist,
      ENNReal.ofReal_toReal (finiteHausdorff bounded A B)]
  apply (completeFor_iff (X := ClosedMembers X)).mpr
  apply (completeSpace_iff_isComplete_range preserves.isUniformInducing).mpr
  apply IsClosed.isComplete
  apply isClosed_of_closure_subset
  intro limit adherent
  obtain ⟨_, ⟨member, rfl⟩, near⟩ := EMetric.mem_closure_iff.mp adherent 1 one_pos
  have finite : hausdorffEDist member.val (limit : Set X) ≠ ⊤ := by
    rw [hausdorffEDist_comm]
    exact (near.trans_le le_top).ne
  exact ⟨⟨limit, limit.isClosed, nonempty_of_hausdorffEDist_ne_top member.property.2 finite⟩, rfl⟩

-- Closure of each tail union taken because of Errata Copson-019.
theorem exercise_4_10 [CompleteSpace X] (terms : ℕ → ClosedMembers X)
    (cauchy : CauchyFor closedDistance terms) :
    ∃ limit : ClosedMembers X, Tendsto (fun n => closedDistance (terms n) limit) atTop (𝓝 0) ∧
      limit.val = ⋂ n, closure (⋃ m ≥ n, (terms m).val) := by
  obtain ⟨limit, converges⟩ := hyperspaceComplete bounded terms cauchy
  have close {ε : ℝ} (positive : 0 < ε) :
      ∀ᶠ n in atTop, hausdorffDist (terms n).val limit.val < ε := by
    simpa only [exercise_4_10_distance bounded] using converges.eventually (gt_mem_nhds positive)
  refine ⟨limit, converges, Set.ext fun point => ⟨fun member => mem_iInter.mpr fun n => ?_,
    fun member => ?_⟩⟩
  · refine Metric.mem_closure_iff.mpr fun ε positive => ?_
    obtain ⟨m, late, near⟩ := ((eventually_ge_atTop n).and (close positive)).exists
    obtain ⟨y, inside, small⟩ := exists_dist_lt_of_hausdorffDist_lt' member near
      (finiteHausdorff bounded _ _)
    exact ⟨y, mem_iUnion₂.mpr ⟨m, late, inside⟩, by rwa [dist_comm]⟩
  · apply limit.property.1.closure_subset
    refine Metric.mem_closure_iff.mpr fun ε positive => ?_
    obtain ⟨start, control⟩ := eventually_atTop.mp (close (half_pos positive))
    obtain ⟨y, inside, small⟩ :=
      Metric.mem_closure_iff.mp (mem_iInter.mp member start) _ (half_pos positive)
    obtain ⟨m, late, memberY⟩ := mem_iUnion₂.mp inside
    obtain ⟨z, memberZ, near⟩ := exists_dist_lt_of_hausdorffDist_lt memberY (control m late)
      (finiteHausdorff bounded _ _)
    exact ⟨z, memberZ, by linarith [dist_triangle point y z]⟩
abbrev CompleteClosedSetsByTailClosures := @exercise_4_10

omit bounded in
theorem exercise_4_10_hint_counterexample :
    ∃ terms : ℕ → ClosedMembers (Icc (0 : ℝ) 1), CauchyFor closedDistance terms ∧
      (⋂ n, ⋃ m ≥ n, (terms m).val) = ∅ := by
  let points : ℕ → Icc (0 : ℝ) 1 := fun n =>
    ⟨1 / ((n : ℝ) + 1), by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let terms : ℕ → ClosedMembers (Icc (0 : ℝ) 1) := fun n =>
    ⟨{points n}, isClosed_singleton, singleton_nonempty _⟩
  have boundedInterval : IsBoundedMetric (dist : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ) := by
    refine ⟨1, one_pos, fun x y => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]
  have tends : Tendsto (Subtype.val ∘ points) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨terms, ?_, eq_empty_iff_forall_notMem.mpr fun x inside => ?_⟩
  · have cauchy := (isometryCauchy isometry_subtype_coe _).mp tends.cauchySeq
    simpa only [CauchyFor, exercise_4_10_distance boundedInterval, terms, hausdorffDist_singleton]
      using Metric.cauchySeq_iff.mp cauchy
  · obtain ⟨m, _, first⟩ := mem_iUnion₂.mp (mem_iInter.mp inside 0)
    obtain ⟨n, later, second⟩ := mem_iUnion₂.mp (mem_iInter.mp inside (m + 1))
    have same : points m = points n := (show x = points m from first).symm.trans second
    have smaller : (points n).val < (points m).val :=
      one_div_lt_one_div_of_lt (by positivity)
        (by exact add_lt_add_left (Nat.cast_lt.mpr (show m < n from later)) _)
    exact smaller.ne (congrArg Subtype.val same).symm
abbrev TailUnionsCanMissTheLimit := exercise_4_10_hint_counterexample

end Copson.MetricSpaces.Chapter04
