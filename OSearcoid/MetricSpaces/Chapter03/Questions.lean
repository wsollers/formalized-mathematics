import OSearcoid.MetricSpaces.Chapter03.Closure
import OSearcoid.MetricSpaces.Chapter02.RealExamples
import OSearcoid.MetricSpaces.Chapter02.SetDistance
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter01 Chapter02
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {A B S : Set X} {x : X}

private theorem distanceByEndpoints {a b t : ℝ} {U : Set ℝ}
    (left : a ∈ closure U) (right : b ∈ closure U)
    (lower : ∀ u ∈ U, min |t-a| |t-b| ≤ |t-u|) :
    PointDistance t U = ENNReal.ofReal (min |t-a| |t-b|) := by
  apply le_antisymm
  · rcases le_total |t-a| |t-b| with first | second
    · rw [min_eq_left first]
      simpa only [edist_dist, Real.dist_eq] using (pointDistance_le_closure (x := t) left)
    · rw [min_eq_right second]
      simpa only [edist_dist, Real.dist_eq] using (pointDistance_le_closure (x := t) right)
  apply le_infEDist.mpr
  intro u member
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (lower u member)

theorem p297_l15 {a b t : ℝ} (between : t ∈ Ioo a b) :
    PointDistance t (Ioo a b)ᶜ = ENNReal.ofReal (min |t-a| |t-b|) ∧
    PointDistance t (Ioo a b)ᶜ ≠ 0 := by
  constructor
  · refine distanceByEndpoints (subset_closure (by simp)) (subset_closure (by simp)) ?_
    intro u outside
    simp only [mem_compl_iff, mem_Ioo] at outside between
    simp only [min_le_iff, abs_eq_max_neg, max_le_iff, le_max_iff]
    grind
  have core : t ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  rw [theorem_3_6_10_iii] at core
  exact (show 0 < PointDistance t (Ioo a b)ᶜ from core).ne'
abbrev DistanceFromInteriorToIntervalComplement := @p297_l15

theorem p297_l16 {a b t : ℝ} (order : a < b) (outside : t ∉ Icc a b) :
    PointDistance t (Ioo a b) = ENNReal.ofReal (min |t-a| |t-b|) ∧
    PointDistance t (Ioo a b) ≠ 0 := by
  constructor
  · refine distanceByEndpoints (by rw [closure_Ioo order.ne]; exact left_mem_Icc.mpr order.le)
      (by rw [closure_Ioo order.ne]; exact right_mem_Icc.mpr order.le) ?_
    intro u member
    simp only [mem_Icc, mem_Ioo] at outside member
    simp only [min_le_iff, abs_eq_max_neg, max_le_iff, le_max_iff]
    grind
  intro zero
  exact outside (by rw [← closure_Ioo order.ne]; exact mem_closure_iff_infEDist_zero.mpr zero)
abbrev DistanceFromOutsideToOpenInterval := @p297_l16

theorem p297_l17 {a b : ℝ} (order : a < b) :
    IsGLB (Ioo a b) a ∧ IsLUB (Ioo a b) b ∧
    PointDistance a (Ioo a b) = 0 ∧ PointDistance b (Ioo a b) = 0 :=
  ⟨isGLB_Ioo order, isLUB_Ioo order,
    mem_closure_iff_infEDist_zero.mp ((isGLB_Ioo order).mem_closure (nonempty_Ioo.mpr order)),
    mem_closure_iff_infEDist_zero.mp ((isLUB_Ioo order).mem_closure (nonempty_Ioo.mpr order))⟩
abbrev OpenIntervalExtremaHaveZeroDistance := @p297_l17

theorem exercise_3_2 (contains : Boundary B ⊆ A) (included : A ⊆ B) :
    Boundary B ⊆ Boundary A :=
  fun _ edge => ⟨subset_closure (contains edge), fun core => edge.2 (interior_mono included core)⟩
abbrev NestedBoundaryReversal := @exercise_3_2

theorem exercise_3_3 (isolated : x ∈ IsolatedPoints S) :
    x ∈ Boundary S ↔ x ∉ IsolatedPoints (univ : Set X) := by
  rw [theorem_3_1_6_ii isolated.1, ← theorem_2_6_4_ii (mem_univ x)]
  have notLimit : x ∉ derivedSet S := by
    rw [← accumulation_eq_derivedSet]
    exact isolated.2
  have split : derivedSet (univ : Set X) = derivedSet S ∪ derivedSet Sᶜ := by
    rw [← derivedSet_union, union_compl_self]
  rw [accumulation_eq_derivedSet, accumulation_eq_derivedSet, split, mem_union]
  simp [notLimit]
abbrev IsolatedMemberBoundaryCriterion := @exercise_3_3

theorem exercise_3_5_inter :
    ¬Boundary rationalLine ∩ Boundary rationalLineᶜ ⊆ Boundary (rationalLine ∩ rationalLineᶜ) := by
  rw [example_3_2_4.1, example_3_2_4.2.1, inter_compl_self, Boundary, frontier_empty]
  simp
abbrev CommonBoundariesMissIntersectionBoundary := exercise_3_5_inter

theorem exercise_3_5_union :
    ¬Boundary rationalLine ∩ Boundary rationalLineᶜ ⊆ Boundary (rationalLine ∪ rationalLineᶜ) := by
  rw [example_3_2_4.1, example_3_2_4.2.1, union_compl_self, Boundary, frontier_univ]
  simp
abbrev CommonBoundariesMissUnionBoundary := exercise_3_5_union

theorem exercise_3_6 : reciprocals.Countable ∧ Boundary reciprocals \ reciprocals = {0} := by
  refine ⟨countable_range _, ?_⟩
  ext t
  rw [mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨edge, outside⟩
    have limit := (theorem_3_1_6_i outside).mp edge
    rwa [example_2_6_3.1, mem_singleton_iff] at limit
  rintro rfl
  exact ⟨(theorem_3_1_6_i example_2_6_3.2.1).mpr (by rw [example_2_6_3.1]; simp),
    example_2_6_3.2.1⟩
abbrev CountableSetWithOneExternalBoundaryPoint := exercise_3_6

def constantMaps : Set (Segment → Segment) := {f | ∀ x y, f x = f y}

private theorem nearbyValue (v : Segment) {ε : ℝ} (positive : 0 < ε) :
    ∃ w : Segment, w ≠ v ∧ |v.val - w.val| < ε := by
  by_cases zero : v.val = 0
  · let t := min 1 (ε/2)
    have up : 0 < t := lt_min zero_lt_one (half_pos positive)
    refine ⟨⟨t, up.le, min_le_left _ _⟩, fun same => up.ne' ((congrArg Subtype.val same).trans zero), ?_⟩
    change |v.val - t| < ε
    rw [zero, zero_sub, abs_neg, abs_of_pos up]
    exact (min_le_right _ _).trans_lt (half_lt_self positive)
  let t := min v.val (ε/2)
  have up : 0 < t := lt_min (lt_of_le_of_ne v.property.1 (Ne.symm zero)) (half_pos positive)
  refine ⟨⟨v.val - t, sub_nonneg.mpr (min_le_left _ _), by linarith [v.property.2]⟩, ?_, ?_⟩
  · intro same
    have impossible : v.val - t = v.val := congrArg Subtype.val same
    linarith
  change |v.val - (v.val - t)| < ε
  rw [sub_sub_cancel, abs_of_pos up]
  exact (min_le_right _ _).trans_lt (half_lt_self positive)

theorem exercise_3_7 :
    letI := example_1_1_17.toSpace
    Boundary constantMaps = constantMaps := by
  classical
  letI uniformMetricSpace := example_1_1_17.toSpace
  letI := uniformMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let left : Segment := ⟨0, le_rfl, zero_le_one⟩
  let right : Segment := ⟨1, zero_le_one, le_rfl⟩
  letI : Nonempty Segment := ⟨left⟩
  have evaluation (t : Segment) : Continuous (fun f : Segment → Segment => f t) := by
    suffices LipschitzWith 1 (fun f : Segment → Segment => f t) from this.continuous
    apply LipschitzWith.mk_one
    intro f g
    change |(f t).val - (g t).val| ≤ ⨆ i, |(f i).val - (g i).val|
    apply le_ciSup _ t
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [abs_le]
    constructor <;> linarith [(f i).property.1, (f i).property.2, (g i).property.1, (g i).property.2]
  have closed : IsClosed constantMaps := by
    have description : constantMaps = ⋂ x : Segment, ⋂ y : Segment, {f | f x = f y} := by
      ext f
      simp only [constantMaps, mem_setOf_eq, mem_iInter]
    rw [description]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (evaluation x) (evaluation y)
  refine Subset.antisymm closed.frontier_subset fun f constant => ?_
  rw [Boundary, frontier_eq_closure_inter_closure]
  refine ⟨subset_closure constant, Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  obtain ⟨w, different, close⟩ := nearbyValue (f left) positive
  let g := Function.update f left w
  refine ⟨g, fun constantG => ?_, ?_⟩
  · have unequal : right ≠ left := by simp [right, left]
    have equality := constantG left right
    simp only [g, Function.update_self, Function.update_of_ne unequal] at equality
    exact different (equality.trans (constant right left))
  change (⨆ i, |(f i).val - (g i).val|) < ε
  refine lt_of_le_of_lt (ciSup_le fun i => ?_) close
  by_cases same : i = left
  · subst i; simp [g]
  · simp [g, Function.update_of_ne same, abs_nonneg]
abbrev ConstantMapsAreTheirUniformBoundary := exercise_3_7

theorem exercise_3_12_interior {S : Set ℝ} (countable : S.Countable) : interior S = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (countable.dense_compl ℝ)
abbrev CountableRealSetsHaveEmptyInterior := @exercise_3_12_interior

theorem exercise_3_12_boundary {S : Set ℝ} (countable : S.Countable) : S ⊆ Boundary S := by
  rw [Boundary, frontier, exercise_3_12_interior countable, sdiff_empty]
  exact subset_closure
abbrev CountableRealSetsLieOnBoundary := @exercise_3_12_boundary

theorem exercise_3_13 :
    letI discreteSpace := (example_1_1_7 ℕ).toSpace
    letI := discreteSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ S : Set ℕ, S.Nonempty → S.Countable → (interior S).Nonempty := by
  letI discreteSpace := (example_1_1_7 ℕ).toSpace.toPseudoMetricSpace
  letI := discreteSpace.toUniformSpace.toTopologicalSpace
  rintro S ⟨n, member⟩ _
  refine ⟨n, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
  intro m near
  change discrete m n < 1 at near
  by_cases same : m = n
  · exact same.symm ▸ member
  · simp [discrete, same] at near
abbrev DiscreteNaturalsHaveNoThinNonemptySets := exercise_3_13

theorem exercise_3_14_a (A : Set X) : interior A ∪ Boundary A = closure A :=
  (closure_eq_interior_union_frontier A).symm
abbrev InteriorAndBoundaryFillClosure := @exercise_3_14_a

theorem exercise_3_14_b (A : Set X) : Boundary A = closure A ∩ closure Aᶜ :=
  frontier_eq_closure_inter_closure
abbrev BoundaryByTwoClosures := @exercise_3_14_b

theorem exercise_3_15 : Boundary rationalLine = univ ∧ Boundary (closure rationalLine) = ∅ ∧
    Boundary rationalLine ≠ Boundary (closure rationalLine) := by
  rw [example_3_2_4.1, example_3_6_3.1, Boundary, frontier_univ]
  simp
abbrev ClosureCanEraseBoundary := exercise_3_15

theorem exercise_3_16 : Diameter (interior rationalLine) ≠ Diameter rationalLine := by
  rw [example_3_6_12_diameter.1, example_3_6_12_diameter.2]
  exact bot_ne_top
abbrev InteriorCanReduceDiameter := exercise_3_16

theorem exercise_3_17 (S : Set X) : closure S = AccumulationPoints S ∪ IsolatedPoints S := by
  rw [theorem_3_6_8_i]
  ext t
  have partition : t ∈ IsolatedPoints S ↔ t ∈ S ∧ t ∉ AccumulationPoints S := Iff.rfl
  simp only [mem_union, partition]
  tauto
abbrev ClosureSplitsIntoLimitsAndIsolatedPoints := @exercise_3_17

theorem exercise_3_18 (A B : Set X) : SetDistance (closure A) (closure B) = SetDistance A B := by
  have right (S T : Set X) : SetDistance S (closure T) = SetDistance S T := by
    change (⨅ s ∈ S, infEDist s (closure T)) = ⨅ s ∈ S, infEDist s T
    simp only [infEDist_closure]
  rw [right, example_2_7_4_symmetry (closure A) B, right, example_2_7_4_symmetry B A]
abbrev SetDistanceIgnoresBothClosures := @exercise_3_18

theorem exercise_3_19 :
    (interior rationalLine)ᶜ = univ ∧ closure (closure rationalLine)ᶜ = ∅ ∧
    (interior rationalLine)ᶜ ≠ closure (closure rationalLine)ᶜ := by
  rw [example_3_6_3.2.2.1, example_3_6_3.1, compl_empty, compl_univ, closure_empty]
  simp
abbrev ClosingBeforeComplementCanLosePoints := exercise_3_19

end OSearcoid.MetricSpaces.Chapter03
