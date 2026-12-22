import OSearcoid.MetricSpaces.Chapter03.Closure
import OSearcoid.MetricSpaces.Chapter03.Graphs
import Mathlib.Tactic.TautoSet

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter02 Chapter03

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p071_l09 :
    Boundary (Icc (0 : ℝ) 1) ⊆ Icc 0 1 ∧
    Ioo (0 : ℝ) 1 ∩ Boundary (Ioo 0 1) = ∅ ∧
    ∀ x : ℝ, PointDistance x rationalLine = 0 := by
  refine ⟨isClosed_Icc.frontier_subset, ?_, fun x => (example_2_2_3 x).1⟩
  rw [exercise_3_1 zero_lt_one]
  ext x
  simp only [mem_inter_iff, mem_Ioo, mem_insert_iff, mem_singleton_iff, notMem_empty, iff_false]
  rintro ⟨⟨above, below⟩, rfl | rfl⟩ <;> linarith
abbrev UnitIntervalsAndRationalApproximation := p071_l09

theorem theorem_4_1_1 (S : Set X) :
    (Boundary S ∩ S = ∅ ↔ S = interior S) ∧
    (S = interior S ↔ AccumulationPoints Sᶜ ∩ S = ∅) := by
  constructor
  · rw [definition_3_6_1_interior]
    simp only [Set.ext_iff, mem_inter_iff, mem_sdiff, notMem_empty]; grind
  rw [theorem_3_6_8_ii]
  simp only [Set.ext_iff, mem_inter_iff, mem_sdiff, notMem_empty]; grind
abbrev ThreeOpennessCriteria := @theorem_4_1_1

theorem theorem_4_1_2 (S : Set X) :
    (Boundary S ⊆ S ↔ S = closure S) ∧ (S = closure S ↔ AccumulationPoints S ⊆ S) := by
  constructor
  · rw [definition_3_6_1_closure, eq_comm, union_eq_left]
  rw [theorem_3_6_8_i, eq_comm, union_eq_left]
abbrev ThreeClosednessCriteria := @theorem_4_1_2

theorem definition_4_1_3_open (S : Set X) : IsOpen S ↔ S ∩ Boundary S = ∅ := by
  rw [inter_comm, (theorem_4_1_1 S).1]
  exact interior_eq_iff_isOpen.symm.trans eq_comm
abbrev OpenByBoundaryAvoidance := @definition_4_1_3_open

theorem definition_4_1_3_closed (S : Set X) : IsClosed S ↔ Boundary S ⊆ S :=
  frontier_subset_iff_isClosed.symm
abbrev ClosedByBoundaryContainment := @definition_4_1_3_closed

theorem theorem_4_1_4 (S : Set X) : IsClosed S ↔ IsOpen Sᶜ := isOpen_compl_iff.symm
abbrev ClosedExactlyWhenComplementOpen := @theorem_4_1_4

theorem example_4_1_5 : ¬ IsOpen rationalLine ∧ ¬ IsClosed rationalLine := by
  obtain ⟨outside, irrational⟩ := dense_irrational.nonempty
  constructor
  · intro opened
    have member : (0 : ℝ) ∈ interior rationalLine := opened.interior_eq.symm ▸
      (show (0 : ℝ) ∈ rationalLine from ⟨0, by simp⟩)
    rw [example_3_6_3.2.2.1] at member
    exact member
  intro closed
  change outside ∉ rationalLine at irrational
  apply irrational
  rw [← closed.closure_eq, example_3_6_3.1]
  trivial
abbrev RationalsNeitherOpenNorClosed := example_4_1_5

theorem example_4_1_6 (center : X) {r : ℝ} (_positive : 0 < r) :
    IsOpen (ball center r) := isOpen_ball
abbrev StrictMetricBallsOpen := @example_4_1_6

theorem p073_l15 {center z : X} {r : ℝ} (inside : z ∈ ball center r) :
    ∃ s ∈ Ioo 0 r, dist center z < r - s ∧ ball z s ⊆ ball center r ∧
      (∀ w ∉ ball center r, s < dist z w) ∧
      ENNReal.ofReal s ≤ PointDistance z (ball center r)ᶜ := by
  rw [mem_ball, dist_comm] at inside
  let s := (r - dist center z) / 2
  have gap : s < r - dist center z := by unfold s; linarith
  have separated (w : X) (outside : w ∉ ball center r) : s < dist z w := by
    rw [mem_ball, dist_comm, not_lt] at outside
    linarith [dist_triangle center z w]
  refine ⟨s, ⟨by unfold s; linarith, by linarith [dist_nonneg (x := center) (y := z)]⟩,
    by linarith, ?_, separated, le_infEDist.mpr ?_⟩
  · intro w near
    rw [mem_ball, dist_comm] at near
    exact Classical.byContradiction fun outside => (separated w outside).not_ge near.le
  intro w outside
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (separated w outside).le
abbrev InteriorBallAndExteriorClearance := @p073_l15

theorem example_4_1_7 (S : Set X) : IsClosed (Boundary S) := isClosed_frontier
abbrev EveryFrontierClosed := @example_4_1_7

theorem example_4_1_8_finite {S : Set X} (finite : S.Finite) : IsClosed S :=
  finite.isClosed
abbrev FiniteMetricSubsetClosed := @example_4_1_8_finite

theorem example_4_1_8_singleton (x : X) :
    IsClosed ({x} : Set X) ∧ (IsOpen ({x} : Set X) ↔ x ∈ IsolatedPoints univ) := by
  refine ⟨isClosed_singleton, ?_⟩
  rw [definition_4_1_3_open, singleton_inter_eq_empty, p054_l14, compl_eq_univ_sdiff]
  simp [IsolatedPoints, definition_2_5_1]
abbrev OpenSingletonExactlyAtIsolatedPoint := @example_4_1_8_singleton

theorem example_4_1_9 {a b : ℝ} (order : a < b) :
    IsClosed (Icc a b) ∧ IsClosed (Ici a) ∧ IsClosed (Iic b) ∧
    IsOpen (Ioo a b) ∧ IsOpen (Ioi a) ∧ IsOpen (Iio b) ∧
    IsClosed (Icc a a) ∧ IsClopen (univ : Set ℝ) ∧
    (¬ IsOpen (Ico a b) ∧ ¬ IsClosed (Ico a b)) ∧
    (¬ IsOpen (Ioc a b) ∧ ¬ IsClosed (Ioc a b)) := by
  refine ⟨isClosed_Icc, isClosed_Ici, isClosed_Iic, isOpen_Ioo, isOpen_Ioi, isOpen_Iio,
    isClosed_Icc, isClopen_univ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro opened
    have member := opened.interior_eq.symm.subset (left_mem_Ico.mpr order)
    rw [interior_Ico] at member
    exact lt_irrefl a member.1
  · intro closed
    have member := closed.frontier_subset (by rw [frontier_Ico order]; simp : b ∈ frontier (Ico a b))
    exact lt_irrefl b member.2
  · intro opened
    have member := opened.interior_eq.symm.subset (right_mem_Ioc.mpr order)
    rw [interior_Ioc] at member
    exact lt_irrefl b member.2
  intro closed
  have member := closed.frontier_subset (by rw [frontier_Ioc order]; simp : a ∈ frontier (Ioc a b))
  exact lt_irrefl a member.1
abbrev ClassificationOfRealIntervals := @example_4_1_9

theorem p071_l19 : ¬ IsOpen (Ico (0 : ℝ) 1) ∧ ¬ IsClosed (Ico (0 : ℝ) 1) :=
  (example_4_1_9 zero_lt_one).2.2.2.2.2.2.2.2.1
abbrev HalfOpenUnitIntervalNeither := p071_l19

theorem example_4_1_10 :
    IsOpen {z : ℂ | 0 < z.im} ∧ IsClosed {z : ℂ | 0 ≤ z.im} ∧
    Boundary {z : ℂ | 0 < z.im} = {z | z.im = 0} ∧
    Boundary {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := by
  refine ⟨isOpen_lt continuous_const Complex.continuous_im,
    isClosed_le continuous_const Complex.continuous_im, ?_, ?_⟩
  · change frontier (Complex.im ⁻¹' Ioi 0) = _
    rw [Complex.frontier_preimage_im, frontier_Ioi]; rfl
  change frontier (Complex.im ⁻¹' Ici 0) = _
  rw [Complex.frontier_preimage_im, frontier_Ici]; rfl
abbrev UpperHalfPlanesAndRealAxis := example_4_1_10

theorem example_4_1_11 : IsClosed cantorSet := isClosed_cantorSet
abbrev CantorSubsetClosed := example_4_1_11

theorem p074_l13 : IsClosed hyperbola ∧
    IsClosed (Subtype.val ⁻¹' hyperbola : Set {p : Plane // p 0 ≠ 0}) := by
  have closed := (definition_4_1_3_closed hyperbola).mpr example_3_3_4.subset
  exact ⟨closed, closed.preimage continuous_subtype_val⟩
abbrev ReciprocalGraphClosedInBothPlanes := p074_l13

theorem p074_l15 {f : X → Y} (continuous : Continuous f) :
    IsClosed {p : X × Y | p.2 = f p.1} :=
  frontier_subset_iff_isClosed.mp (p060_l19 continuous)
abbrev ContinuousMapHasClosedRelativeGraph := @p074_l15

def puncturedSineGraph : Set Plane := {p | p 0 ≠ 0 ∧ p 1 = Real.sin (1 / p 0)}

theorem p074_l17 : ¬ IsClosed sineGraph ∧ ¬ IsClosed puncturedSineGraph ∧
    IsClosed (Subtype.val ⁻¹' sineGraph : Set {p : Plane // p 0 ≠ 0}) ∧
    IsClosed {p : {x : ℝ // x ≠ 0} × ℝ | p.2 = Real.sin (1 / p.1.val)} := by
  have extra := example_3_3_5_axis (show (0 : Plane) ∈ axisSegment by
    norm_num [axisSegment])
  refine ⟨fun closed => extra.2 (closed.frontier_subset extra.1), ?_,
    frontier_subset_iff_isClosed.mp ?_,
    p074_l15 (f := fun x : {x : ℝ // x ≠ 0} => Real.sin (1 / x.val)) ?_⟩
  · intro closed
    have subset : sineGraph ⊆ puncturedSineGraph := fun _ member => ⟨member.1.ne', member.2⟩
    have impossible := closure_minimal subset closed (frontier_subset_closure extra.1)
    exact impossible.1 rfl
  · intro p boundary
    have projected : p.val ∈ Boundary sineGraph :=
      continuous_subtype_val.frontier_preimage_subset _ boundary
    rw [exercise_3_4] at projected
    exact projected.resolve_right fun axis => p.property axis.1
  exact Real.continuous_sin.comp (continuous_const.div continuous_subtype_val fun x => x.property)
abbrev OscillatingGraphRequiresDomainRestriction := p074_l17

def ambientGraph {S : Set ℝ} (f : S → ℝ) : Set (ℝ × ℝ) :=
  Prod.map Subtype.val id '' {p : S × ℝ | p.2 = f p.1}

theorem question_4_1_12 (S : Set ℝ) :
    (∀ f : S → ℝ, Continuous f → IsClosed (ambientGraph f)) ↔ IsClosed S := by
  constructor
  · intro graphs
    have sectionMap : Continuous (fun x : ℝ => (x, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have trace : (fun x : ℝ => (x, (0 : ℝ))) ⁻¹' ambientGraph (fun _ : S => 0) = S := by
      ext x
      constructor
      · rintro ⟨⟨a, b⟩, _, equality⟩
        exact (show a.val = x from congrArg Prod.fst equality) ▸ a.property
      intro member
      exact ⟨(⟨x, member⟩, 0), rfl, rfl⟩
    have closed := (graphs (fun _ => 0) continuous_const).preimage sectionMap
    rw [trace] at closed
    exact closed
  intro closed f continuous
  have identity : Topology.IsClosedEmbedding (@id ℝ) := .id
  exact (closed.isClosedEmbedding_subtypeVal.prodMap identity).isClosedMap _ (p074_l15 continuous)
abbrev AllAmbientContinuousGraphsClosedExactlyOnClosedDomains := question_4_1_12

theorem example_4_1_13 (X : Type*) [MetricSpace X] :
    IsClopen (∅ : Set X) ∧ IsClopen (univ : Set X) := ⟨isClopen_empty, isClopen_univ⟩
abbrev EmptyAndFullSubsetsClopen := @example_4_1_13

theorem exercise_4_1 (A : Set X) : Boundary A = ∅ ↔ IsOpen A ∧ IsClosed A :=
  isClopen_iff_frontier_eq_empty.symm.trans and_comm
abbrev EmptyBoundaryExactlyClopen := @exercise_4_1

theorem theorem_4_1_14_i (S : Set X) :
    IsGreatest {U : Set X | U ⊆ S ∧ IsOpen U} (interior S) :=
  ⟨⟨interior_subset, isOpen_interior⟩, fun _ member => interior_maximal member.1 member.2⟩
abbrev InteriorIsGreatestOpenPart := @theorem_4_1_14_i

theorem theorem_4_1_14_ii (S : Set X) :
    IsLeast {F : Set X | S ⊆ F ∧ IsClosed F} (closure S) :=
  ⟨⟨subset_closure, isClosed_closure⟩, fun _ member => closure_minimal member.1 member.2⟩
abbrev ClosureIsLeastClosedEnvelope := @theorem_4_1_14_ii

end OSearcoid.MetricSpaces.Chapter04
