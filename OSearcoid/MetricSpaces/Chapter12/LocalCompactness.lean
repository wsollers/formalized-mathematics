import OSearcoid.MetricSpaces.Chapter12.CompactSets
import OSearcoid.MetricSpaces.Chapter10.Category
import OSearcoid.MetricSpaces.Chapter10.Completion
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.RatLemmas

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Metric Bornology Filter Chapter01 Chapter04 Chapter07
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p228_l33 :
    (CompactSpace X → definition_7_11_2 X) ∧ (definition_7_11_2 X → CompleteSpace X) :=
  ⟨fun compact => (theorem_12_1_3_viii.mp compact).2,
    fun nearest => (theorem_7_11_1_v.mp nearest).1⟩
abbrev CompactnessImpliesNearestPointsWhichImplyCompleteness := @p228_l33

theorem theorem_12_6_1_ii :
    definition_7_11_2 X ↔ ∀ S : Set X, IsClosed S → IsBounded S → IsCompact S := by
  rw [theorem_7_11_1_i]
  exact ⟨fun proper _ closed bounded => isCompact_of_isClosed_isBounded closed bounded,
    fun test => ⟨fun _ _ => test _ isClosed_closedBall isBounded_closedBall⟩⟩
abbrev NearestPointsExactlyWhenClosedBoundedSetsAreCompact := @theorem_12_6_1_ii

theorem theorem_12_6_1_iii :
    definition_7_11_2 X ↔ ∀ x : X, ∀ r > 0, IsCompact (closedBall x r) := by
  rw [theorem_7_11_1_i]
  refine ⟨fun proper x r _ => isCompact_closedBall x r, fun test => ⟨fun x r => ?_⟩⟩
  exact (test x (max r 1) (lt_max_of_lt_right zero_lt_one)).of_isClosed_subset
    isClosed_closedBall (closedBall_subset_closedBall (le_max_left _ _))
abbrev NearestPointsExactlyWhenPositiveClosedBallsAreCompact := @theorem_12_6_1_iii

def theorem_12_7_1_iv (x : X) :=
  ∃ U K : Set X, IsOpen U ∧ IsCompact K ∧ x ∈ U ∧ U ⊆ K
abbrev CompactNeighborhood {X : Type*} [MetricSpace X] := @theorem_12_7_1_iv X _

theorem theorem_12_7_1_i (x : X) : CompactNeighborhood x ↔
    ∃ r > 0, ∀ s ∈ Ioc (0 : ℝ) r, IsCompact (closedBall x s) := by
  constructor
  · rintro ⟨U, K, opened, compact, member, sub⟩
    obtain ⟨r, positive, contained⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds member)
    refine ⟨r / 2, half_pos positive, fun s range =>
      compact.of_isClosed_subset isClosed_closedBall ?_⟩
    exact (closedBall_subset_ball (range.2.trans_lt (half_lt_self positive))).trans
      (contained.trans sub)
  rintro ⟨radius, positive, small⟩
  exact ⟨_, _, isOpen_ball, small radius ⟨positive, le_rfl⟩,
    mem_ball_self positive, ball_subset_closedBall⟩
abbrev CompactNeighborhoodExactlyWhenAllSmallClosedBallsAreCompact := @theorem_12_7_1_i

theorem theorem_12_7_1_ii (x : X) : CompactNeighborhood x ↔
    ∃ r > 0, IsCompact (closedBall x r) := by
  constructor
  · intro neighborhood
    obtain ⟨r, positive, small⟩ := (theorem_12_7_1_i x).mp neighborhood
    exact ⟨r, positive, small r ⟨positive, le_rfl⟩⟩
  rintro ⟨r, positive, compact⟩
  exact ⟨_, _, isOpen_ball, compact, mem_ball_self positive, ball_subset_closedBall⟩
abbrev ACompactPositiveClosedBallSufficesLocally := @theorem_12_7_1_ii

theorem theorem_12_7_1_iii (x : X) : CompactNeighborhood x ↔
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) := by
  constructor
  · rintro ⟨U, K, opened, compact, member, sub⟩
    exact ⟨U, opened, member, compact.of_isClosed_subset isClosed_closure
      (closure_minimal sub compact.isClosed)⟩
  rintro ⟨U, opened, member, compact⟩
  exact ⟨U, _, opened, compact, member, subset_closure⟩
abbrev OpenNeighborhoodWithCompactClosureCriterion := @theorem_12_7_1_iii

theorem definition_12_7_2 (X : Type*) [MetricSpace X] :
    LocallyCompactSpace X ↔ ∀ x : X, CompactNeighborhood x := by
  constructor
  · intro locallyCompact x
    obtain ⟨K, compact, neighborhood⟩ := exists_compact_mem_nhds x
    exact ⟨interior K, K, isOpen_interior, compact, mem_interior_iff_mem_nhds.mpr neighborhood,
      interior_subset⟩
  intro criterion
  letI : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨U, K, opened, compact, member, sub⟩ := criterion x
    exact ⟨K, compact, mem_of_superset (opened.mem_nhds member) sub⟩⟩
  exact inferInstance
abbrev LocalCompactnessByOpenSetsInsideCompactSets := definition_12_7_2

theorem p230_l19 : LocallyCompactSpace X ↔ ∀ x : X, ∃ r > 0, IsCompact (closedBall x r) :=
  (definition_12_7_2 X).trans (forall_congr' theorem_12_7_1_ii)
abbrev LocalCompactnessByPointwiseClosedBallRadii := @p230_l19

theorem example_12_7_3 [DiscreteTopology X] : LocallyCompactSpace X :=
  (definition_12_7_2 X).mpr fun x => ⟨{x}, {x}, isOpen_discrete _,
    isCompact_singleton, rfl, Subset.rfl⟩
abbrev IsolatedPointsSupplyCompactNeighborhoods := @example_12_7_3

theorem example_12_7_3_balls (T : Type*) [Infinite T] (x : T) (r : ℝ) (positive : 0 < r) :
    letI := (example_1_1_7 T).toSpace
    (r < 1 → closedBall x r = {x}) ∧ (1 ≤ r → closedBall x r = univ) ∧
      (IsCompact (closedBall x r) ↔ r < 1) := by
  classical
  letI := (example_1_1_7 T).toSpace
  have small (less : r < 1) : closedBall x r = {x} := by
    ext y
    change discrete y x ≤ r ↔ y = x
    by_cases same : y = x <;> simp [discrete, same, positive.le, less.not_ge]
  have large (greater : 1 ≤ r) : closedBall x r = univ := by
    apply eq_univ_of_forall
    intro y
    change discrete y x ≤ r
    unfold discrete; split <;> linarith
  refine ⟨small, large, ?_, fun less => by rw [small less]; exact isCompact_singleton⟩
  intro compact
  by_contra! greater
  rw [large greater, isCompact_univ_iff] at compact
  exact (example_7_11_4_discrete T).2.2 (p228_l33.1 compact)
abbrev UnitDiscreteClosedBallsChangeCompactnessExactlyAtOne := example_12_7_3_balls

theorem example_12_7_4_compact [CompactSpace X] : LocallyCompactSpace X := inferInstance
abbrev CompactMetricSpacesAreLocallyCompact := @example_12_7_4_compact

theorem example_12_7_4_proper (nearest : definition_7_11_2 X) : LocallyCompactSpace X :=
  p230_l19.mpr fun x => ⟨1, zero_lt_one, theorem_12_6_1_iii.mp nearest x 1 zero_lt_one⟩
abbrev UniversalNearestPointsImplyLocalCompactness := @example_12_7_4_proper

theorem example_12_7_4_discrete (T : Type*) [Infinite T] :
    letI := (example_1_1_7 T).toSpace
    CompleteSpace T ∧ LocallyCompactSpace T ∧ ¬ definition_7_11_2 T := by
  letI := (example_1_1_7 T).toSpace
  letI : DiscreteTopology T := discreteTopology_iff_forall_isOpen.mpr
    fun S => ((example_4_3_6 T).2.2 S).2
  exact ⟨(example_7_11_4_discrete T).1, example_12_7_3, (example_7_11_4_discrete T).2.2⟩
abbrev CompleteLocallyCompactDiscreteSpacesCanFailNearestPoints := example_12_7_4_discrete

theorem p231_l04 {U : Set ℚ} (opened : IsOpen U) (inhabited : U.Nonempty) :
    ¬ IsCompact (closure U) := by
  intro compact
  have inside := interior_maximal (subset_closure (s := U)) opened
  rw [Rat.interior_compact_eq_empty compact] at inside
  exact inhabited.ne_empty (subset_empty_iff.mp inside)
abbrev NonemptyRationalOpenSetsNeverHaveCompactClosure := @p231_l04

theorem question_12_7_5 : ¬ LocallyCompactSpace ℚ := by
  intro locallyCompact
  obtain ⟨U, opened, contains, compact⟩ :=
    (theorem_12_7_1_iii 0).mp ((definition_12_7_2 ℚ).mp locallyCompact 0)
  exact p231_l04 opened ⟨_, contains⟩ compact
abbrev RationalSubspaceFailsLocalCompactness := question_12_7_5

theorem p231_l17 {f : X → Y} (copy : Isometry f) (dense : DenseRange f)
    {x : X} {r : ℝ} (compact : IsCompact (closedBall x r)) :
    ball (f x) r ⊆ range f := by
  have inside : ball (f x) r ∩ range f ⊆ f '' closedBall x r := by
    rintro _ ⟨near, y, rfl⟩
    rw [mem_ball, copy.dist_eq] at near
    exact ⟨y, near.le, rfl⟩
  have denseImage : Dense (range f) := dense
  exact ((denseImage.open_subset_closure_inter isOpen_ball).trans
    (closure_minimal inside (compact.image copy.continuous).isClosed)).trans (image_subset_range _ _)
abbrev ACompactClosedBallPreventsNewCompletionPointsInside := @p231_l17

theorem p231_l20 (u : Chapter10.Profile X) (z : X) {r : ℝ}
    (inside : dist u (Chapter10.represent z) < r) :
    0 < r - u.value z ∧ ∀ x ∉ closedBall z r, r - u.value z < u.value x := by
  rw [Chapter10.p203_l27] at inside
  refine ⟨sub_pos.mpr inside, fun x outside => ?_⟩
  rw [mem_closedBall, not_le] at outside
  exact sub_lt_iff_lt_add.mpr (outside.trans_le ((Chapter10.profileProperties u).1.2 x z).2)
abbrev ProfileValuesAwayFromTheCompactBallHaveAPositiveLowerBound := @p231_l20

theorem p231_l22 (u : Chapter10.Profile X) (z : X) {r : ℝ}
    (inside : dist u (Chapter10.represent z) < r) (compact : IsCompact (closedBall z r)) :
    ∃ x ∈ closedBall z r, u.value x = 0 ∧ u = Chapter10.represent x := by
  obtain ⟨x, equal⟩ := p231_l17 (Chapter10.p203_l25 X).1 (Chapter10.p203_l25 X).2 compact inside
  refine ⟨x, ?_, ?_, equal.symm⟩
  · rw [← equal, (Chapter10.p203_l25 X).1.dist_eq] at inside
    exact inside.le
  rw [← Chapter10.p203_l27, equal, dist_self]
abbrev AProfileNearTheCenterAttainsZeroInsideTheCompactBall := @p231_l22

theorem theorem_12_7_6 [LocallyCompactSpace X] [CompleteSpace Y]
    {f : X → Y} (copy : Isometry f) (dense : DenseRange f) : IsOpen (range f) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, positive, compact⟩ := p230_l19.mp inferInstance x
  exact ⟨r, positive, p231_l17 copy dense compact⟩
abbrev LocallyCompactCopyIsOpenInEveryCompletion := @theorem_12_7_6

theorem example_12_7_7 [LocallyCompactSpace X] : BaireSpace X := inferInstance
abbrev LocallyCompactMetricSpacesAreBaire := @example_12_7_7

theorem p231_l31 [CompleteSpace X] {U : Set X} (opened : IsOpen U) : BaireSpace U :=
  opened.baireSpace
abbrev OpenSubspacesOfCompleteMetricSpacesAreBaire := @p231_l31

theorem exercise_12_5 :
    letI discreteSpace := (example_1_1_7 ℕ).toSpace
    letI := discreteSpace.toPseudoMetricSpace
    letI := discreteSpace.toUniformSpace
    letI := discreteSpace.toUniformSpace.toTopologicalSpace
    CompleteSpace ℕ ∧ ∀ x : ℕ, ∀ r > 0, IsCompact (closedBall x r) ↔ r < 1 :=
  ⟨(example_7_11_4_discrete ℕ).1, fun x r positive => (example_12_7_3_balls ℕ x r positive).2.2⟩
abbrev ACompleteSpaceWithOnlySmallCompactClosedBalls := exercise_12_5

variable [LocallyCompactSpace X] {S : Set X}

theorem p306_l16 (opened : IsOpen S) (x : S) :
    ∃ s > 0, IsCompact (closedBall x.val s) ∧
      Subtype.val '' closedBall x s = closedBall x.val s := by
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened x x.property
  obtain ⟨t, size, compact⟩ := p230_l19.mp inferInstance x.val
  let s := min (r / 2) t
  have sub := (closedBall_subset_ball ((min_le_left (r/2) t).trans_lt
    (half_lt_self positive)) (x := x.val)).trans inside
  refine ⟨s, lt_min (half_pos positive) size, compact.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall (min_le_right _ _)), ?_⟩
  ext y
  exact ⟨by rintro ⟨z, near, rfl⟩; exact near, fun near => ⟨⟨y, sub near⟩, near, rfl⟩⟩
abbrev SmallCompactAmbientBallsCoincideWithOpenSubspaceBalls := @p306_l16

theorem p306_l19 (closed : IsClosed S) (x : S) {r : ℝ}
    (compact : IsCompact (closedBall x.val r)) : IsCompact (S ∩ closedBall x.val r) :=
  compact.of_isClosed_subset (closed.inter isClosed_closedBall) inter_subset_right
abbrev ClosedSubspaceTracesOfCompactBallsAreCompact := @p306_l19

theorem exercise_12_11_open (opened : IsOpen S) : LocallyCompactSpace S :=
  opened.locallyCompactSpace
abbrev OpenSubspacesInheritLocalCompactness := @exercise_12_11_open

theorem exercise_12_11_closed (closed : IsClosed S) : LocallyCompactSpace S :=
  closed.locallyCompactSpace
abbrev ClosedSubspacesInheritLocalCompactness := @exercise_12_11_closed

theorem p230_l34 : LocallyCompactSpace (Ioo (0 : ℝ) 1) ∧ ¬ CompleteSpace (Ioo (0 : ℝ) 1) := by
  refine ⟨exercise_12_11_open isOpen_Ioo, fun complete => ?_⟩
  have closed := (completeSpace_coe_iff_isComplete.mp complete).isClosed
  have endpoint : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one
  rw [closed.closure_eq] at endpoint
  exact lt_irrefl _ endpoint.1
abbrev OpenUnitIntervalIsLocallyCompactButIncomplete := p230_l34

omit [LocallyCompactSpace X] in
theorem p306_l23 {family : Set (Set X)} (finite : family.Finite)
    (opened : ∀ U ∈ family, IsOpen U) (dense : ∀ U ∈ family, Dense U) :
    Dense (⋂₀ family) := (Chapter10.theorem_10_11_1 finite opened dense).2
abbrev TheFiniteDenseOpenCaseNeedsNoCompactness := @p306_l23

theorem p306_l25 {U V : Set X} (opened : IsOpen U) (inhabited : U.Nonempty)
    (dense : Dense V) (openV : IsOpen V) {limit : ℝ} (positive : 0 < limit) :
    ∃ x : X, ∃ r ∈ Ioo (0 : ℝ) limit,
      IsCompact (closure (ball x r)) ∧ closure (ball x r) ⊆ V ∩ U := by
  obtain ⟨x, inU, inV⟩ := dense.inter_open_nonempty U opened inhabited
  obtain ⟨s, size, inside⟩ := Metric.isOpen_iff.mp (openV.inter opened) x ⟨inV, inU⟩
  obtain ⟨t, radius, compact⟩ := p230_l19.mp inferInstance x
  let r := min (min limit s / 2) t
  have small : r < min limit s := (min_le_left _ _).trans_lt (half_lt_self (lt_min positive size))
  refine ⟨x, r, ⟨lt_min (half_pos (lt_min positive size)) radius, (lt_min_iff.mp small).1⟩,
    compact.of_isClosed_subset isClosed_closure (closure_ball_subset_closedBall.trans
      (closedBall_subset_closedBall (min_le_right _ _))), ?_⟩
  exact closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (lt_min_iff.mp small).2).trans inside)
abbrev DenseOpenRefinementWithSmallCompactBallClosure := @p306_l25

theorem p306_l26 {U : Set X} (opened : IsOpen U) (inhabited : U.Nonempty)
    (V : ℕ → Set X) (dense : ∀ n, Dense (V n)) (openV : ∀ n, IsOpen (V n)) :
    ∃ centers : ℕ → X, ∃ radii : ℕ → ℝ, ∀ n : ℕ,
      radii n ∈ Ioo 0 (1 / ((n : ℝ)+1)) ∧
      IsCompact (closure (ball (centers n) (radii n))) ∧
      closure (ball (centers n) (radii n)) ⊆
        V n ∩ (if n = 0 then U else ball (centers (n-1)) (radii (n-1))) := by
  let Region := {W : Set X // IsOpen W ∧ W.Nonempty}
  choose center radius size compact inside using fun (n : ℕ) (W : Region) =>
    p306_l25 W.property.1 W.property.2 (dense n) (openV n)
      (show 0 < 1 / ((n : ℝ)+1) by positivity)
  let regions : ℕ → Region := Nat.rec (motive := fun _ => Region) ⟨U, opened, inhabited⟩ fun n W =>
    ⟨ball (center n W) (radius n W), isOpen_ball, center n W, mem_ball_self (size n W).1⟩
  refine ⟨fun n => center n (regions n), fun n => radius n (regions n), fun n =>
    ⟨size n (regions n), compact n (regions n), ?_⟩⟩
  cases n with
  | zero => exact inside 0 (regions 0)
  | succ n =>
    simpa only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using inside (n+1) (regions (n+1))
abbrev CountableDenseOpensAdmitNestedCompactBallRefinements := @p306_l26

theorem p306_l32 (initial : Set X) (opens balls : ℕ → Set X)
    (first : balls 0 ⊆ initial) (nested : ∀ n, balls (n+1) ⊆ balls n)
    (contained : ∀ n, balls n ⊆ opens n) (inhabited : ∀ n, (balls n).Nonempty)
    (compact : ∀ n, IsCompact (balls n)) : (initial ∩ ⋂ n, opens n).Nonempty := by
  obtain ⟨x, member⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    balls nested inhabited (compact 0) (fun n => (compact n).isClosed)
  exact ⟨x, first (mem_iInter.mp member 0), mem_iInter.mpr fun n =>
    contained n (mem_iInter.mp member n)⟩
abbrev NestedCompactRefinementsMeetTheInitialOpenAndEveryDenseOpen := @p306_l32

theorem exercise_12_12 : BaireSpace X := example_12_7_7
abbrev BairePropertyFromLocalCompactness := @exercise_12_12

theorem exercise_12_14_general :
    letI discreteSpace := (example_1_1_7 ℕ).toSpace
    letI := discreteSpace.toPseudoMetricSpace
    letI := discreteSpace.toUniformSpace.toTopologicalSpace
    LocallyCompactSpace ℕ ∧ ¬ IsCompact (closedBall (0 : ℕ) 1) :=
  ⟨(example_12_7_4_discrete ℕ).2.1, fun compact =>
    lt_irrefl _ ((exercise_12_5.2 0 1 zero_lt_one).mp compact)⟩
abbrev LargeClosedBallsCanFailCompactnessInLocallyCompactSpaces := exercise_12_14_general

end OSearcoid.MetricSpaces.Chapter12
