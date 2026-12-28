import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Euclidean
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Data.Finset.Max

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.1. Lebl takes positive radii and writes the
center first in each distance. Metric symmetry converts Mathlib's
membership tests to that convention. -/
theorem definition_A_2_1 {radius : ℝ} (center : X) (_positive : 0 < radius) :
    Metric.ball center radius = {y | dist center y < radius} ∧
    Metric.closedBall center radius = {y | dist center y ≤ radius} := by
  constructor
  · ext y
    rw [Metric.mem_ball, Set.mem_setOf_eq, dist_comm y center]
  · ext y
    rw [Metric.mem_closedBall, Set.mem_setOf_eq, dist_comm y center]
abbrev TwoKindsOfBalls := @definition_A_2_1 -- 237:5-15

/-- Example A.2.2. Separate the two inequalities for the absolute
difference to obtain the interval endpoints. Lebl uses positive
radii. The same calculation works for all real radii. -/
theorem example_A_2_2 (center radius : ℝ) :
    Metric.ball center radius = Set.Ioo (center - radius) (center + radius) ∧
    Metric.closedBall center radius = Set.Icc (center - radius) (center + radius) := by
  constructor
  · ext y
    rw [Metric.mem_ball, dist_comm, Real.dist_eq, abs_lt, neg_lt_sub_iff_lt_add,
      sub_lt_comm, add_comm radius center, and_comm, Set.mem_Ioo]
  · ext y
    rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_le, neg_le_sub_iff_le_add,
      sub_le_comm, and_comm, Set.mem_Icc]
abbrev SymmetricIntervals := @example_A_2_2 -- 237:16-19

/-- Zero as a point of the closed unit interval. -/
def unitIntervalLeft : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

/-- Example A.2.3. Inside the unit interval the distance from zero
to a point is the point's nonnegative coordinate. The ambient ball
also contains negative points such as −1/4. -/
theorem example_A_2_3 :
    Subtype.val '' Metric.ball unitIntervalLeft (1 / 2) = Set.Ico 0 (1 / 2) ∧
    Metric.ball (0 : ℝ) (1 / 2) = Set.Ioo (-(1 / 2)) (1 / 2) := by
  have distance (y : Set.Icc (0 : ℝ) 1) : dist y unitIntervalLeft = y.val := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |y.val - 0| = y.val
    rw [sub_zero, abs_of_nonneg y.property.1]
  constructor
  · ext x
    constructor
    · rintro ⟨y, inside, rfl⟩
      rw [Metric.mem_ball, distance] at inside
      exact ⟨y.property.1, inside⟩
    · intro hx
      have belowOne : x ≤ 1 := (hx.2.trans (half_lt_self zero_lt_one)).le
      refine ⟨⟨x, hx.1, belowOne⟩, ?_, rfl⟩
      rw [Metric.mem_ball, distance]
      exact hx.2
  · simpa only [zero_sub, zero_add] using (SymmetricIntervals 0 (1 / 2)).1
abbrev HalfBallAtEndpoint := @example_A_2_3 -- 237:20-27

/-- Definition A.2.4. Each point of an open set has a ball
contained in that set. Its radius may depend on the point.
Closedness is openness of the complement in the same space. -/
theorem definition_A_2_4 (S : Set X) :
    (IsOpen S ↔ ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ S) ∧
    (IsClosed S ↔ IsOpen Sᶜ) := by
  constructor
  · constructor
    · intro openSet x member
      exact Metric.mem_nhds_iff.mp (openSet.mem_nhds member)
    · intro balls
      apply isOpen_iff_mem_nhds.mpr
      intro x member
      obtain ⟨radius, positive, inside⟩ := balls x member
      exact Filter.mem_of_superset (Metric.ball_mem_nhds x positive) inside
  · constructor
    · exact fun closedSet => closedSet.isOpen_compl
    · intro openComplement
      simpa only [compl_compl] using openComplement.isClosed_compl
abbrev OpenAndClosedCriteria := @definition_A_2_4 -- 237:28-33

/-- On p. 237, line 34, Lebl requires the neighborhood itself
to be open and to contain the given point. -/
def p237_l34 (x : X) (V : Set X) : Prop := IsOpen V ∧ x ∈ V
abbrev OpenAroundPoint := @p237_l34 -- 237:34-34

/-- Among open sets the neighborhood filter picks out exactly
Lebl's open neighborhoods. Use the ball about x provided by
Definition A.2.4 in the forward direction. -/
theorem openAroundPoint_iff (x : X) (V : Set X) :
    OpenAroundPoint x V ↔ IsOpen V ∧ V ∈ nhds x := by
  constructor
  · rintro ⟨openSet, member⟩
    have ball := (OpenAndClosedCriteria V).1.mp openSet x member
    exact ⟨openSet, Metric.mem_nhds_iff.mpr ball⟩
  · rintro ⟨openSet, neighborhood⟩
    exact ⟨openSet, mem_of_mem_nhds neighborhood⟩

open scoped Topology in
/-- General neighborhoods on p. 237, lines 35–36. The interior of
a neighborhood supplies a contained open neighborhood. Conversely,
membership in the neighborhood filter passes to supersets. -/
theorem p237_l35 (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ V ⊆ U, OpenAroundPoint x V := by
  constructor
  · intro neighborhood
    exact ⟨interior U, interior_subset, isOpen_interior,
      mem_interior_iff_mem_nhds.mpr neighborhood⟩
  · rintro ⟨V, inside, openNeighborhood⟩
    have neighborhood := ((openAroundPoint_iff x V).mp openNeighborhood).2
    exact Filter.mem_of_superset neighborhood inside
abbrev NeighborhoodContainsOpen := @p237_l35 -- 237:35-36

/-- Supplied illustration of Figure A.3. On the positive ray,
radius x works at x. For any proposed uniform positive radius r,
the ball around r / 2 contains zero. -/
theorem p237_l41 :
    IsOpen (Set.Ioi (0 : ℝ)) ∧
    ¬∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Ioi (0 : ℝ), Metric.ball x r ⊆ Set.Ioi 0 := by
  constructor
  · apply (OpenAndClosedCriteria _).1.mpr
    intro x positive
    refine ⟨x, positive, ?_⟩
    rw [(SymmetricIntervals x x).1, sub_self]
    exact fun _ member => member.1
  · rintro ⟨radius, positive, uniform⟩
    have inside : (0 : ℝ) ∈ Metric.ball (radius / 2) radius := by
      rw [(SymmetricIntervals (radius / 2) radius).1]
      exact ⟨sub_neg.mpr (half_lt_self positive), add_pos (half_pos positive) positive⟩
    exact (lt_irrefl (0 : ℝ)) (uniform (radius / 2) (half_pos positive) inside)
abbrev RadiiMayDependOnCenter := @p237_l41 -- 237:37-41

/-- The intuition on p. 238, lines 3–7. A point of the set that
is not interior would belong to its boundary. For the closed-set
criterion use a ball in the complement about each outside point. -/
theorem p238_l03 {S : Set X} :
    (IsOpen S ↔ frontier S ∩ S = ∅) ∧
    (IsClosed S ↔ ∀ x ∉ S, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, r ≤ dist y x) := by
  constructor
  · constructor
    · intro openSet
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨boundary, member⟩
      exact boundary.2 (mem_interior_iff_mem_nhds.mpr (openSet.mem_nhds member))
    · intro omitted
      apply isOpen_iff_mem_nhds.mpr
      intro x member
      apply mem_interior_iff_mem_nhds.mp
      by_contra outside
      have both : x ∈ frontier S ∩ S := ⟨⟨subset_closure member, outside⟩, member⟩
      rw [omitted] at both
      exact Set.notMem_empty x both
  · rw [(OpenAndClosedCriteria S).2, (OpenAndClosedCriteria Sᶜ).1]
    constructor
    · intro balls x outside
      obtain ⟨radius, positive, inside⟩ := balls x outside
      refine ⟨radius, positive, ?_⟩
      intro y member
      exact le_of_not_gt fun near => inside (Metric.mem_ball.mpr near) member
    · intro bounds x outside
      obtain ⟨radius, positive, bound⟩ := bounds x outside
      refine ⟨radius, positive, ?_⟩
      intro y near member
      exact (bound y member).not_gt (Metric.mem_ball.mp near)
abbrev BoundaryAndDistanceCriteria := @p238_l03 -- 238:3-7

/-- Example A.2.5. Use radius x on the positive ray and radius
−x on the negative ray. At the two endpoints of [0,1), choose
points on the opposite side of the membership condition. -/
theorem example_A_2_5 :
    IsOpen (Set.Ioi (0 : ℝ)) ∧ IsClosed (Set.Ici (0 : ℝ)) ∧
    (∀ x : ℝ, 0 < x → Metric.ball x x = Set.Ioo 0 (2 * x)) ∧
    ¬IsOpen (Set.Ico (0 : ℝ) 1) ∧ ¬IsClosed (Set.Ico (0 : ℝ) 1) := by
  have radiusAtPoint (x : ℝ) (_positive : 0 < x) :
      Metric.ball x x = Set.Ioo 0 (2 * x) := by
    rw [(SymmetricIntervals x x).1, sub_self, two_mul]
  have positiveRay : IsOpen (Set.Ioi (0 : ℝ)) := by
    apply (OpenAndClosedCriteria _).1.mpr
    intro x positive
    refine ⟨x, positive, ?_⟩
    rw [radiusAtPoint x positive]
    exact fun _ member => member.1
  have nonnegativeRay : IsClosed (Set.Ici (0 : ℝ)) := by
    apply (OpenAndClosedCriteria _).2.mpr
    apply (OpenAndClosedCriteria _).1.mpr
    intro x outside
    have negative : x < 0 := lt_of_not_ge outside
    refine ⟨-x, neg_pos.mpr negative, ?_⟩
    rw [(SymmetricIntervals x (-x)).1, add_neg_cancel]
    exact fun _ member => member.2.not_ge
  have notOpen : ¬IsOpen (Set.Ico (0 : ℝ) 1) := by
    intro openSet
    obtain ⟨r, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openSet 0 ⟨le_rfl, zero_lt_one⟩
    rw [(SymmetricIntervals 0 r).1, zero_sub, zero_add] at inside
    obtain ⟨y, left, negative⟩ := exists_between (neg_lt_zero.mpr positive)
    exact negative.not_ge (inside ⟨left, negative.trans positive⟩).1
  have notClosed : ¬IsClosed (Set.Ico (0 : ℝ) 1) := by
    intro closedSet
    have outside : (1 : ℝ) ∈ (Set.Ico (0 : ℝ) 1)ᶜ := fun h => (lt_irrefl _) h.2
    obtain ⟨r, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp closedSet.isOpen_compl 1 outside
    rw [(SymmetricIntervals 1 r).1] at inside
    have lower : max 0 (1 - r) < 1 := max_lt_iff.mpr ⟨zero_lt_one, sub_lt_self 1 positive⟩
    obtain ⟨y, left, right⟩ := exists_between lower
    have within : y ∈ Set.Ioo (1 - r) (1 + r) :=
      ⟨(max_lt_iff.mp left).2, right.trans (lt_add_of_pos_right _ positive)⟩
    exact inside within ⟨(max_lt_iff.mp left).1.le, right⟩
  exact ⟨positiveRay, nonnegativeRay, radiusAtPoint, notOpen, notClosed⟩
abbrev PositiveRaysAndHalfSegment := @example_A_2_5 -- 238:8-13

/-- The ball for the radius chosen in Example A.2.5, p. 238,
line 9. For a negative center x the positive radius −x gives
lower endpoint x − (−x) = 2x and upper endpoint x + (−x) = 0. -/
theorem p238_l09 {x : ℝ} (_negative : x < 0) :
    Metric.ball x (-x) = Set.Ioo (2 * x) 0 ∧ Metric.ball x (-x) ⊆ Set.Iio 0 := by
  rw [(SymmetricIntervals x (-x)).1, sub_neg_eq_add, add_neg_cancel, two_mul]
  exact ⟨rfl, fun _ member => member.2⟩
abbrev NegativeCenterRadius := @p238_l09 -- 238:9-9

/-- Endpoint witnesses from Example A.2.5. Move left by half the
radius at zero. At one, cap the radius by one before halving it,
so the point reached still belongs to the half-open interval. -/
theorem p238_l10 {r : ℝ} (positive : 0 < r) :
    (Metric.ball (0 : ℝ) r ∩ Set.Iio 0).Nonempty ∧
    (Metric.ball (1 : ℝ) r ∩ Set.Ico 0 1).Nonempty := by
  rw [(SymmetricIntervals 0 r).1, (SymmetricIntervals 1 r).1, zero_sub, zero_add]
  constructor
  · have negative : -(r / 2) < 0 := neg_lt_zero.mpr (half_pos positive)
    exact ⟨-(r / 2), ⟨neg_lt_neg (half_lt_self positive), negative.trans positive⟩, negative⟩
  · let step := min r 1 / 2
    have capped : 0 < min r 1 := lt_min positive zero_lt_one
    have short : step < min r 1 := half_lt_self capped
    have within : step < r := short.trans_le (min_le_left _ _)
    have belowOne : 1 - step < 1 := sub_lt_self _ (half_pos capped)
    have aboveZero : 0 < 1 - step := sub_pos.mpr (short.trans_le (min_le_right _ _))
    exact ⟨1 - step, ⟨sub_lt_sub_left within _, belowOne.trans (lt_add_of_pos_right _ positive)⟩,
      aboveZero.le, belowOne⟩
abbrev BothHalfSegmentEndpointsObstruct := @p238_l10 -- 238:10-13

/-- Proposition A.2.6. At a point in a finite intersection use
the least of the radii for the individual sets. The empty family
has the whole space as its intersection. For a union, use the
radius supplied by any one set containing the point. -/
theorem proposition_A_2_6 {ι κ : Type*} [Finite ι] (U : ι → Set X) (V : κ → Set X)
    (openU : ∀ i, IsOpen (U i)) (openV : ∀ j, IsOpen (V j)) :
    IsOpen (∅ : Set X) ∧ IsOpen (Set.univ : Set X) ∧
      IsOpen (⋂ i, U i) ∧ IsOpen (⋃ j, V j) := by
  refine ⟨isOpen_empty, isOpen_univ, ?_, ?_⟩
  · apply (OpenAndClosedCriteria _).1.mpr
    intro x member
    by_cases nonempty : Nonempty ι
    · letI := Fintype.ofFinite ι
      have balls (i : ι) := (OpenAndClosedCriteria (U i)).1.mp (openU i) x
        (Set.mem_iInter.mp member i)
      let radius (i : ι) := Classical.choose (balls i)
      have fits (i : ι) : 0 < radius i ∧ Metric.ball x (radius i) ⊆ U i :=
        Classical.choose_spec (balls i)
      obtain ⟨first⟩ := nonempty
      obtain ⟨least, _, minimal⟩ := Finset.exists_min_image Finset.univ radius
        ⟨first, Finset.mem_univ _⟩
      refine ⟨radius least, (fits least).1, ?_⟩
      intro y near
      apply Set.mem_iInter.mpr
      intro i
      exact (fits i).2 (Metric.ball_subset_ball (minimal i (Finset.mem_univ _)) near)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro y _
      exact Set.mem_iInter.mpr fun i => (nonempty ⟨i⟩).elim
  · apply (OpenAndClosedCriteria _).1.mpr
    intro x member
    obtain ⟨j, belongs⟩ := Set.mem_iUnion.mp member
    obtain ⟨radius, positive, inside⟩ := (OpenAndClosedCriteria _).1.mp (openV j) x belongs
    exact ⟨radius, positive, inside.trans (Set.subset_iUnion V j)⟩
abbrev LawsOfOpenSets := @proposition_A_2_6 -- 238:14-36

/-- Each interval in the example on p. 238 is open. The shift by
one indexes Lebl's positive integers by Lean's natural numbers. -/
theorem shrinkingIntervalOpen (n : ℕ) :
    IsOpen (Set.Ioo (-1 / (n + 1 : ℝ)) (1 / (n + 1 : ℝ))) := isOpen_Ioo

/-- Supplied proof of the example after Proposition A.2.6.
Every nonzero point is excluded by some interval of radius
less than its absolute value. No ball about zero fits inside
the remaining singleton. -/
theorem p238_l37 :
    (⋂ n : ℕ, Set.Ioo (-1 / (n + 1 : ℝ)) (1 / (n + 1 : ℝ))) = {0} ∧
      ¬IsOpen ({0} : Set ℝ) := by
  constructor
  · ext x
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro member
      by_contra nonzero
      obtain ⟨n, small⟩ := exists_nat_one_div_lt (abs_pos.mpr nonzero)
      have bounds := member n
      rw [neg_div, Set.mem_Ioo] at bounds
      exact (lt_asymm small) (abs_lt.mpr bounds)
    · rintro rfl n
      have positive : 0 < 1 / (n + 1 : ℝ) :=
        one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      rw [neg_div, Set.mem_Ioo]
      exact ⟨neg_lt_zero.mpr positive, positive⟩
  · intro openZero
    obtain ⟨radius, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openZero 0 (Set.mem_singleton 0)
    have member : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
      rw [(SymmetricIntervals 0 radius).1, zero_sub, zero_add]
      exact ⟨(neg_lt_zero.mpr positive).trans (half_pos positive), half_lt_self positive⟩
    exact (half_pos positive).ne' (Set.mem_singleton_iff.mp (inside member))
abbrev IntersectionLosesOpenness := @p238_l37 -- 238:37-39

/-- Proposition A.2.7. Lebl leaves the proof as Exercise A.2.1.
Apply Proposition A.2.6 to the complements and use De Morgan's
identities to pass back to the original families. -/
theorem proposition_A_2_7 {ι κ : Type*} [Finite ι] (U : ι → Set X) (V : κ → Set X)
    (closedU : ∀ i, IsClosed (U i)) (closedV : ∀ j, IsClosed (V j)) :
    IsClosed (∅ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
      IsClosed (⋂ j, V j) ∧ IsClosed (⋃ i, U i) := by
  obtain ⟨emptyOpen, wholeOpen, intersectionOpen, unionOpen⟩ :=
    proposition_A_2_6 (fun i => (U i)ᶜ) (fun j => (V j)ᶜ)
      (fun i => (OpenAndClosedCriteria _).2.mp (closedU i))
      (fun j => (OpenAndClosedCriteria _).2.mp (closedV j))
  refine ⟨(OpenAndClosedCriteria _).2.mpr ?_, (OpenAndClosedCriteria _).2.mpr ?_,
    (OpenAndClosedCriteria _).2.mpr ?_, (OpenAndClosedCriteria _).2.mpr ?_⟩
  · rw [Set.compl_empty]
    exact wholeOpen
  · rw [Set.compl_univ]
    exact emptyOpen
  · rw [Set.compl_iInter]
    exact unionOpen
  · rw [Set.compl_iUnion]
    exact intersectionOpen
abbrev LawsOfClosedSets := @proposition_A_2_7 -- 238:40-49

/-- Exercise A.2.1 asks for the proof of Proposition A.2.7 above. -/
abbrev exercise_A_2_1 := @proposition_A_2_7
abbrev ComplementaryOperations := @exercise_A_2_1 -- 239:3-4

/-- Proposition A.2.8. Lebl takes the radius r − d(x,y) at
a point y of the open ball. For the closed-ball part left as
Exercise A.2.2, take d(x,y) − r at a point of the complement. -/
theorem proposition_A_2_8 {r : ℝ} (x : X) (positive : 0 < r) :
    IsOpen (Metric.ball x r) ∧ IsClosed (Metric.closedBall x r) ∧
      ∀ y ∈ Metric.ball x r, 0 < r - dist x y ∧
        Metric.ball y (r - dist x y) ⊆ Metric.ball x r := by
  have margin (y : X) (inside : y ∈ Metric.ball x r) :
      0 < r - dist x y ∧ Metric.ball y (r - dist x y) ⊆ Metric.ball x r := by
    rw [(TwoKindsOfBalls x positive).1, Set.mem_setOf_eq] at inside
    have gap := sub_pos.mpr inside
    refine ⟨gap, ?_⟩
    intro z near
    rw [(TwoKindsOfBalls y gap).1, Set.mem_setOf_eq] at near
    rw [(TwoKindsOfBalls x positive).1, Set.mem_setOf_eq]
    exact (dist_triangle x y z).trans_lt (lt_sub_iff_add_lt'.mp near)
  refine ⟨?_, ?_, margin⟩
  · apply (OpenAndClosedCriteria _).1.mpr
    exact fun y inside => ⟨r - dist x y, margin y inside⟩
  · apply (OpenAndClosedCriteria _).2.mpr
    apply (OpenAndClosedCriteria _).1.mpr
    intro y outside
    rw [Set.mem_compl_iff, (TwoKindsOfBalls x positive).2, Set.mem_setOf_eq, not_le] at outside
    have gap := sub_pos.mpr outside
    refine ⟨dist x y - r, gap, ?_⟩
    intro z near
    rw [Metric.mem_ball] at near
    rw [Set.mem_compl_iff, (TwoKindsOfBalls x positive).2, Set.mem_setOf_eq]
    intro inside
    have bound := (dist_triangle x z y).trans (add_le_add_left inside (dist z y))
    exact (not_lt_of_ge bound) (lt_sub_iff_add_lt'.mp near)
abbrev BallMarginAndClosedBall := @proposition_A_2_8 -- 239:7-21

/-- Exercise A.2.2 asks for the closed-ball part of Proposition A.2.8. -/
abbrev exercise_A_2_2 {r : ℝ} (x : X) (positive : 0 < r) :
    IsClosed (Metric.closedBall x r) := (proposition_A_2_8 x positive).2.1
abbrev ClosedDistanceSublevel := @exercise_A_2_2 -- 239:22-23

/-- On p. 239 the half segment is a ball in the unit interval.
In the real line, test openness at zero and openness of the
complement at one half. -/
theorem p239_l24 :
    IsOpen ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ico 0 (1 / 2)) ∧
    ¬IsOpen (Set.Ico (0 : ℝ) (1 / 2)) ∧ ¬IsClosed (Set.Ico (0 : ℝ) (1 / 2)) := by
  have halfPositive : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · rw [← HalfBallAtEndpoint.1, Set.preimage_image_eq _ Subtype.val_injective]
    exact (BallMarginAndClosedBall unitIntervalLeft halfPositive).1
  · intro openSegment
    obtain ⟨radius, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openSegment 0 ⟨le_rfl, halfPositive⟩
    obtain ⟨point, near, negative⟩ := (BothHalfSegmentEndpointsObstruct positive).1
    exact (not_lt_of_ge (inside near).1) negative
  · intro closedSegment
    have outside : (1 / 2 : ℝ) ∈ (Set.Ico 0 (1 / 2))ᶜ :=
      fun member => lt_irrefl _ member.2
    have openComplement := (OpenAndClosedCriteria _).2.mp closedSegment
    obtain ⟨radius, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openComplement (1 / 2) outside
    let step := min radius (1 / 2) / 2
    have capped := lt_min positive halfPositive
    have short : step < min radius (1 / 2) := half_lt_self capped
    have within : step < radius := short.trans_le (min_le_left _ _)
    have aboveZero : 0 < 1 / 2 - step := sub_pos.mpr (short.trans_le (min_le_right _ _))
    have belowHalf : 1 / 2 - step < 1 / 2 := sub_lt_self _ (half_pos capped)
    have near : 1 / 2 - step ∈ Metric.ball (1 / 2 : ℝ) radius := by
      rw [(SymmetricIntervals _ _).1]
      exact ⟨sub_lt_sub_left within _, belowHalf.trans (lt_add_of_pos_right _ positive)⟩
    exact inside near ⟨aboveZero.le, belowHalf⟩
abbrev HalfSegmentChangesTopology := @p239_l24 -- 239:24-26

/-- Proposition A.2.9, left as Exercise A.2.3. The midpoint and
half the length give the two balls for the bounded intervals.
For an open ray take the distance to its endpoint as the radius. -/
theorem proposition_A_2_9 {a b : ℝ} (ordered : a < b) :
    IsOpen (Set.Ioo a b) ∧ IsOpen (Set.Ioi a) ∧ IsOpen (Set.Iio b) ∧
    IsClosed (Set.Icc a b) ∧ IsClosed (Set.Ici a) ∧ IsClosed (Set.Iic b) := by
  let radius := (b - a) / 2
  let midpoint := a + radius
  have positive : 0 < radius := half_pos (sub_pos.mpr ordered)
  have leftEnd : midpoint - radius = a := add_sub_cancel_right a radius
  have rightEnd : midpoint + radius = b := by
    dsimp [midpoint, radius]
    rw [add_assoc, add_halves, add_sub_cancel]
  obtain ⟨openBall, closedBall, _⟩ := BallMarginAndClosedBall midpoint positive
  rw [(SymmetricIntervals midpoint radius).1, leftEnd, rightEnd] at openBall
  rw [(SymmetricIntervals midpoint radius).2, leftEnd, rightEnd] at closedBall
  have above (endpoint : ℝ) : IsOpen (Set.Ioi endpoint) := by
    apply (OpenAndClosedCriteria _).1.mpr
    intro x member
    refine ⟨x - endpoint, sub_pos.mpr member, ?_⟩
    rw [(SymmetricIntervals x _).1, sub_sub_cancel]
    exact fun _ near => near.1
  have below (endpoint : ℝ) : IsOpen (Set.Iio endpoint) := by
    apply (OpenAndClosedCriteria _).1.mpr
    intro x member
    refine ⟨endpoint - x, sub_pos.mpr member, ?_⟩
    rw [(SymmetricIntervals x _).1, add_sub_cancel]
    exact fun _ near => near.2
  refine ⟨openBall, above a, below b, closedBall,
    (OpenAndClosedCriteria _).2.mpr ?_, (OpenAndClosedCriteria _).2.mpr ?_⟩
  · rw [Set.compl_Ici]
    exact below a
  · rw [Set.compl_Iic]
    exact above b
abbrev RealIntervalsAndRays := @proposition_A_2_9 -- 239:27-28

/-- Exercise A.2.3 asks for the proof of Proposition A.2.9 above. -/
abbrev exercise_A_2_3 := @proposition_A_2_9
abbrev OpenAndClosedIntervals := @exercise_A_2_3 -- 239:29-30

/-- Proposition A.2.10. A subset of Y is represented as a set
of points of the subtype, so its trace condition is a preimage
equality. Lebl restricts balls to Y. For the converse left as
an exercise, take the union of the corresponding ambient balls. -/
theorem proposition_A_2_10 (Y : Set X) (U : Set Y) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U := by
  constructor
  · intro relativeOpen
    have balls (x : U) := (OpenAndClosedCriteria U).1.mp relativeOpen x.val x.property
    let radius (x : U) := Classical.choose (balls x)
    have fits (x : U) : 0 < radius x ∧ Metric.ball x.val (radius x) ⊆ U :=
      Classical.choose_spec (balls x)
    let ambient (x : U) := Metric.ball x.val.val (radius x)
    have openBalls (x : U) : IsOpen (ambient x) :=
      (BallMarginAndClosedBall x.val.val (fits x).1).1
    refine ⟨⋃ x : U, ambient x, isOpen_iUnion openBalls, ?_⟩
    ext y
    rw [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨x, near⟩
      apply (fits x).2
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact Metric.mem_ball.mp near
    · intro member
      exact ⟨⟨y, member⟩, Metric.mem_ball_self (fits ⟨y, member⟩).1⟩
  · rintro ⟨V, ambientOpen, rfl⟩
    apply (OpenAndClosedCriteria _).1.mpr
    intro x inside
    obtain ⟨radius, positive, fits⟩ :=
      (OpenAndClosedCriteria V).1.mp ambientOpen x.val inside
    refine ⟨radius, positive, ?_⟩
    intro y near
    rw [Metric.mem_ball, Subtype.dist_eq] at near
    exact fits (Metric.mem_ball.mpr near)
abbrev RelativeOpenness := @proposition_A_2_10 -- 239:31-240:10

/-- The example on p. 240. The symmetric interval is open,
and intersecting it with the unit interval retains just the
nonnegative points below one half. -/
theorem p240_l03 :
    IsOpen (Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) ∧
    Set.Ioo (-(1 / 2) : ℝ) (1 / 2) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) := by
  have positive : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have negative := neg_lt_zero.mpr positive
  refine ⟨(RealIntervalsAndRays (negative.trans positive)).1, ?_⟩
  ext x
  constructor
  · rintro ⟨interval, segment⟩
    exact ⟨segment.1, interval.2⟩
  · rintro ⟨nonnegative, belowHalf⟩
    have belowOne := belowHalf.trans (half_lt_self zero_lt_one)
    exact ⟨⟨negative.trans_le nonnegative, belowHalf⟩, nonnegative, belowOne.le⟩
abbrev AmbientIntervalWitness := @p240_l03 -- 240:3-4

/-- Page 240, line 7. The inclusion preserves distances, so
a ball in the subspace is the trace of the ambient ball. Lebl
uses positive radii, but the equality holds for every radius. -/
theorem p240_l07 (Y : Set X) (x : Y) (r : ℝ) :
    Subtype.val '' Metric.ball x r = Metric.ball x.val r ∩ Y := by
  ext y
  constructor
  · rintro ⟨z, near, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at near
    exact ⟨Metric.mem_ball.mpr near, z.property⟩
  · rintro ⟨near, member⟩
    refine ⟨⟨y, member⟩, ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact Metric.mem_ball.mp near
abbrev RelativeBallTrace := @p240_l07 -- 240:5-7

/-- Exercise A.2.4. Choose a ball at each point of the relative
open set and take the union of the ambient balls of the same
radii. The ball equality on line 7 gives the reverse inclusion
in the image formula directly. -/
theorem exercise_A_2_4 (Y : Set X) {U : Set Y} (relativeOpen : IsOpen U) :
    ∃ V : Set X, IsOpen V ∧ Subtype.val '' U = V ∩ Y := by
  have balls (x : U) := (OpenAndClosedCriteria U).1.mp relativeOpen x.val x.property
  let radius (x : U) := Classical.choose (balls x)
  have fits (x : U) : 0 < radius x ∧ Metric.ball x.val (radius x) ⊆ U :=
    Classical.choose_spec (balls x)
  let ambient (x : U) := Metric.ball x.val.val (radius x)
  have openBalls (x : U) : IsOpen (ambient x) :=
    (BallMarginAndClosedBall x.val.val (fits x).1).1
  refine ⟨⋃ x : U, ambient x, isOpen_iUnion openBalls, ?_⟩
  ext y
  constructor
  · rintro ⟨z, member, rfl⟩
    exact ⟨Set.mem_iUnion.mpr ⟨⟨z, member⟩, Metric.mem_ball_self (fits ⟨z, member⟩).1⟩,
      z.property⟩
  · rintro ⟨covered, belongs⟩
    obtain ⟨x, near⟩ := Set.mem_iUnion.mp covered
    have trace : y ∈ Subtype.val '' Metric.ball x.val (radius x) := by
      rw [RelativeBallTrace]
      exact ⟨near, belongs⟩
    exact Set.image_mono (fits x).2 trace
abbrev FindAmbientOpenSet := @exercise_A_2_4 -- 240:11-14

/-- Proposition A.2.11. For the open case Lebl uses the ambient
open set from Proposition A.2.10. For the closed case left as
Exercise A.2.5, use that result on the relative complement. -/
theorem proposition_A_2_11 {S T : Set X} (openS : IsOpen S) (closedT : IsClosed T)
    (U : Set S) (F : Set T) :
    (IsOpen U ↔ IsOpen (Subtype.val '' U)) ∧
    (IsClosed F ↔ IsClosed (Subtype.val '' F)) := by
  constructor
  · constructor
    · intro relativeOpen
      obtain ⟨W, openW, trace⟩ := FindAmbientOpenSet S relativeOpen
      rw [trace]
      exact openW.inter openS
    · intro ambientOpen
      exact (RelativeOpenness S U).mpr
        ⟨Subtype.val '' U, ambientOpen, Set.preimage_image_eq U Subtype.val_injective⟩
  · constructor
    · intro relativeClosed
      have openComplement := (OpenAndClosedCriteria F).2.mp relativeClosed
      obtain ⟨W, openW, trace⟩ := (RelativeOpenness T Fᶜ).mp openComplement
      have closedTrace : Subtype.val '' F = Wᶜ ∩ T := by
        ext x
        constructor
        · rintro ⟨y, member, rfl⟩
          refine ⟨?_, y.property⟩
          intro inW
          have outside : y ∈ Fᶜ := trace ▸ (show y ∈ Subtype.val ⁻¹' W from inW)
          exact outside member
        · rintro ⟨outside, member⟩
          refine ⟨⟨x, member⟩, ?_, rfl⟩
          by_contra missing
          have inW : (⟨x, member⟩ : T) ∈ Subtype.val ⁻¹' W := by
            rw [trace]
            exact missing
          exact outside inW
      rw [closedTrace]
      exact openW.isClosed_compl.inter closedT
    · intro ambientClosed
      apply (OpenAndClosedCriteria F).2.mpr
      apply (RelativeOpenness T Fᶜ).mpr
      refine ⟨(Subtype.val '' F)ᶜ, ambientClosed.isOpen_compl, ?_⟩
      rw [Set.preimage_compl, Set.preimage_image_eq _ Subtype.val_injective]
abbrev TransferThroughSubspaces := @proposition_A_2_11 -- 240:17-29

/-- Exercise A.2.5 is the second conclusion of Proposition A.2.11.
The first conclusion plays no role, so take the whole space there. -/
abbrev exercise_A_2_5 {T : Set X} (closedT : IsClosed T) (F : Set T) :
    IsClosed F ↔ IsClosed (Subtype.val '' F) :=
  (proposition_A_2_11 isOpen_univ closedT Set.univ F).2
abbrev TransferThroughClosedSets := @exercise_A_2_5 -- 240:30-31

/-- Exercise A.2.6. Write the set as a union of singletons.
At any other point, the distance to the singleton is a positive
radius whose open ball avoids it. This works for every subset,
including the open sets in the exercise. -/
theorem exercise_A_2_6 (S : Set X) :
    ∃ C : S → Set X, (∀ x, IsClosed (C x)) ∧ S = ⋃ x, C x := by
  refine ⟨fun x => {x.val}, ?_, ?_⟩
  · intro x
    apply (OpenAndClosedCriteria _).2.mpr
    apply (OpenAndClosedCriteria _).1.mpr
    intro y outside
    have different : x.val ≠ y := fun equal => outside (Set.mem_singleton_iff.mpr equal.symm)
    refine ⟨dist x.val y, dist_pos.mpr different, ?_⟩
    intro z near member
    rw [Metric.mem_ball, Set.mem_singleton_iff.mp member] at near
    exact lt_irrefl _ near
  · ext y
    rw [Set.mem_iUnion]
    constructor
    · intro member
      exact ⟨⟨y, member⟩, Set.mem_singleton y⟩
    · rintro ⟨x, singleton⟩
      rw [Set.mem_singleton_iff.mp singleton]
      exact x.property
abbrev ClosedUnionPresentation := @exercise_A_2_6 -- 240:32-33

/-- Definition A.2.4 with an explicit distance, for comparing
two metrics on the same set. As in Metric.mem_ball, the center
is the second argument. -/
def OpenForDistance {X : Type*} (d : X → X → ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ y : X, d y x < r → y ∈ S

/-- Exercise A.2.7. From a ball for d take a ball for e of radius
a times as large. In the opposite direction divide the radius by b.
Only the two bounds are needed once openness is written in terms
of the distances. -/
theorem exercise_A_2_7 {X : Type*} {d e : X → X → ℝ}
    (_metricD : MetricConditions d) (_metricE : MetricConditions e)
    {a b : ℝ} (positiveA : 0 < a) (positiveB : 0 < b)
    (comparison : ∀ x y, a * d x y ≤ e x y ∧ e x y ≤ b * d x y) (S : Set X) :
    OpenForDistance d S ↔ OpenForDistance e S := by
  constructor
  · intro openD x member
    obtain ⟨radius, positive, fits⟩ := openD x member
    refine ⟨a * radius, mul_pos positiveA positive, ?_⟩
    intro y near
    exact fits y (lt_of_mul_lt_mul_left ((comparison y x).1.trans_lt near) positiveA.le)
  · intro openE x member
    obtain ⟨radius, positive, fits⟩ := openE x member
    refine ⟨radius / b, div_pos positive positiveB, ?_⟩
    intro y near
    exact fits y ((comparison y x).2.trans_lt ((lt_div_iff₀' positiveB).mp near))
abbrev ComparableDistancesSameOpens := @exercise_A_2_7 -- 240:34-37

/-- Exercise A.2.8(a). The bar in the question denotes closure
as in Definition A.2.17 below. The closed ball is a closed
superset, so it contains the smallest such set. -/
theorem exercise_A_2_8_a (x : X) {r : ℝ} (positive : 0 < r) :
    closure (Metric.ball x r) ⊆ Metric.closedBall x r := by
  have closed := (BallMarginAndClosedBall x positive).2.1
  apply closure_minimal _ closed
  intro y inside
  rw [(TwoKindsOfBalls x positive).1, Set.mem_setOf_eq] at inside
  rw [(TwoKindsOfBalls x positive).2, Set.mem_setOf_eq]
  exact inside.le
abbrev BallClosureInClosedBall := @exercise_A_2_8_a -- 240:38-39

/-- Exercise A.2.8(b). On the natural numbers the open unit
ball at zero is the closed singleton {0}. Its closure misses
one, which lies in the closed unit ball. -/
theorem exercise_A_2_8_b :
    closure (Metric.ball (0 : ℕ) 1) ≠ Metric.closedBall 0 1 := by
  have distance (n : ℕ) : dist n (0 : ℕ) = (n : ℝ) := by
    rw [← Nat.dist_cast_real, Real.dist_eq, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg n)]
  have singleton : Metric.ball (0 : ℕ) 1 = {0} := by
    ext n
    rw [Metric.mem_ball, distance, Set.mem_singleton_iff, Nat.cast_lt_one]
  have closed : IsClosed ({0} : Set ℕ) := isClosed_singleton
  have extra : (1 : ℕ) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, distance, Nat.cast_one]
  intro equal
  rw [← equal, singleton, closed.closure_eq] at extra
  exact one_ne_zero (Set.mem_singleton_iff.mp extra)
abbrev StrictBallClosureInclusion := @exercise_A_2_8_b -- 240:40-40

open scoped NNReal in
/-- Exercise A.2.9 with a nonempty carrier, as required for a
center in Definition A.1.10. Cap the distance at one. Exercise
A.1.2 gives the metric laws, and balls of radius at most one
are unchanged. -/
theorem exercise_A_2_9_corrected [Nonempty X] :
    ∃ d : X → X → ℝ, MetricConditions d ∧
      (∃ x : X, ∃ r : ℝ, ∀ y : X, d x y ≤ r) ∧
      ∀ S : Set X, IsOpen S ↔ OpenForDistance d S := by
  let cap (t : ℝ≥0) := min (t : ℝ) 1
  have nonnegative (t : ℝ≥0) : 0 ≤ cap t := le_min t.property zero_le_one
  have separates (t : ℝ≥0) : cap t = 0 ↔ t = 0 := by
    constructor
    · intro zero
      by_contra different
      have positive : 0 < cap t := lt_min (show (0 : ℝ) < t from
        NNReal.coe_pos.mpr (pos_of_ne_zero different)) zero_lt_one
      exact positive.ne' zero
    · rintro rfl
      exact min_eq_left zero_le_one
  have subadditive (s t : ℝ≥0) : cap (s + t) ≤ cap s + cap t := by
    have bound : cap (s + t) ≤ 1 := min_le_right _ _
    by_cases smallS : (s : ℝ) ≤ 1
    · by_cases smallT : (t : ℝ) ≤ 1
      · simp only [cap, NNReal.coe_add, min_eq_left smallS, min_eq_left smallT]
        exact min_le_left _ _
      · have full : cap t = 1 := min_eq_right (le_of_not_ge smallT)
        rw [full]
        exact bound.trans (le_add_of_nonneg_left (nonnegative s))
    · have full : cap s = 1 := min_eq_right (le_of_not_ge smallS)
      rw [full]
      exact bound.trans (le_add_of_nonneg_right (nonnegative t))
  refine ⟨fun x y => cap (nndist x y), TransformDistance
    (fun _ _ h => min_le_min_right _ (NNReal.coe_le_coe.mpr h))
    nonnegative separates subadditive, ?_, ?_⟩
  · obtain ⟨center⟩ := ‹Nonempty X›
    exact ⟨center, 1, fun _ => min_le_right _ _⟩
  · intro S
    rw [(OpenAndClosedCriteria S).1]
    constructor
    · intro openSet x member
      obtain ⟨r, positive, inside⟩ := openSet x member
      refine ⟨min r 1, lt_min positive zero_lt_one, ?_⟩
      intro y near
      change min (dist y x) 1 < min r 1 at near
      have small : dist y x < r := by
        by_contra fails
        have large := le_of_not_gt fails
        exact (not_le_of_gt near) (min_le_min_right _ large)
      exact inside (Metric.mem_ball.mpr small)
    · intro openSet x member
      obtain ⟨r, positive, inside⟩ := openSet x member
      refine ⟨r, positive, ?_⟩
      intro y near
      exact inside y ((min_le_left (dist y x) 1).trans_lt (Metric.mem_ball.mp near))
abbrev BoundedEquivalentForInhabitedSpace := @exercise_A_2_9_corrected -- 240:41-42

/-- Counterexample to Exercise A.2.9 as printed. Exercise A.1.1
allows the discrete metric on the empty set. Even without asking
for the same open sets, a replacement metric bounded in the sense
of Definition A.1.10 would supply a point of the empty set. -/
theorem exercise_A_2_9_counterexample :
    ¬∃ d : Empty → Empty → ℝ, MetricConditions d ∧
      ∃ center : Empty, ∃ bound : ℝ, ∀ y : Empty, d center y ≤ bound := by
  rintro ⟨_, _, center, _⟩
  exact Empty.elim center
abbrev EmptyObstructionToBound := @exercise_A_2_9_counterexample -- 240:41-42

/-- Exercise A.2.10. A box of radius δ lies in the region
of Euclidean distance at most √n δ, and each coordinate distance
is at most the Euclidean distance. Choosing δ = r / (√n + 1)
gives a strict bound by r even in dimension zero. -/
theorem exercise_A_2_10 {n : ℕ} (S : Set (RealCoordinates n)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧
      {y : RealCoordinates n | ∀ i, y i ∈ Set.Ioo (x i - r) (x i + r)} ⊆ S := by
  have squared (y x : RealCoordinates n) :
      dist y x ^ 2 = ∑ i, dist (y i) (x i) ^ 2 := by
    rw [(EuclideanDistanceFormula n).2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.dist_eq, sq_abs]
  rw [(OpenAndClosedCriteria S).1]
  constructor
  · intro openSet x member
    obtain ⟨radius, positive, inside⟩ := openSet x member
    have root := Real.sqrt_nonneg (n : ℝ)
    have denominator := add_pos_of_nonneg_of_pos root zero_lt_one
    let width := radius / (Real.sqrt n + 1)
    have widthPositive : 0 < width := div_pos positive denominator
    refine ⟨width, widthPositive, ?_⟩
    intro y inBox
    have coordinate (i : Fin n) : dist (y i) (x i) ^ 2 ≤ width ^ 2 := by
      have near := inBox i
      rw [← (SymmetricIntervals _ _).1, Metric.mem_ball] at near
      exact (sq_le_sq₀ dist_nonneg widthPositive.le).mpr near.le
    have bound : dist y x ≤ Real.sqrt n * width := by
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg root widthPositive.le)).mp
      rw [squared, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        _ ≤ ∑ _ : Fin n, width ^ 2 := Finset.sum_le_sum fun i _ => coordinate i
        _ = (n : ℝ) * width ^ 2 := by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    apply inside
    rw [Metric.mem_ball]
    calc
      _ ≤ _ := bound
      _ < (Real.sqrt n + 1) * width := mul_lt_mul_of_pos_right (lt_add_one _) widthPositive
      _ = radius := mul_div_cancel₀ _ denominator.ne'
  · intro boxes x member
    obtain ⟨radius, positive, inside⟩ := boxes x member
    refine ⟨radius, positive, ?_⟩
    intro y near
    apply inside
    intro i
    rw [← (SymmetricIntervals _ _).1, Metric.mem_ball]
    apply lt_of_le_of_lt _ (Metric.mem_ball.mp near)
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [squared]
    exact Finset.single_le_sum (f := fun j => dist (y j) (x j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
abbrev CenteredBoxesGenerateTopology := @exercise_A_2_10 -- 241:3-7

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
