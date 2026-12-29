import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.ConnectedSets

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.17. A closed superset cannot exclude a point
whose every ball meets S. Conversely, if a ball misses S, its
complement is a closed superset excluding the center. -/
theorem definition_A_2_17 (S : Set X) :
    closure S = ⋂₀ {T : Set X | IsClosed T ∧ S ⊆ T} := by
  ext x
  rw [Metric.mem_closure_iff, Set.mem_sInter]
  constructor
  · intro meets T conditions
    obtain ⟨closed, contains⟩ := conditions
    by_contra outside
    have openComplement := (OpenAndClosedCriteria T).2.mp closed
    obtain ⟨r, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openComplement x outside
    obtain ⟨y, member, near⟩ := meets r positive
    rw [dist_comm] at near
    exact inside (Metric.mem_ball.mpr near) (contains member)
  · intro every r positive
    by_contra misses
    have closed := (BallMarginAndClosedBall x positive).1.isClosed_compl
    have contains : S ⊆ (Metric.ball x r)ᶜ := by
      intro y member near
      rw [Metric.mem_ball, dist_comm] at near
      exact misses ⟨y, member, near⟩
    exact every _ ⟨closed, contains⟩ (Metric.mem_ball_self positive)
abbrev CloseByIntersection := @definition_A_2_17 -- 243:16-21

/-- Proposition A.2.18. The whole space is one closed superset.
Their intersection is closed by Proposition A.2.7 and contains
S. If S is closed it is itself a member of the family. -/
theorem proposition_A_2_18 (S : Set X) :
    IsClosed (closure S) ∧ S ⊆ closure S ∧ (IsClosed S → closure S = S) := by
  let family := {T : Set X | IsClosed T ∧ S ⊆ T}
  have whole : Set.univ ∈ family := ⟨isClosed_univ, Set.subset_univ _⟩
  have contains : S ⊆ ⋂₀ family := by
    intro x member
    apply Set.mem_sInter.mpr
    intro T inFamily
    exact inFamily.2 member
  unfold closure
  refine ⟨?_, contains, ?_⟩
  · change IsClosed (⋂₀ family)
    rw [Set.sInter_eq_iInter]
    exact (LawsOfClosedSets (fun _ : Unit => Set.univ) (fun T : family => T.val)
      (fun _ => whole.1) (fun T => T.property.1)).2.2.1
  · intro closed
    apply Set.Subset.antisymm _ contains
    intro x member
    exact Set.mem_sInter.mp member S ⟨closed, Set.Subset.rfl⟩
abbrev ClosureProperties := @proposition_A_2_18 -- 243:23-28

/-- Example A.2.19. Every closed superset of (0,1) contains
both endpoints, since a ball around either endpoint meets the
open interval. The closed interval is itself such a superset. -/
theorem example_A_2_19 :
    closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 ∧
      ∀ T : Set ℝ, IsClosed T → Set.Ioo 0 1 ⊆ T → 0 ∈ T ∧ 1 ∈ T := by
  have endpoints (T : Set ℝ) (closed : IsClosed T) (contains : Set.Ioo 0 1 ⊆ T) :
      0 ∈ T ∧ 1 ∈ T := by
    have outside := (OpenAndClosedCriteria T).2.mp closed
    have balls := (OpenAndClosedCriteria Tᶜ).1.mp outside
    constructor
    · by_contra missing
      obtain ⟨r, positive, disjoint⟩ := balls 0 missing
      obtain ⟨t, above, below⟩ := exists_between (lt_min positive zero_lt_one)
      have near : t ∈ Metric.ball 0 r := by
        rw [(SymmetricIntervals 0 r).1, zero_sub, zero_add]
        exact ⟨(neg_lt_zero.mpr positive).trans above, (lt_min_iff.mp below).1⟩
      exact disjoint near (contains ⟨above, (lt_min_iff.mp below).2⟩)
    · by_contra missing
      obtain ⟨r, positive, disjoint⟩ := balls 1 missing
      obtain ⟨t, above, below⟩ := exists_between (max_lt zero_lt_one (sub_lt_self 1 positive))
      have near : t ∈ Metric.ball 1 r := by
        rw [(SymmetricIntervals 1 r).1]
        exact ⟨(max_lt_iff.mp above).2, below.trans (lt_add_of_pos_right _ positive)⟩
      exact disjoint near (contains ⟨(max_lt_iff.mp above).1, below⟩)
  refine ⟨?_, endpoints⟩
  rw [CloseByIntersection]
  apply Set.Subset.antisymm
  · intro x member
    have closed := (RealIntervalsAndRays (zero_lt_one : (0 : ℝ) < 1)).2.2.2.1
    exact Set.mem_sInter.mp member (Set.Icc 0 1) ⟨closed, Set.Ioo_subset_Icc_self⟩
  · rintro x ⟨lower, upper⟩
    apply Set.mem_sInter.mpr
    rintro T ⟨closed, contains⟩
    obtain ⟨left, right⟩ := endpoints T closed contains
    rcases lower.eq_or_lt with rfl | above
    · exact left
    rcases upper.eq_or_lt with rfl | below
    · exact right
    exact contains ⟨above, below⟩
abbrev CloseOpenUnitInterval := @example_A_2_19 -- 243:29-30

/-- Example A.2.20. In the positive ray the complement of (0,1]
is the trace of the open ray (1,∞). A relative ball at one
still meets (0,1), so no closed superset can omit one. -/
theorem example_A_2_20 :
    closure (Subtype.val ⁻¹' Set.Ioo 0 1 : Set (Set.Ioi (0 : ℝ))) =
      Subtype.val ⁻¹' Set.Ioc 0 1 := by
  let ray := Set.Ioi (0 : ℝ)
  let interval := (Subtype.val : ray → ℝ) ⁻¹' Set.Ioo 0 1
  let candidate := (Subtype.val : ray → ℝ) ⁻¹' Set.Ioc 0 1
  have closed : IsClosed candidate := by
    apply (OpenAndClosedCriteria _).2.mpr
    apply (RelativeOpenness ray _).mpr
    refine ⟨Set.Ioi 1, (RealIntervalsAndRays (one_lt_two : (1 : ℝ) < 2)).2.1, ?_⟩
    ext x
    change 1 < x.val ↔ ¬ (0 < x.val ∧ x.val ≤ 1)
    have positive : 0 < x.val := x.property
    rw [and_iff_right positive, not_le]
  let endpoint : ray := ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩
  have forced (T : Set ray) (closedT : IsClosed T) (contains : interval ⊆ T) :
      endpoint ∈ T := by
    by_contra missing
    have outside := (OpenAndClosedCriteria T).2.mp closedT
    obtain ⟨r, positive, disjoint⟩ := (OpenAndClosedCriteria Tᶜ).1.mp outside endpoint missing
    obtain ⟨t, above, below⟩ := exists_between (max_lt zero_lt_one (sub_lt_self 1 positive))
    let point : ray := ⟨t, (max_lt_iff.mp above).1⟩
    have near : point ∈ Metric.ball endpoint r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      change dist t (1 : ℝ) < r
      rw [← Metric.mem_ball, (SymmetricIntervals 1 r).1]
      exact ⟨(max_lt_iff.mp above).2, below.trans (lt_add_of_pos_right _ positive)⟩
    exact disjoint near (contains ⟨point.property, below⟩)
  rw [CloseByIntersection]
  apply Set.Subset.antisymm
  · intro x member
    exact Set.mem_sInter.mp member candidate ⟨closed, fun _ h => ⟨h.1, h.2.le⟩⟩
  · rintro x ⟨positive, upper⟩
    apply Set.mem_sInter.mpr
    rintro T ⟨closedT, contains⟩
    rcases upper.eq_or_lt with equal | below
    · have same : x = endpoint := Subtype.ext equal
      exact same.symm ▸ forced T closedT contains
    exact contains ⟨positive, below⟩
abbrev CloseInsidePositiveRay := @example_A_2_20 -- 243:31-34

/-- Proposition A.2.21. Both contrapositives. Outside the closure
there is a ball in its complement. Conversely, the complement of
a ball missing S is a closed superset of S excluding the center. -/
theorem proposition_A_2_21 {S : Set X} {x : X} :
    x ∈ closure S ↔ ∀ r > 0, (Metric.ball x r ∩ S).Nonempty := by
  have outside (missing : x ∉ closure S) :
      ¬ ∀ r > 0, (Metric.ball x r ∩ S).Nonempty := by
    obtain ⟨closed, contains, _⟩ := ClosureProperties S
    have openComplement := (OpenAndClosedCriteria _).2.mp closed
    obtain ⟨r, positive, disjoint⟩ :=
      (OpenAndClosedCriteria _).1.mp openComplement x missing
    intro meets
    obtain ⟨y, near, member⟩ := meets r positive
    exact disjoint near (contains member)
  have misses (failure : ¬ ∀ r > 0, (Metric.ball x r ∩ S).Nonempty) :
      x ∉ closure S := by
    obtain ⟨r, fails⟩ := not_forall.mp failure
    obtain ⟨positive, empty⟩ := Classical.not_imp.mp fails
    have contains : S ⊆ (Metric.ball x r)ᶜ := by
      intro y member near
      exact empty ⟨y, near, member⟩
    have closed := (BallMarginAndClosedBall x positive).1.isClosed_compl
    intro member
    exact Set.mem_sInter.mp member _ ⟨closed, contains⟩ (Metric.mem_ball_self positive)
  exact not_iff_not.mp ⟨outside, misses⟩
abbrev ApproachFromWithin := @proposition_A_2_21 -- 243:37-244:10

/-- Definition A.2.22. Any open subset containing x supplies a
ball at x. Conversely, the ball itself is an open subset containing
x. The boundary is the closure with the interior removed. -/
theorem definition_A_2_22 (S : Set X) :
    interior S = {x | x ∈ S ∧ ∃ r > 0, Metric.ball x r ⊆ S} ∧
      frontier S = closure S \ interior S := by
  refine ⟨?_, rfl⟩
  ext x
  unfold interior
  rw [Set.mem_sUnion]
  constructor
  · rintro ⟨U, ⟨openU, inside⟩, member⟩
    obtain ⟨r, positive, ball⟩ := (OpenAndClosedCriteria U).1.mp openU x member
    exact ⟨inside member, r, positive, ball.trans inside⟩
  · rintro ⟨_, r, positive, inside⟩
    have openBall := (BallMarginAndClosedBall x positive).1
    exact ⟨Metric.ball x r, ⟨openBall, inside⟩, Metric.mem_ball_self positive⟩
abbrev InteriorAndFrontier := @definition_A_2_22 -- 244:14-20

/-- Example A.2.23, supplied proof. Closing (0,1] adds zero
by Example A.2.19. Its interior loses one since each ball
about one reaches further to the right. -/
theorem example_A_2_23 :
    closure (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 ∧
    interior (Set.Ioc (0 : ℝ) 1) = Set.Ioo 0 1 ∧
    frontier (Set.Ioc (0 : ℝ) 1) = {0, 1} := by
  have intervals := RealIntervalsAndRays (zero_lt_one : (0 : ℝ) < 1)
  have included : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 1 := fun _ h => ⟨h.1, h.2.le⟩
  have outer : closure (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 := by
    rw [CloseByIntersection]
    apply Set.Subset.antisymm
    · intro x member
      exact Set.mem_sInter.mp member (Set.Icc 0 1)
        ⟨intervals.2.2.2.1, fun _ h => ⟨h.1.le, h.2⟩⟩
    · rintro x ⟨lower, upper⟩
      apply Set.mem_sInter.mpr
      rintro T ⟨closed, contains⟩
      rcases lower.eq_or_lt with rfl | positive
      · exact (CloseOpenUnitInterval.2 T closed (included.trans contains)).1
      exact contains ⟨positive, upper⟩
  obtain ⟨inside, boundary⟩ := InteriorAndFrontier (Set.Ioc (0 : ℝ) 1)
  have inner : interior (Set.Ioc (0 : ℝ) 1) = Set.Ioo 0 1 := by
    rw [inside]
    ext x
    constructor
    · rintro ⟨⟨positive, upper⟩, r, radius, ball⟩
      refine ⟨positive, ?_⟩
      rcases upper.eq_or_lt with rfl | below
      · obtain ⟨t, above, near⟩ := exists_between (lt_add_of_pos_right (1 : ℝ) radius)
        rw [(SymmetricIntervals 1 r).1] at ball
        exact (above.not_ge (ball ⟨(sub_lt_self 1 radius).trans above, near⟩).2).elim
      exact below
    · intro member
      obtain ⟨r, positive, ball⟩ := (OpenAndClosedCriteria _).1.mp intervals.1 x member
      exact ⟨included member, r, positive, ball.trans included⟩
  refine ⟨outer, inner, ?_⟩
  rw [boundary, outer, inner]
  ext x
  constructor
  · rintro ⟨⟨lower, upper⟩, outside⟩
    rcases lower.eq_or_lt with left | positive
    · exact Or.inl left.symm
    rcases upper.eq_or_lt with right | below
    · exact Or.inr right
    exact (outside ⟨positive, below⟩).elim
  · rintro (rfl | endpoint)
    · simp
    change x = 1 at endpoint
    rw [endpoint]
    simp
abbrev HalfOpenEndpoints := @example_A_2_23 -- 244:21-22

/-- Example A.2.24, supplied proof. In the printed pair and
indeed in any discrete metric space, no unit ball reaches a
point other than its center. -/
theorem example_A_2_24 (unitDistance : ∀ x y : X, x ≠ y → dist x y = 1) (x : X) :
    closure {x} = {x} ∧ interior {x} = {x} ∧ frontier {x} = ∅ := by
  have isolated (center : X) : Metric.ball center 1 ⊆ {center} := by
    intro y near
    rw [Metric.mem_ball] at near
    rw [Set.mem_singleton_iff]
    by_contra different
    rw [unitDistance y center different] at near
    exact lt_irrefl _ near
  have outer : closure {x} = {x} := by
    apply Set.Subset.antisymm _ (ClosureProperties {x}).2.1
    intro y member
    obtain ⟨z, near, equal⟩ := ApproachFromWithin.mp member 1 zero_lt_one
    have same := Set.mem_singleton_iff.mp (isolated y near)
    exact Set.mem_singleton_iff.mpr (same.symm.trans (Set.mem_singleton_iff.mp equal))
  obtain ⟨inside, boundary⟩ := InteriorAndFrontier {x}
  have inner : interior {x} = {x} := by
    rw [inside]
    ext y
    constructor
    · exact fun member => member.1
    · rintro (rfl : y = x)
      exact ⟨rfl, 1, zero_lt_one, isolated y⟩
  refine ⟨outer, inner, ?_⟩
  rw [boundary, outer, inner, Set.sdiff_self]
abbrev SingletonInDiscretePair := @example_A_2_24 -- 244:23-24

/-- Proposition A.2.25. Each point of an included ball has a
smaller ball inside it. Thus the whole first ball lies in the
interior. The boundary is an intersection of two closed sets. -/
theorem proposition_A_2_25 (S : Set X) :
    IsOpen (interior S) ∧ IsClosed (frontier S) := by
  obtain ⟨inside, boundary⟩ := InteriorAndFrontier S
  have openInterior : IsOpen (interior S) := by
    apply (OpenAndClosedCriteria _).1.mpr
    intro x member
    rw [inside] at member
    obtain ⟨_, r, positive, included⟩ := member
    refine ⟨r, positive, ?_⟩
    intro z near
    have openBall := (BallMarginAndClosedBall x positive).1
    obtain ⟨s, radius, smaller⟩ := (OpenAndClosedCriteria _).1.mp openBall z near
    rw [inside]
    exact ⟨included near, s, radius, smaller.trans included⟩
  refine ⟨openInterior, ?_⟩
  rw [boundary]
  change IsClosed (closure S ∩ (interior S)ᶜ)
  exact (ClosureProperties S).1.inter openInterior.isClosed_compl
abbrev InteriorOpenBoundaryClosed := @proposition_A_2_25 -- 244:25-31

/-- Proposition A.2.26. A ball about a boundary point meets S
by Proposition A.2.21 and cannot lie in S. Conversely, outside
the boundary some ball misses S or misses its complement. -/
theorem proposition_A_2_26 {S : Set X} {x : X} :
    x ∈ frontier S ↔ ∀ r > 0,
      (Metric.ball x r ∩ S).Nonempty ∧ (Metric.ball x r ∩ Sᶜ).Nonempty := by
  obtain ⟨inside, boundary⟩ := InteriorAndFrontier S
  rw [boundary]
  constructor
  · rintro ⟨nearby, notInterior⟩ r positive
    refine ⟨ApproachFromWithin.mp nearby r positive, ?_⟩
    by_contra misses
    have included : Metric.ball x r ⊆ S := by
      intro z near
      by_contra outside
      exact misses ⟨z, near, outside⟩
    rw [inside] at notInterior
    exact notInterior ⟨included (Metric.mem_ball_self positive), r, positive, included⟩
  · intro meetsBoth
    by_contra missing
    by_cases nearby : x ∈ closure S
    · have member : x ∈ interior S := by
        by_contra notInterior
        exact missing ⟨nearby, notInterior⟩
      rw [inside] at member
      obtain ⟨_, r, positive, included⟩ := member
      obtain ⟨z, near, outside⟩ := (meetsBoth r positive).2
      exact outside (included near)
    · obtain ⟨closed, contains, _⟩ := ClosureProperties S
      have openComplement := (OpenAndClosedCriteria _).2.mp closed
      obtain ⟨r, positive, disjoint⟩ :=
        (OpenAndClosedCriteria _).1.mp openComplement x nearby
      obtain ⟨z, near, member⟩ := (meetsBoth r positive).1
      exact disjoint near (contains member)
abbrev ApproachFromBothSides := @proposition_A_2_26 -- 244:35-46

/-- Corollary A.2.27. Apply Proposition A.2.21 separately to
the two sides of the criterion in Proposition A.2.26. -/
theorem corollary_A_2_27 (S : Set X) : frontier S = closure S ∩ closure Sᶜ := by
  ext x
  rw [ApproachFromBothSides, Set.mem_inter_iff, ApproachFromWithin, ApproachFromWithin]
  constructor
  · intro both
    exact ⟨fun r positive => (both r positive).1, fun r positive => (both r positive).2⟩
  · rintro ⟨meetsSet, meetsComplement⟩ r positive
    exact ⟨meetsSet r positive, meetsComplement r positive⟩
abbrev FrontierIntersection := @corollary_A_2_27 -- 244:49-49

/-- Exercise A.2.14(a), supplied proof. Every boundary point
lies in the closure. Conversely, each point of the closure is
either an interior point or a boundary point. -/
theorem exercise_A_2_14_a {S : Set X} : IsClosed S ↔ frontier S ⊆ S := by
  obtain ⟨closedClosure, contains, fixed⟩ := ClosureProperties S
  obtain ⟨inside, boundary⟩ := InteriorAndFrontier S
  rw [boundary]
  constructor
  · intro closed
    rw [fixed closed]
    exact fun _ member => member.1
  · intro containsBoundary
    have same : closure S = S := by
      apply Set.Subset.antisymm _ contains
      intro x member
      by_cases interiorPoint : x ∈ interior S
      · rw [inside] at interiorPoint
        exact interiorPoint.1
      exact containsBoundary ⟨member, interiorPoint⟩
    rw [same] at closedClosure
    exact closedClosure
abbrev BoundaryInsideClosedSet := @exercise_A_2_14_a -- 245:11-12

/-- Exercise A.2.14(b), supplied proof. The intersection in
Corollary A.2.27 exchanges factors on passing to the complement.
Apply part (a) to that complement. -/
theorem exercise_A_2_14_b {S : Set X} : IsOpen S ↔ frontier S ∩ S = ∅ := by
  have sameBoundary : frontier Sᶜ = frontier S := by
    rw [FrontierIntersection, FrontierIntersection, compl_compl, Set.inter_comm]
  have complement : IsOpen S ↔ IsClosed Sᶜ := by
    rw [(OpenAndClosedCriteria Sᶜ).2, compl_compl]
  rw [complement, BoundaryInsideClosedSet, sameBoundary]
  constructor
  · intro outside
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨boundary, member⟩
    exact outside boundary member
  · intro empty x boundary member
    have both : x ∈ frontier S ∩ S := ⟨boundary, member⟩
    rw [empty] at both
    exact both
abbrev BoundaryOutsideOpenSet := @exercise_A_2_14_b -- 245:13-13

/-- Exercise A.2.15(a), supplied proof. Each point of an open
set has a ball inside the set, and every interior is open. -/
theorem exercise_A_2_15_a {S : Set X} : IsOpen S ↔ interior S = S := by
  constructor
  · intro openSet
    rw [(InteriorAndFrontier S).1]
    ext x
    constructor
    · exact fun member => member.1
    · intro member
      exact ⟨member, (OpenAndClosedCriteria S).1.mp openSet x member⟩
  · intro same
    have openInterior := (InteriorOpenBoundaryClosed S).1
    rw [same] at openInterior
    exact openInterior
abbrev InteriorFixedPoints := @exercise_A_2_15_a -- 245:14-15

/-- Exercise A.2.15(b), supplied proof. The same ball that
witnesses openness at a point of T lies in S as well. -/
theorem exercise_A_2_15_b {S T : Set X} (openT : IsOpen T) (included : T ⊆ S) :
    T ⊆ interior S := by
  intro x member
  obtain ⟨r, positive, ball⟩ := (OpenAndClosedCriteria T).1.mp openT x member
  rw [(InteriorAndFrontier S).1]
  exact ⟨included member, r, positive, ball.trans included⟩
abbrev InteriorMaximality := @exercise_A_2_15_b -- 245:16-16

/-- Exercise A.2.16(a), supplied proof. Any open set meeting
the closure contains a ball about a point of the closure and so
meets the original set. A separation would therefore restrict
to one of the original set. -/
theorem exercise_A_2_16_a {S : Set X} (connected : IsConnected S) :
    IsConnected (closure S) := by
  have included := (ClosureProperties S).2.1
  have meets (U : Set X) (openU : IsOpen U) (touches : (closure S ∩ U).Nonempty) :
      (S ∩ U).Nonempty := by
    obtain ⟨x, nearby, member⟩ := touches
    obtain ⟨r, positive, inside⟩ := (OpenAndClosedCriteria U).1.mp openU x member
    obtain ⟨y, near, inSet⟩ := ApproachFromWithin.mp nearby r positive
    exact ⟨y, inSet, inside near⟩
  obtain ⟨x, member⟩ := connected.1
  refine ⟨⟨x, included member⟩, ?_⟩
  intro U V openU openV cover left right
  obtain ⟨z, inSet, both⟩ := connected.2 U V openU openV (included.trans cover)
    (meets U openU left) (meets V openV right)
  exact ⟨z, included inSet, both⟩
abbrev ClosureRemainsConnected := @exercise_A_2_16_a -- 245:17-18

/-- Exercise A.2.16(b), supplied counterexample following the
planar hint. Opposite closed quadrants meet at the origin.
Their union has interior points on both sides of the vertical
axis but none on the axis itself. -/
theorem exercise_A_2_16_b :
    ∃ S : Set (ℝ × ℝ), IsConnected S ∧ DisconnectedNonempty (interior S) := by
  let lower := Set.Iic (0 : ℝ)
  let upper := Set.Ici (0 : ℝ)
  let S := (lower ×ˢ lower) ∪ (upper ×ˢ upper)
  have zero : (0 : ℝ) ≤ 0 := le_rfl
  have lowerConnected : IsConnected lower :=
    (ConnectedRealSubsets (show lower.Nonempty from ⟨0, zero⟩)).mpr
      (.inl (.inr (.inr (.inl ⟨0, .inl rfl⟩))))
  have upperConnected : IsConnected upper :=
    (ConnectedRealSubsets (show upper.Nonempty from ⟨0, zero⟩)).mpr
      (.inl (.inr (.inl ⟨0, .inl rfl⟩)))
  have connected : IsConnected S :=
    IsConnected.union ⟨(0, 0), ⟨zero, zero⟩, ⟨zero, zero⟩⟩
      (lowerConnected.prod lowerConnected) (upperConnected.prod upperConnected)
  have below : (-1 : ℝ) < 0 := neg_one_lt_zero
  have above : (0 : ℝ) < 1 := zero_lt_one
  have negative : ((-1, -1) : ℝ × ℝ) ∈ interior S := by
    have inside : Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ) ⊆ S :=
      fun p h => .inl ⟨(show p.1 < 0 from h.1).le, (show p.2 < 0 from h.2).le⟩
    exact InteriorMaximality (isOpen_Iio.prod isOpen_Iio) inside
      ⟨below, below⟩
  have positive : ((1, 1) : ℝ × ℝ) ∈ interior S := by
    have inside : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ⊆ S :=
      fun p h => .inr ⟨(show 0 < p.1 from h.1).le, (show 0 < p.2 from h.2).le⟩
    exact InteriorMaximality (isOpen_Ioi.prod isOpen_Ioi) inside ⟨above, above⟩
  have axis (y : ℝ) : (0, y) ∉ interior S := by
    rw [(InteriorAndFrontier S).1]
    rintro ⟨_, r, radius, included⟩
    have half := half_pos radius
    have small := half_lt_self radius
    by_cases nonnegative : 0 ≤ y
    · have near : (-(r / 2), y + r / 2) ∈ Metric.ball ((0, y) : ℝ × ℝ) r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (by simpa [abs_of_pos half] using small)
          (by simpa [abs_of_pos half] using small)
      rcases included near with left | right
      · exact (add_pos_of_nonneg_of_pos nonnegative half).not_ge left.2
      · exact (neg_lt_zero.mpr half).not_ge right.1
    · have near : (r / 2, y) ∈ Metric.ball ((0, y) : ℝ × ℝ) r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (by simpa [abs_of_pos half] using small) (by simpa using radius)
      rcases included near with left | right
      · exact half.not_ge left.1
      · exact nonnegative right.2
  refine ⟨S, connected, ⟨(-1, -1), negative⟩, ?_⟩
  intro joined
  let west := Set.Iio (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let east := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have cover : interior S ⊆ west ∪ east := by
    rintro ⟨x, y⟩ member
    rcases lt_trichotomy x 0 with left | rfl | right
    · exact .inl ⟨left, trivial⟩
    · exact (axis y member).elim
    · exact .inr ⟨right, trivial⟩
  obtain ⟨p, _, left, right⟩ := joined.2 west east (isOpen_Iio.prod isOpen_univ)
    (isOpen_Ioi.prod isOpen_univ) cover ⟨(-1, -1), negative, below, trivial⟩
    ⟨(1, 1), positive, above, trivial⟩
  exact (lt_asymm (show p.1 < 0 from left.1) right.1)
abbrev InteriorCanDisconnect := @exercise_A_2_16_b -- 245:19-20

/-- Exercise A.2.17, supplied proof. The interior is itself
one of the open subsets in the union. Each open subset lies
in the interior by Exercise A.2.15(b). -/
theorem exercise_A_2_17 {S : Set X} :
    interior S = ⋃₀ {T : Set X | IsOpen T ∧ T ⊆ S} := by
  have inside : interior S ⊆ S := by
    rw [(InteriorAndFrontier S).1]
    exact fun _ member => member.1
  have openInterior := (InteriorOpenBoundaryClosed S).1
  ext x
  rw [Set.mem_sUnion]
  constructor
  · intro member
    exact ⟨interior S, ⟨openInterior, inside⟩, member⟩
  · rintro ⟨T, ⟨openT, included⟩, member⟩
    exact InteriorMaximality openT included member
abbrev InteriorUnionFormula := @exercise_A_2_17 -- 245:21-21

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
