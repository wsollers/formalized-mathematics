import OSearcoid.MetricSpaces.Chapter10.Products
import OSearcoid.MetricSpaces.Chapter04.Density
import OSearcoid.MetricSpaces.Chapter05.Radii
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Metric Chapter02 Chapter03 Chapter04 Chapter05 Chapter07
variable {X : Type*} [MetricSpace X]

theorem p200_l03 : Dense rationalLine ∧ Dense rationalLineᶜ ∧ rationalLine ∩ rationalLineᶜ = ∅ :=
  ⟨(example_4_2_3 ℝ).2.1,(example_4_2_3 ℝ).2.2,inter_compl_self _⟩
abbrev TwoDenseSetsCanBeDisjoint := p200_l03

theorem theorem_10_11_1 {family : Set (Set X)} (finite : family.Finite)
    (opened : ∀ U ∈ family, IsOpen U) (dense : ∀ U ∈ family, Dense U) :
    IsOpen (⋂₀ family) ∧ Dense (⋂₀ family) :=
  ⟨finite.isOpen_sInter opened, finite.dense_sInter opened dense⟩
abbrev FiniteIntersectionsOfOpenDenseSetsAreOpenDense := @theorem_10_11_1

theorem example_10_11_2_open :
    (∀ q : ℚ, IsOpen ({(q : ℝ)}ᶜ : Set ℝ) ∧ Dense ({(q : ℝ)}ᶜ : Set ℝ)) ∧
    ¬ IsOpen (⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ)) := by
  refine ⟨fun q => ⟨isClosed_singleton.isOpen_compl, dense_compl_singleton _⟩, ?_⟩
  have equality : (⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ)) = rationalLineᶜ := by
    ext x; simp [rationalLine, eq_comm]
  rw [equality]
  intro opened
  have empty := opened.interior_eq.symm.trans example_3_6_3.2.2.2
  exact p200_l03.2.1.nonempty.ne_empty empty
abbrev RationalPuncturesHaveANonopenIntersection := example_10_11_2_open

theorem example_10_11_2_real :
    (∀ r : ℝ, IsOpen ({r}ᶜ : Set ℝ) ∧ Dense ({r}ᶜ : Set ℝ)) ∧
      (⋂ r : ℝ, ({r}ᶜ : Set ℝ)) = ∅ :=
  ⟨fun _ => ⟨isClosed_singleton.isOpen_compl,dense_compl_singleton _⟩, by ext; simp⟩
abbrev AllRealPuncturesHaveEmptyIntersection := example_10_11_2_real

theorem example_10_11_2_rational :
    (∀ q : ℚ, IsOpen ({q}ᶜ : Set ℚ) ∧ Dense ({q}ᶜ : Set ℚ)) ∧
      (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) = ∅ :=
  ⟨fun _ => ⟨isClosed_singleton.isOpen_compl,dense_compl_singleton _⟩, by ext; simp⟩
abbrev CountablyManyRationalPuncturesHaveEmptyIntersection := example_10_11_2_rational

theorem p200_l36 (S : Set X) : IsMeagre S ↔ ∃ family : Set (Set X),
    family.Countable ∧ (∀ A ∈ family, IsNowhereDense A) ∧ S = ⋃₀ family := by
  rw [isMeagre_iff_countable_union_isNowhereDense]
  constructor
  · rintro ⟨family, thin, small, cover⟩
    refine ⟨(S ∩ ·) '' family,small.image _, ?_, ?_⟩
    · rintro _ ⟨A,member,rfl⟩
      exact (thin A member).mono inter_subset_right
    ext x
    simp only [mem_sUnion, exists_mem_image, mem_inter_iff]
    constructor
    · intro inside
      obtain ⟨A,member,hx⟩ := mem_sUnion.mp (cover inside)
      exact ⟨A,member,inside,hx⟩
    rintro ⟨_,_,inside,_⟩; exact inside
  rintro ⟨family, small, thin, rfl⟩
  exact ⟨family, thin, small, Subset.rfl⟩
abbrev FirstCategoryIsAnExactCountableUnionOfNowhereDenseSets := @p200_l36

def p200_l37 (S : Set X) := ¬ IsMeagre S
abbrev SecondCategory := @p200_l37

theorem definition_10_11_3 (X : Type*) [MetricSpace X] :
    BaireSpace X ↔ ∀ family : Set (Set X), family.Nonempty → family.Countable →
      (∀ U ∈ family, IsOpen U) → (∀ U ∈ family, Dense U) → Dense (⋂₀ family) := by
  refine ⟨fun _ _ _ small opened dense => dense_sInter_of_isOpen opened small dense, ?_⟩
  intro test
  constructor
  intro sequence opened dense
  rw [← sInter_range]
  exact test _ (range_nonempty _) (countable_range _) (forall_mem_range.mpr opened)
    (forall_mem_range.mpr dense)
abbrev BairePropertyByNonemptyCountableFamilies := definition_10_11_3

theorem theorem_10_11_4 (X : Type*) [MetricSpace X] [CompleteSpace X] : BaireSpace X :=
  inferInstance
abbrev CompleteMetricSpacesAreBaire := theorem_10_11_4

theorem p201_l16 (opens : ℕ → Set X) (dense : ∀ n, Dense (opens n)) :
    IsolatedPoints (univ : Set X) ⊆ ⋂ n, opens n := by
  rw [← exercise_4_18]
  exact fun _ member => mem_iInter.mpr fun n => mem_sInter.mp member _ (dense n)
abbrev EveryIsolatedPointSurvivesAllDenseIntersections := @p201_l16

theorem p201_l22 {W : Set X} (none : Disjoint W (IsolatedPoints univ))
    {x : X} {r : ℝ} (positive : 0 < r) (inside : ball x r ⊆ W) : 0 < diam (ball x r) := by
  by_contra! small
  have singleton : ball x r = {x} := by
    refine Subset.antisymm (fun y member => mem_singleton_iff.mpr (dist_le_zero.mp ?_))
      (singleton_subset_iff.mpr (mem_ball_self positive))
    exact (dist_le_diam_of_mem isBounded_ball member (mem_ball_self positive)).trans small
  exact disjoint_left.mp none (inside (mem_ball_self positive))
    ((example_4_1_8_singleton x).2.mp (singleton ▸ isOpen_ball))
abbrev BallsAvoidingIsolatedPointsHavePositiveDiameter := @p201_l22

def prefixOpen (opens : ℕ → Set X) (n : ℕ) := ⋂ i < n, opens i

def p201_l25 (opens : ℕ → Set X) (A B : Set X) :=
  closure B ⊆ A ∧ (∃ n, B ⊆ prefixOpen opens n ∧ ¬ A ⊆ prefixOpen opens n) ∧ diam B ≤ diam A/2
abbrev ClosedRefinementAdvancingThroughDenseOpensAndHalvingDiameter := @p201_l25

theorem p201_l30 {opens : ℕ → Set X} (opened : ∀ n, IsOpen (opens n))
    (dense : ∀ n, Dense (opens n)) {A : Set X} (openA : IsOpen A)
    (present : A.Nonempty) (positive : 0 < diam A) (fails : ∃ n, ¬ A ⊆ prefixOpen opens n) :
    ∃ x : X, ∃ r > 0, p201_l25 opens A (ball x r) := by
  obtain ⟨n,missing⟩ := fails
  have both := theorem_10_11_1 ((finite_Iio n).image opens)
    (by rintro _ ⟨i,_,rfl⟩; exact opened i) (by rintro _ ⟨i,_,rfl⟩; exact dense i)
  have equality : ⋂₀ (opens '' Iio n) = prefixOpen opens n := by
    ext x; simp [prefixOpen,mem_sInter]
  rw [equality] at both
  obtain ⟨openPrefix,densePrefix⟩ := both
  obtain ⟨x,first,second⟩ := densePrefix.exists_mem_open openA present
  have inside : x ∈ A ∩ prefixOpen opens n := ⟨second,first⟩
  obtain ⟨r,bounds,subset⟩ := exercise_5_2 (U := A ∩ prefixOpen opens n) (a := x)
    ⟨x,inside⟩ (openA.inter openPrefix) inside (show 0 < diam A/4 by positivity)
  exact ⟨x,r,bounds.1,(closure_ball_subset_closedBall.trans subset).trans inter_subset_left,
    ⟨n,(ball_subset_closedBall.trans subset).trans inter_subset_right,missing⟩,
    (diam_ball bounds.1.le).trans (by linarith [bounds.2])⟩
abbrev EveryEligibleBallAdmitsASmallerClosedRefinement := @p201_l30

theorem p201_l38 {opens balls : ℕ → Set X}
    (advance : ∀ n, p201_l25 opens (balls n) (balls (n+1))) (n : ℕ) :
    balls n ⊆ prefixOpen opens n := by
  induction n with
  | zero => simp [prefixOpen]
  | succ n previous =>
    obtain ⟨m,nextPrefix,missed⟩ := (advance n).2.1
    have later : n < m := by
      by_contra! earlier
      exact missed (fun x member => mem_iInter₂.mpr fun i hi =>
        mem_iInter₂.mp (previous member) i (hi.trans_le earlier))
    exact fun x member => mem_iInter₂.mpr fun i hi =>
      mem_iInter₂.mp (nextPrefix member) i (hi.trans_le later)
abbrev RefinementsSatisfySuccessivelyLongerPrefixes := @p201_l38

theorem p202_l03 {opens balls : ℕ → Set X}
    (advance : ∀ n, p201_l25 opens (balls n) (balls (n+1))) :
    (⋂ n, closure (balls n)) ⊆ (⋂ n, balls n) ∧ (⋂ n, balls n) ⊆ ⋂ n, opens n := by
  refine ⟨fun x hx => mem_iInter.mpr fun n => (advance n).1 (mem_iInter.mp hx _),
    fun x hx => mem_iInter.mpr fun n => ?_⟩
  exact mem_iInter₂.mp (p201_l38 advance (n+1) (mem_iInter.mp hx _)) n (Nat.lt_succ_self n)
abbrev ClosureNestPointsBelongToEveryBallAndEveryDenseOpen := @p202_l03

theorem p199_l111_counterexample : CompleteSpace Empty ∧
    Dense (univ : Set Empty) ∧ IsOpen (univ : Set Empty) ∧
      ¬ (⋂ _ : ℕ, (univ : Set Empty)).Nonempty := by
  exact ⟨inferInstance,dense_univ,isOpen_univ,fun ⟨x,_⟩ => nomatch x⟩
abbrev DensityInTheEmptySpaceDoesNotGiveInhabitants := p199_l111_counterexample

-- `[Nonempty X]` added because of Errata OSearcoid-030.
theorem p199_l111_nonempty [Nonempty X] [CompleteSpace X] {family : Set (Set X)}
    (small : family.Countable) (opened : ∀ U ∈ family, IsOpen U)
    (dense : ∀ U ∈ family, Dense U) : (⋂₀ family).Nonempty :=
  (dense_sInter_of_isOpen opened small dense).nonempty
abbrev CountablyManyDenseOpensMeetInAnInhabitedCompleteSpace := @p199_l111_nonempty

theorem p200_l38 [CompleteSpace X] {U : Set X} (opened : IsOpen U) (present : U.Nonempty) :
    p200_l37 U := not_isMeagre_of_isOpen opened present
abbrev InhabitedOpenPartsOfACompleteSpaceAreSecondCategory := @p200_l38

theorem example_10_11_5_closed [CompleteSpace X] {S : Set X} (closed : IsClosed S) :
    BaireSpace S := by
  letI := closed.isComplete.completeSpace_coe
  infer_instance
abbrev ClosedSubspacesOfCompleteSpacesAreBaire := @example_10_11_5_closed

theorem example_10_11_5_open [CompleteSpace X] {S : Set X} (opened : IsOpen S) :
    BaireSpace S := opened.baireSpace
abbrev OpenSubspacesOfCompleteSpacesAreBaire := @example_10_11_5_open

theorem p202_l28 : BaireSpace (Ioi (0 : ℝ)) ∧ ¬ CompleteSpace (Ioi (0 : ℝ)) := by
  refine ⟨isOpen_Ioi.baireSpace, ?_⟩
  rw [completeSpace_coe_iff_isComplete, ← Real.range_exp]
  exact p186_l34.2.2.2
abbrev PositiveRayIsBaireButIncomplete := p202_l28

theorem p202_l30 (X : Type*) [MetricSpace X] [Finite X] :
    CompleteSpace X ∧ IsolatedPoints (univ : Set X) = univ := by
  letI := example_4_3_8_finite X
  exact ⟨inferInstance, exercise_4_9⟩
abbrev FiniteMetricSpacesAreCompleteAndDiscrete := p202_l30

theorem p202_l31 : CompleteSpace ℕ ∧ IsolatedPoints (univ : Set ℕ) = univ ∧
    reciprocals.Countable ∧ ¬ IsComplete reciprocals :=
  ⟨inferInstance, exercise_4_9, countable_range _, example_10_2_3_inverse.2⟩
abbrev CompleteCountingSpaceContrastsWithItsReciprocals := p202_l31

theorem p202_l36 [Countable X] [Nonempty X] (none : IsolatedPoints (univ : Set X) = ∅) :
    ¬ BaireSpace X := by
  intro baire
  have punctures (x : X) : Dense ({x}ᶜ : Set X) := by
    apply dense_compl_singleton_iff_not_open.mpr
    intro opened
    have member := (example_4_1_8_singleton x).2.mp opened
    rw [none] at member
    exact member
  obtain ⟨x, member⟩ := (dense_iInter_of_isOpen (fun x => isClosed_singleton.isOpen_compl)
    punctures).nonempty
  exact mem_iInter.mp member x rfl
abbrev CountableInhabitedSpacesWithoutIsolatedPointsAreNotBaire := @p202_l36

theorem p202_l33 : IsolatedPoints (univ : Set ℚ) = ∅ ∧ ¬ CompleteSpace ℚ := by
  have none : IsolatedPoints (univ : Set ℚ) = ∅ :=
    eq_empty_of_forall_notMem fun x member => dense_compl_singleton_iff_not_open.mp
      (dense_compl_singleton x) ((example_4_1_8_singleton x).2.mpr member)
  exact ⟨none, fun complete => p202_l36 none (theorem_10_11_4 ℚ)⟩
abbrev RationalsHaveNoIsolatedPointsAndAreIncomplete := p202_l33

theorem question_10_11_6_counterexample :
    Countable Empty ∧ CompleteSpace Empty ∧ IsolatedPoints (univ : Set Empty) = ∅ :=
  ⟨inferInstance,inferInstance,by ext x; cases x⟩
abbrev EmptySpaceIsCountableCompleteAndHasNoIsolatedPoint := question_10_11_6_counterexample

-- `[Nonempty X]` added because of Errata OSearcoid-030.
theorem question_10_11_6_nonempty [Countable X] [Nonempty X] [CompleteSpace X] :
    (IsolatedPoints (univ : Set X)).Nonempty :=
  nonempty_iff_ne_empty.mpr fun none => p202_l36 none (theorem_10_11_4 X)
abbrev CountableNonemptyCompleteSpacesHaveAnIsolatedPoint := @question_10_11_6_nonempty

theorem example_10_11_7 : ¬ Countable ℝ := by
  intro countable
  obtain ⟨x, isolated⟩ := question_10_11_6_nonempty (X := ℝ)
  exact dense_compl_singleton_iff_not_open.mp (dense_compl_singleton x)
    ((example_4_1_8_singleton x).2.mpr isolated)
abbrev BaireForcesTheRealLineToBeUncountable := example_10_11_7

theorem example_10_11_8 {K E F : Type*} [RCLike K] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace K E] [NormedSpace K F] [CompleteSpace E]
    [CompleteSpace F] (identification : E ≃ₗ[K] F) :
    Continuous identification ↔ Continuous identification.symm :=
  ⟨identification.continuous_symm, identification.symm.continuous_symm⟩
abbrev LinearIdentificationsOfBanachSpacesAreContinuousInBothDirectionsOrNeither :=
  @example_10_11_8

def denseComplementTest (X : Type*) [MetricSpace X] :=
  ∀ family : Set (Set X), family.Countable →
    (∀ A ∈ family, IsClosed A ∧ IsNowhereDense A) → Dense (⋃₀ family)ᶜ

def emptyInteriorTest (X : Type*) [MetricSpace X] :=
  ∀ family : Set (Set X), family.Countable →
    (∀ A ∈ family, IsNowhereDense A) → interior (⋃₀ family) = ∅

def noOpenUnionTest (X : Type*) [MetricSpace X] :=
  ∀ family : Set (Set X), family.Countable →
    (∀ A ∈ family, IsNowhereDense A) → (⋃₀ family).Nonempty → ¬ IsOpen (⋃₀ family)

theorem exercise_10_8_i [Nonempty X] (baire : BaireSpace X) : denseComplementTest X := by
  intro family countable thin
  rw [sUnion_eq_biUnion, compl_iUnion₂]
  exact dense_biInter_of_isOpen
    (fun A member => (thin A member).1.isOpen_compl) countable
    (fun A member => (isClosed_isNowhereDense_iff_compl.mp (thin A member)).2)
abbrev BaireGivesDenseComplementsOfClosedNowhereDenseUnions := @exercise_10_8_i

theorem p304_l51 (family : Set (Set X)) : ⋃₀ family ⊆ ⋃₀ (closure '' family) := by
  rintro x member
  obtain ⟨A, inside, belongs⟩ := mem_sUnion.mp member
  exact mem_sUnion.mpr ⟨closure A, mem_image_of_mem _ inside, subset_closure belongs⟩
abbrev UnionsAreEnlargedByClosingEachMember := @p304_l51

theorem p304_l56_counterexample :
    Dense (⋃₀ (closure '' (∅ : Set (Set ℝ))))ᶜ ∧
      ¬ Dense (⋂₀ (closure '' (∅ : Set (Set ℝ))))ᶜ := by
  simp
  exact fun dense => dense.nonempty.ne_empty rfl
abbrev EmptyFamilyDistinguishesUnionAndIntersectionComplementTests := p304_l56_counterexample

-- The sets compared are unions because of Errata OSearcoid-053.
theorem exercise_10_8_ii (test : denseComplementTest X) : emptyInteriorTest X := by
  intro family countable thin
  apply interior_eq_empty_iff_dense_compl.mpr
  apply Dense.mono (compl_subset_compl.mpr (p304_l51 family))
  apply test _ (countable.image closure)
  rintro _ ⟨A, member, rfl⟩
  exact ⟨isClosed_closure,(thin A member).closure⟩
abbrev DenseComplementTestForcesEmptyInteriorOfAllThinUnions := @exercise_10_8_ii

theorem exercise_10_8_iii (test : emptyInteriorTest X) : noOpenUnionTest X := by
  intro family countable thin present opened
  exact present.ne_empty (opened.interior_eq.symm.trans (test family countable thin))
abbrev EmptyInteriorTestExcludesNonemptyOpenThinUnions := @exercise_10_8_iii

theorem p304_l60 (sequence : ℕ → Set X) :
    ⋃₀ range (fun n => (sequence n ∪ closure (⋂ i, sequence i))ᶜ) =
      (closure (⋂ i, sequence i))ᶜ := by
  rw [sUnion_range]
  ext x
  constructor
  · intro member
    obtain ⟨n, outside⟩ := mem_iUnion.mp member
    exact fun inside => outside (.inr inside)
  intro outside
  have missing : ¬ ∀ i, x ∈ sequence i := fun all => outside (subset_closure (mem_iInter.mpr all))
  obtain ⟨n, absent⟩ := not_forall.mp missing
  exact mem_iUnion.mpr ⟨n, fun member => member.elim absent outside⟩
abbrev DeficitOfTheIntersectionIsAUnionOfRestrictedComplements := @p304_l60

theorem exercise_10_8_iv (test : noOpenUnionTest X) : BaireSpace X := by
  constructor
  intro sequence opened dense
  intro x
  by_contra missing
  have thin (n : ℕ) : IsNowhereDense (sequence n)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mpr (by simp [opened n, dense n])).2
  have noOpen := test (range (fun n => (sequence n ∪ closure (⋂ i, sequence i))ᶜ))
    (countable_range _) (by
    rintro _ ⟨n,rfl⟩
    exact (thin n).mono (fun y member inside => member (.inl inside)))
    (by rw [p304_l60 sequence]; exact ⟨x,missing⟩)
  rw [p304_l60 sequence] at noOpen
  exact noOpen isClosed_closure.isOpen_compl
abbrev NoNonemptyOpenThinUnionImpliesBaire := @exercise_10_8_iv

end OSearcoid.MetricSpaces.Chapter10
