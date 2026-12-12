import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.SequenceLimits
import Mathlib.Topology.Instances.Irrational

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

theorem exercise_2_1 {X : Type*} (E : Set X) : ∅ ⊆ E := Set.empty_subset E
abbrev EmptySetIsSubsetOfEverySet := @exercise_2_1

def exercise_2_2_algebraic (z : ℂ) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval z p = 0
abbrev IntegerPolynomialAlgebraicComplexNumber := @exercise_2_2_algebraic

theorem exercise_2_2 : definition_2_4_countable {z : ℂ // exercise_2_2_algebraic z} :=
  (helper_countable_iff _).mpr ⟨Algebraic.countable ℤ ℂ,
    (Algebraic.infinite_of_charZero ℤ ℂ).to_subtype⟩
abbrev IntegerPolynomialAlgebraicNumbersAreCountable := @exercise_2_2

theorem exercise_2_3 : ∃ x : ℝ, ¬ IsAlgebraic ℤ x := by
  by_contra! h
  have he : {x : ℝ | IsAlgebraic ℤ x} = Set.univ := Set.eq_univ_of_forall h
  have hc := Algebraic.countable ℤ ℝ
  rw [he] at hc
  exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hc)
abbrev NonalgebraicRealNumbersExist := @exercise_2_3

theorem exercise_2_4 : definition_2_4_uncountable {x : ℝ // Irrational x} := by
  apply (helper_uncountable_iff _).mpr
  intro hi
  have h : (Set.range (fun q : ℚ => (q:ℝ)) ∪ {x | Irrational x}).Countable :=
    (Set.countable_range _).union hi
  have he : Set.range (fun q : ℚ => (q:ℝ)) ∪ {x | Irrational x} = Set.univ := by
    exact Set.union_compl_self _
  rw [he] at h
  exact not_countable (α := ℝ) (Set.countable_univ_iff.mp h)
abbrev IrrationalRealNumbersAreUncountable := @exercise_2_4

def exercise_2_5_set : Set ℝ :=
  Set.range (fun n : ℕ => (0:ℝ)+1/((n:ℝ)+1)) ∪
  Set.range (fun n : ℕ => (1:ℝ)+1/((n:ℝ)+1)) ∪
  Set.range (fun n : ℕ => (2:ℝ)+1/((n:ℝ)+1))
abbrev ThreeTranslatedReciprocalSequences := @exercise_2_5_set

theorem exercise_2_5 : definition_2_18i exercise_2_5_set ∧
    definition_2_26_derived exercise_2_5_set = ({0,1,2} : Set ℝ) := by
  constructor
  · rw [helper_bounded_iff]
    have hb (a : ℝ) : Bornology.IsBounded (Set.range (fun n : ℕ => a+1/((n:ℝ)+1))) :=
      (helper_translated_reciprocal_tendsto a).isCompact_insert_range.isBounded.subset (Set.subset_insert _ _)
    exact ((hb 0).union (hb 1)).union (hb 2)
  · simp only [exercise_2_5_set,helper_derived_set_eq,derivedSet_union]
    simp only [← helper_derived_set_eq,helper_translated_reciprocal_derived]
    ext x; simp [or_comm,or_left_comm,or_assoc]
abbrev BoundedRealSetWithExactlyThreeLimitPoints := @exercise_2_5

theorem exercise_2_6a {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18d (definition_2_26_derived E) := by
  rw [helper_closed_iff,helper_derived_set_eq]
  exact isClosed_derivedSet E
abbrev DerivedSetIsClosed := @exercise_2_6a

theorem exercise_2_6b {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_26_derived (definition_2_26 E) = definition_2_26_derived E := by
  simp only [helper_derived_set_eq,helper_closure_iff,derivedSet_closure]
abbrev SetAndClosureHaveSameLimitPoints := @exercise_2_6b

theorem exercise_2_6c : ∃ E : Set ℝ,
    definition_2_26_derived (definition_2_26_derived E) ≠ definition_2_26_derived E := by
  refine ⟨Set.range (fun n : ℕ => (0:ℝ)+1/((n:ℝ)+1)),?_⟩
  rw [helper_translated_reciprocal_derived]
  intro he
  have hp : (0:ℝ) ∈ definition_2_26_derived ({0}:Set ℝ) := by
    rw [he]; exact Set.mem_singleton 0
  exact corollary_2_20 ({0}:Set ℝ) (Set.finite_singleton 0) 0 hp
abbrev SetAndDerivedSetCanHaveDifferentLimitPoints := @exercise_2_6c

theorem exercise_2_7a {X : Type*} [MetricSpace X] (A : ℕ → Set X) (n : ℕ) :
    definition_2_26 (⋃ i < n, A i) = ⋃ i < n, definition_2_26 (A i) := by
  simp only [helper_closure_iff,closure_iUnion₂_lt_nat]
abbrev ClosureCommutesWithFiniteInitialUnions := @exercise_2_7a

theorem exercise_2_7b {X : Type*} [MetricSpace X] (A : ℕ → Set X) :
    (⋃ i, definition_2_26 (A i)) ⊆ definition_2_26 (⋃ i, A i) := by
  simp only [helper_closure_iff]
  exact Set.iUnion_subset fun i => closure_mono (Set.subset_iUnion A i)
abbrev UnionOfClosuresLiesInClosureOfUnion := @exercise_2_7b

theorem exercise_2_7c : ∃ A : ℕ → Set ℝ,
    (⋃ i, definition_2_26 (A i)) ⊂ definition_2_26 (⋃ i, A i) := by
  let f : ℕ → ℝ := fun n => 0+1/((n:ℝ)+1)
  let A : ℕ → Set ℝ := fun n => {f n}
  have he : (⋃ i, A i) = Set.range f := by ext x; simp [A]
  have hzero : 0 ∈ definition_2_26 (⋃ i, A i) := by
    rw [he]
    exact Or.inr (show 0 ∈ definition_2_26_derived (Set.range f) by
      rw [show definition_2_26_derived (Set.range f) = {0} from helper_translated_reciprocal_derived 0]
      exact Set.mem_singleton 0)
  refine ⟨A,Set.ssubset_iff_subset_ne.mpr ⟨exercise_2_7b A,?_⟩⟩
  intro h
  rw [← h] at hzero
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hzero
  simp only [A,helper_closure_iff,isClosed_singleton.closure_eq,Set.mem_singleton_iff] at hi
  have hp : (0:ℝ) < f i := by dsimp [f]; positivity
  linarith
abbrev ClosureOfCountableUnionCanStrictlyContainUnionOfClosures := @exercise_2_7c

theorem exercise_2_8_open (E : Set ℂ) (hE : definition_2_18f E) :
    ∀ p ∈ E, definition_2_18b E p := by
  intro p hp
  exact (helper_limit_point_iff E p).mpr (((helper_open_iff E).mp hE).preperfect p hp)
abbrev EveryPointOfOpenPlaneSetIsLimitPoint := @exercise_2_8_open

theorem exercise_2_8_closed : definition_2_18d ({0}:Set ℂ) ∧
    (0:ℂ) ∈ ({0}:Set ℂ) ∧ ¬ definition_2_18b ({0}:Set ℂ) 0 :=
  ⟨(helper_closed_iff _).mpr isClosed_singleton,Set.mem_singleton 0,
    corollary_2_20 _ (Set.finite_singleton 0) 0⟩
abbrev ClosedPlaneSetsMayHaveIsolatedPoints := @exercise_2_8_closed

def exercise_2_9_interior {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {p | definition_2_18e E p}
abbrev InteriorAsSetOfInteriorPoints := @exercise_2_9_interior

theorem helper_source_interior_eq {X : Type*} [MetricSpace X] (E : Set X) :
    exercise_2_9_interior E = interior E := by ext p; exact helper_interior_iff E p
abbrev SourceInteriorSetAgreesWithMathlib := @helper_source_interior_eq

theorem exercise_2_9a {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18f (exercise_2_9_interior E) := by
  rw [helper_open_iff,helper_source_interior_eq]; exact isOpen_interior
abbrev InteriorIsAlwaysOpen := @exercise_2_9a

theorem exercise_2_9b {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18f E ↔ exercise_2_9_interior E = E := by
  rw [helper_open_iff,helper_source_interior_eq,interior_eq_iff_isOpen]
abbrev OpenExactlyWhenEqualToInterior := @exercise_2_9b

theorem exercise_2_9c {X : Type*} [MetricSpace X] (G E : Set X)
    (hGE : G ⊆ E) (hG : definition_2_18f G) : G ⊆ exercise_2_9_interior E := by
  rw [helper_source_interior_eq]
  exact interior_maximal hGE ((helper_open_iff G).mp hG)
abbrev EveryOpenSubsetLiesInInterior := @exercise_2_9c

theorem exercise_2_9d {X : Type*} [MetricSpace X] (E : Set X) :
    (exercise_2_9_interior E)ᶜ = definition_2_26 Eᶜ := by
  simp only [helper_source_interior_eq,helper_closure_iff,closure_compl]
abbrev ComplementOfInteriorIsClosureOfComplement := @exercise_2_9d

theorem exercise_2_9e : ∃ E : Set ℝ,
    exercise_2_9_interior E ≠ exercise_2_9_interior (definition_2_26 E) := by
  refine ⟨Set.range (fun q : ℚ => (q:ℝ)),?_⟩
  have hi : interior (Set.range (fun q : ℚ => (q:ℝ))) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr dense_irrational
  have hc : closure (Set.range (fun q : ℚ => (q:ℝ))) = Set.univ := Rat.denseRange_cast.closure_eq
  simp only [helper_source_interior_eq,helper_closure_iff,hi,hc,interior_univ]
  exact Set.empty_ne_univ
abbrev SetAndClosureCanHaveDifferentInteriors := @exercise_2_9e

theorem exercise_2_9f : ∃ E : Set ℝ,
    definition_2_26 E ≠ definition_2_26 (exercise_2_9_interior E) := by
  refine ⟨{0},?_⟩
  simp only [helper_closure_iff,helper_source_interior_eq,isClosed_singleton.closure_eq,
    interior_singleton,closure_empty]
  exact Set.singleton_ne_empty 0
abbrev SetAndInteriorCanHaveDifferentClosures := @exercise_2_9f

theorem exercise_2_6 {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18d (definition_2_26_derived E) ∧
    definition_2_26_derived (definition_2_26 E) = definition_2_26_derived E ∧
    ∃ F : Set ℝ, definition_2_26_derived (definition_2_26_derived F) ≠ definition_2_26_derived F :=
  ⟨exercise_2_6a E,exercise_2_6b E,exercise_2_6c⟩
abbrev DerivedSetsAndClosureHaveTheSameLimitPoints := @exercise_2_6

theorem exercise_2_7 {X : Type*} [MetricSpace X] (A : ℕ → Set X) :
    (∀ n, definition_2_26 (⋃ i < n, A i) = ⋃ i < n, definition_2_26 (A i)) ∧
    (⋃ i, definition_2_26 (A i)) ⊆ definition_2_26 (⋃ i, A i) ∧
    ∃ B : ℕ → Set ℝ, (⋃ i, definition_2_26 (B i)) ⊂ definition_2_26 (⋃ i, B i) :=
  ⟨exercise_2_7a A,exercise_2_7b A,exercise_2_7c⟩
abbrev ClosuresOfFiniteAndInfiniteUnions := @exercise_2_7

theorem exercise_2_8 :
    (∀ E : Set ℂ, definition_2_18f E → ∀ p ∈ E, definition_2_18b E p) ∧
    definition_2_18d ({0}:Set ℂ) ∧ (0:ℂ) ∈ ({0}:Set ℂ) ∧ ¬ definition_2_18b ({0}:Set ℂ) 0 :=
  ⟨exercise_2_8_open,exercise_2_8_closed⟩
abbrev OpenAndClosedPlaneSetsAndLimitPoints := @exercise_2_8

theorem exercise_2_9 {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18f (exercise_2_9_interior E) ∧
    (definition_2_18f E ↔ exercise_2_9_interior E = E) ∧
    (∀ G ⊆ E, definition_2_18f G → G ⊆ exercise_2_9_interior E) ∧
    (exercise_2_9_interior E)ᶜ = definition_2_26 Eᶜ ∧
    (∃ F : Set ℝ, exercise_2_9_interior F ≠ exercise_2_9_interior (definition_2_26 F)) ∧
    (∃ F : Set ℝ, definition_2_26 F ≠ definition_2_26 (exercise_2_9_interior F)) :=
  ⟨exercise_2_9a E,exercise_2_9b E,fun G hGE hG => exercise_2_9c G E hGE hG,
    exercise_2_9d E,exercise_2_9e,exercise_2_9f⟩
abbrev InteriorPropertiesAndCounterexamples := @exercise_2_9

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

