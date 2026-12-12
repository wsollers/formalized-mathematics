import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Countability
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

def definition_2_9_family (I X : Type*) := I → Set X
abbrev IndexedFamilyOfSets := @definition_2_9_family

def definition_2_9_union {I X : Type*} (E : I → Set X) : Set X := ⋃ i, E i
abbrev UnionOfFamily := @definition_2_9_union

def definition_2_9_intersection {I X : Type*} (E : I → Set X) : Set X := ⋂ i, E i
abbrev IntersectionOfFamily := @definition_2_9_intersection

theorem union_membership {I X : Type*} (E : I → Set X) (x : X) :
    x ∈ definition_2_9_union E ↔ ∃ i, x ∈ E i := Set.mem_iUnion
abbrev MembershipInUnionOfFamily := @union_membership

theorem intersection_membership {I X : Type*} (E : I → Set X) (x : X) :
    x ∈ definition_2_9_intersection E ↔ ∀ i, x ∈ E i := Set.mem_iInter
abbrev MembershipInIntersectionOfFamily := @intersection_membership

def definition_2_9_intersect {X : Type*} (A B : Set X) : Prop := (A ∩ B).Nonempty
abbrev SetsIntersect := @definition_2_9_intersect

def definition_2_9_disjoint {X : Type*} (A B : Set X) : Prop := A ∩ B = ∅
abbrev SetsAreDisjoint := @definition_2_9_disjoint

theorem example_2_10a :
    ({1,2,3} : Set ℕ) ∪ {2,3,4} = {1,2,3,4} ∧ ({1,2,3} : Set ℕ) ∩ {2,3,4} = {2,3} := by
  constructor <;> ext n <;> simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> omega
abbrev FiniteSetUnionAndIntersectionExample := @example_2_10a

def example_2_10b_index := Set.Ioc (0 : ℝ) 1
abbrev PositiveUnitIntervalIndexSet := @example_2_10b_index

def example_2_10b_family (x : example_2_10b_index) : Set ℝ := Set.Ioo 0 x.val
abbrev IncreasingOpenInitialIntervals := @example_2_10b_family

theorem example_2_10b_nested (x z : example_2_10b_index) :
    example_2_10b_family x ⊆ example_2_10b_family z ↔ x.val ≤ z.val := by
  constructor
  · intro h
    by_contra hn
    have hz : z.val ∈ example_2_10b_family x := ⟨z.property.1,lt_of_not_ge hn⟩
    exact (lt_irrefl z.val) (h hz).2
  · intro h y hy; exact ⟨hy.1,hy.2.trans_le h⟩
abbrev InitialIntervalsNestedExactlyByEndpoints := @example_2_10b_nested

theorem example_2_10b_union : (⋃ x, example_2_10b_family x) = Set.Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · intro hy; obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
    exact ⟨hx.1,hx.2.trans_le x.property.2⟩
  · intro hy; exact Set.mem_iUnion.mpr ⟨⟨1,by constructor <;> norm_num⟩,hy⟩
abbrev UnionOfInitialIntervalsIsUnitOpenInterval := @example_2_10b_union

theorem example_2_10b_intersection : (⋂ x, example_2_10b_family x) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := Set.mem_iInter.mp hy
  have hy01 : 0 < y ∧ y < 1 := h ⟨1,by constructor <;> norm_num⟩
  have hx : (y/2 : ℝ) ∈ example_2_10b_index := ⟨by linarith,by linarith⟩
  have hh := (h ⟨y/2,hx⟩).2
  dsimp at hh; linarith
abbrev IntersectionOfPositiveInitialIntervalsIsEmpty := @example_2_10b_intersection

theorem remark_2_11_comm {X : Type*} (A B : Set X) : A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A :=
  ⟨Set.union_comm _ _,Set.inter_comm _ _⟩
abbrev UnionAndIntersectionCommutative := @remark_2_11_comm

theorem remark_2_11_assoc {X : Type*} (A B C : Set X) :
    (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧ (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  ⟨Set.union_assoc _ _ _,Set.inter_assoc _ _ _⟩
abbrev UnionAndIntersectionAssociative := @remark_2_11_assoc

theorem remark_2_11_distrib {X : Type*} (A B C : Set X) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Set.inter_union_distrib_left _ _ _
abbrev IntersectionDistributesOverUnion := @remark_2_11_distrib

theorem remark_2_11_inclusions {X : Type*} (A B : Set X) : A ⊆ A ∪ B ∧ A ∩ B ⊆ A :=
  ⟨Set.subset_union_left,Set.inter_subset_left⟩
abbrev ElementaryUnionAndIntersectionInclusions := @remark_2_11_inclusions

theorem remark_2_11_empty {X : Type*} (A : Set X) : A ∪ ∅ = A ∧ A ∩ ∅ = ∅ :=
  ⟨Set.union_empty _,Set.inter_empty _⟩
abbrev UnionAndIntersectionWithEmptySet := @remark_2_11_empty

theorem remark_2_11_nested {X : Type*} (A B : Set X) (h : A ⊆ B) : A ∪ B = B ∧ A ∩ B = A :=
  ⟨Set.union_eq_right.mpr h,Set.inter_eq_left.mpr h⟩
abbrev UnionAndIntersectionOfNestedSets := @remark_2_11_nested

theorem theorem_2_12 {X : Type*} (E : ℕ+ → Set X) (hE : ∀ n, definition_2_4_countable (E n)) :
    definition_2_4_countable (⋃ n, E n) := by
  have hcount : ∀ n, (E n).Countable := fun n => ((helper_countable_iff _).mp (hE n)).1
  have hc : (⋃ n, E n).Countable := Set.countable_iUnion hcount
  have hi : (⋃ n, E n).Infinite :=
    (Set.infinite_coe_iff.mp ((helper_countable_iff _).mp (hE 1)).2).mono (Set.subset_iUnion E 1)
  exact (helper_countable_iff _).mpr ⟨hc,hi.to_subtype⟩
abbrev CountableUnionOfCountablyInfiniteSets := @theorem_2_12

theorem corollary_2_12 {I X : Type*} (hI : definition_2_4_at_most_countable I)
    (B : I → Set X) (hB : ∀ i, definition_2_4_at_most_countable (B i)) :
    definition_2_4_at_most_countable (⋃ i, B i) := by
  haveI : Countable I := (helper_at_most_countable_iff I).mp hI
  apply (helper_at_most_countable_iff _).mpr
  exact Set.countable_iUnion (fun i => (helper_at_most_countable_iff _).mp (hB i))
abbrev AtMostCountableUnionOfAtMostCountableSets := @corollary_2_12

theorem theorem_2_13 (A : Type*) (hA : definition_2_4_countable A) {n : ℕ} (hn : 0 < n) :
    definition_2_4_countable (Fin n → A) := by
  obtain ⟨hc,hi⟩ := (helper_countable_iff A).mp hA
  letI := hc; letI := hi
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact (helper_countable_iff _).mpr ⟨inferInstance,inferInstance⟩
abbrev PositiveFiniteTuplesOverCountableSetAreCountable := @theorem_2_13

theorem corollary_2_13 : definition_2_4_countable ℚ :=
  (helper_countable_iff ℚ).mpr ⟨inferInstance,inferInstance⟩
abbrev RationalsAreCountablyInfinite := @corollary_2_13

theorem algebraic_numbers_countable : definition_2_4_countable {z : ℂ // IsAlgebraic ℚ z} :=
  (helper_countable_iff _).mpr ⟨Algebraic.countable ℚ ℂ,(Algebraic.infinite_of_charZero ℚ ℂ).to_subtype⟩
abbrev AlgebraicComplexNumbersAreCountablyInfinite := @algebraic_numbers_countable

def theorem_2_14_diagonal (s : ℕ → ℕ → Bool) : ℕ → Bool := fun n => !(s n n)
abbrev BinarySequenceDiagonalComplement := @theorem_2_14_diagonal

theorem theorem_2_14_not_in_range (s : ℕ → ℕ → Bool) : theorem_2_14_diagonal s ∉ Set.range s := by
  rintro ⟨n,hn⟩
  have h := congrFun hn n
  change s n n = !(s n n) at h
  cases he : s n n <;> simp [he] at h
abbrev DiagonalSequenceEscapesEveryListedSequence := @theorem_2_14_not_in_range

theorem theorem_2_14 : definition_2_4_uncountable (ℕ → Bool) := by
  have hc : ¬Countable (ℕ → Bool) := by
    intro h; letI := h
    obtain ⟨s,hs⟩ := exists_surjective_nat (ℕ → Bool)
    exact theorem_2_14_not_in_range s (hs (theorem_2_14_diagonal s))
  constructor
  · intro hf; apply hc; letI : Finite (ℕ → Bool) := hf; infer_instance
  · intro hi; exact hc ((helper_countable_iff _).mp hi).1
abbrev BinarySequencesAreUncountable := @theorem_2_14

theorem real_numbers_uncountable : definition_2_4_uncountable ℝ := by
  have hc : ¬Countable ℝ := not_countable
  constructor
  · intro hf; apply hc; letI : Finite ℝ := hf; infer_instance
  · intro hi; exact hc ((helper_countable_iff _).mp hi).1
abbrev RealNumbersAreUncountable := @real_numbers_uncountable

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
