import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
namespace Copson.MetricSpaces.Chapter01

abbrev p008_l18 (X : Type*) := Set X
abbrev Family := p008_l18

abbrev p008_l21 {X : Type*} (members : Set X) := members.Finite
abbrev FiniteSet := @p008_l21

abbrev p008_l22 {X : Type*} (members : Set X) := members.Infinite
abbrev InfiniteSet := @p008_l22

theorem p008_l23 :
    let rationals := (fun q : ℚ => (q : ℝ)) '' Ioo (-1) 1
    rationals.Infinite ∧ rationals ⊆ Ioo (-1) 1 := by
  refine ⟨(Ioo_infinite (by norm_num : (-1 : ℚ) < 1)).image
    (Rat.cast_injective (α := ℝ)).injOn, ?_⟩
  rintro _ ⟨q, ⟨lower, upper⟩, rfl⟩
  change (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1
  constructor
  · simpa only [Rat.cast_neg, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr lower
  · simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr upper
abbrev BoundedInfiniteRationals := p008_l23

theorem p008_l24 {X : Type*} (members : Set X) :
    members = ∅ ↔ ∀ x, x ∉ members := by simp [Set.ext_iff]
abbrev EmptyMembership := @p008_l24

theorem p008_l26 :
    (Ioo (0 : ℤ) 10).Finite ∧ (Ioi (0 : ℤ)).Infinite ∧ Ioo (0 : ℤ) (-2) = ∅ :=
  ⟨finite_Ioo _ _, Ioi_infinite _, Ioo_eq_empty (by norm_num)⟩
abbrev PositiveIntegerExamples := p008_l26

theorem p008_l37 : ¬(Ioo (0 : ℝ) 1).Countable := by
  rw [Cardinal.Real.Ioo_countable_iff]
  norm_num
abbrev UncountableOpenUnitInterval := p008_l37

private def reorderedPositive (n : ℕ) :=
  if n % 3 = 2 then 2 * (n / 3 + 1) else 4 * (n / 3) + 2 * (n % 3) + 1

theorem p009_l08 :
    (fun n : ℕ => n + 1) ≠ reorderedPositive ∧
    range (fun n : ℕ => n + 1) = Ioi 0 ∧ range reorderedPositive = Ioi 0 ∧
    Function.Injective reorderedPositive := by
  refine ⟨fun equality => (by simpa [reorderedPositive] using congrFun equality 1), ?_, ?_, ?_⟩
  · ext n
    simp only [mem_range, mem_Ioi]
    constructor
    · rintro ⟨index, rfl⟩
      exact Nat.succ_pos _
    · intro positive
      exact ⟨n - 1, by omega⟩
  · ext value
    rw [mem_range, mem_Ioi]
    constructor
    · rintro ⟨index, rfl⟩
      unfold reorderedPositive
      split <;> omega
    · intro positive
      by_cases even : value % 2 = 0
      · refine ⟨3 * (value / 2 - 1) + 2, ?_⟩
        unfold reorderedPositive
        split <;> omega
      · refine ⟨3 * (value / 4) + (value % 4) / 2, ?_⟩
        unfold reorderedPositive
        split <;> omega
  · intro first second equality
    unfold reorderedPositive at equality
    split_ifs at equality <;> omega
abbrev DifferentOrdersSamePositiveIntegers := p009_l08

theorem p009_l14 {X : Type*} {A B : Set X} (first : ∀ x, x ∉ A) (second : ∀ x, x ∉ B) :
    A = B := ((p008_l24 A).mpr first).trans ((p008_l24 B).mpr second).symm
abbrev EmptySetUnique := @p009_l14

theorem p009_l16 {X : Type*} {members : Set X} (finite : members.Finite) :
    ∃ list : Finset X, ↑list = members := ⟨finite.toFinset, finite.coe_toFinset⟩
abbrev FiniteListing := @p009_l16

theorem p009_l17 : ({1, 3, 5, 7} : Set ℕ).ncard = 4 := by
  rw [ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp),
    ncard_insert_of_notMem (by simp), ncard_singleton]
abbrev FourOddNumbers := p009_l17

theorem p009_l18 : ({0} : Set ℕ) ≠ ∅ ∧ ({0} : Set ℕ).ncard = 1 := by simp
abbrev SingletonZero := p009_l18

theorem p009_l30 : {x : ℝ | x ^ 2 - 5 * x + 6 = 0} = {2, 3} := by
  ext x
  rw [mem_setOf_eq, show x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3) by ring]
  simp [mul_eq_zero, sub_eq_zero]
abbrev QuadraticRoots := p009_l30

theorem p009_l33 : {n : ℕ | n % 2 = 1 ∧ n < 8} = {1, 3, 5, 7} := by
  ext n
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  omega
abbrev OddNumbersBelowEight := p009_l33

theorem p009_l34 : {n : ℕ | n % 2 = 0 ∧ n % 2 = 1} = ∅ := by
  ext n
  simp only [mem_setOf_eq, notMem_empty, iff_false]
  omega
abbrev IncompatibleResidues := p009_l34

variable {X : Type*} (A B C : Set X)

-- The two inclusions go opposite ways because of Errata Copson-002.
theorem p010_l03 : A = B ↔ A ⊆ B ∧ B ⊆ A :=
  ⟨fun equal => ⟨equal.le, equal.ge⟩, fun inclusions => Subset.antisymm inclusions.1 inclusions.2⟩
abbrev MutualInclusion := @p010_l03

theorem p010_l05 : A ⊆ B ↔ ∀ x ∈ A, x ∈ B :=
  ⟨fun inclusion _ member => inclusion member, fun preserve _ member => preserve _ member⟩
abbrev InclusionCriterion := @p010_l05

theorem p010_l08_counterexample :
    let smaller : Set ℕ := ∅
    let larger : Set ℕ := {0}
    smaller ⊆ larger ∧ larger ⊇ smaller ∧ smaller ≠ larger := by simp
abbrev RepeatedInclusionInsufficient := p010_l08_counterexample

theorem p010_l09 : A ⊂ B ↔ A ⊆ B ∧ ∃ x ∈ B, x ∉ A := ssubset_iff_exists
abbrev StrictInclusionWitness := @p010_l09

theorem p010_l16 : (A ⊆ B → B ⊆ C → A ⊆ C) ∧
    (A ⊆ B → B ⊂ C → A ⊂ C) ∧ (A ⊂ B → B ⊆ C → A ⊂ C) ∧
    (A ⊂ B → B ⊂ C → A ⊂ C) :=
  ⟨fun first second => first.trans second, Set.ssubset_of_subset_of_ssubset,
   Set.ssubset_of_ssubset_of_subset, fun first second => lt_trans first second⟩
abbrev InclusionTransitivity := @p010_l16

theorem p010_l21 : ∅ ⊆ A := empty_subset A
abbrev EmptySubset := @p010_l21

theorem p010_l26 (x : X) : x ∈ Aᶜ ↔ x ∉ A := Iff.rfl
abbrev ComplementMembership := @p010_l26

theorem p010_l30 : (univ : Set X)ᶜ = ∅ ∧ (∅ : Set X)ᶜ = univ ∧ Aᶜᶜ = A := by simp
abbrev BasicComplementLaws := @p010_l30

theorem p010_l33_counterexample : (∅ : Set ℕ) ⊆ ∅ ∧ ¬(∅ : Set ℕ)ᶜ ⊂ ∅ᶜ := by simp
abbrev EqualSetsRefuteStrictReversal := p010_l33_counterexample

-- `⊆` instead of `⊂` because of Errata Copson-003.
theorem p010_l33_corrected : A ⊆ B ↔ Bᶜ ⊆ Aᶜ := by
  constructor
  · exact fun inclusion _ outside member => outside (inclusion member)
  · intro reversed x member
    by_contra outside
    exact reversed outside member
abbrev ComplementReversesInclusion := @p010_l33_corrected

theorem p011_l06 (family : Set (Set X)) (x : X) :
    (x ∈ ⋃₀ family ↔ ∃ member ∈ family, x ∈ member) ∧
    (x ∈ ⋂₀ family ↔ ∀ member ∈ family, x ∈ member) := ⟨mem_sUnion, mem_sInter⟩
abbrev FamilyMembership := @p011_l06

theorem p011_l12 : ∃ family : Set (Set ℝ), ¬family.Countable := by
  refine ⟨range (fun x : ℝ => ({x} : Set ℝ)), fun countable => not_countable_univ (α := ℝ) ?_⟩
  have injective : Function.Injective (fun x : ℝ => ({x} : Set ℝ)) := by
    intro x y equality
    simpa using equality
  simpa using countable.preimage injective
abbrev UncountableFamily := p011_l12

theorem p011_l14 (x : X) :
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) :=
  ⟨Iff.rfl, Iff.rfl⟩
abbrev BinaryMembership := @p011_l14

theorem p011_l18 : Disjoint A B ↔ A ∩ B = ∅ := disjoint_iff_inter_eq_empty
abbrev DisjointSets := @p011_l18

theorem p011_l20 : A ∩ Bᶜ = A \ B := rfl
abbrev RelativeComplement := @p011_l20

theorem p011_l24 : (A ∪ B) ∪ C = A ∪ (B ∪ C) := union_assoc _ _ _
abbrev UnionAssociation := @p011_l24

theorem p011_l33 {ι : Type*} (family : ι → Set X) (order : Equiv.Perm ι) :
    (⋃ i, family (order i)) = ⋃ i, family i := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, member⟩ => ⟨order i, member⟩, fun ⟨i, member⟩ =>
    ⟨order.symm i, by simpa using member⟩⟩
abbrev UnionReordering := @p011_l33

theorem p011_l35 {n : ℕ} (_positive : 0 < n) (family : Fin n → Set X) (x : X) :
    x ∈ ⋃ i, family i ↔ ∃ i, x ∈ family i := mem_iUnion
abbrev FiniteUnionMembership := @p011_l35

theorem p012_l05 : (A ∩ B) ∩ C = A ∩ (B ∩ C) := inter_assoc _ _ _
abbrev IntersectionAssociation := @p012_l05

theorem p012_l08 {n : ℕ} (_positive : 0 < n) (family : Fin n → Set X) (x : X) :
    x ∈ ⋂ i, family i ↔ ∀ i, x ∈ family i := mem_iInter
abbrev FiniteIntersectionMembership := @p012_l08

theorem p012_l11 : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ :=
  ⟨Set.compl_union A B, Set.compl_inter A B⟩
abbrev BinaryDeMorgan := @p012_l11

theorem p012_l24 {ι : Type*} (family : ι → Set X) (x : X) :
    (x ∈ ⋃ i, family i ↔ ∃ i, x ∈ family i) ∧
    (x ∈ ⋂ i, family i ↔ ∀ i, x ∈ family i) := ⟨mem_iUnion, mem_iInter⟩
abbrev IndexedMembership := @p012_l24

theorem p012_l33 {ι : Type*} (family : ι → Set X) :
    (⋃ i, family i)ᶜ = (⋂ i, (family i)ᶜ) ∧ (⋂ i, family i)ᶜ = ⋃ i, (family i)ᶜ :=
  ⟨compl_iUnion _, compl_iInter _⟩
abbrev IndexedDeMorgan := @p012_l33

theorem p013_l24 : A ∪ Aᶜ = univ ∧ A ∩ Aᶜ = ∅ := by simp
abbrev ComplementPairs := @p013_l24

theorem p013_l25 : A ∪ A = A ∧ A ∩ A = A := by simp
abbrev IdempotentPairs := @p013_l25

theorem p013_l26 : A ∪ ∅ = A ∧ A ∩ univ = A := by simp
abbrev IdentityPairs := @p013_l26

theorem p013_l27 : A ∩ ∅ = ∅ ∧ A ∪ univ = univ := by simp
abbrev AbsorbingPairs := @p013_l27

theorem p013_l28 : A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A := ⟨union_comm _ _, inter_comm _ _⟩
abbrev CommutativePairs := @p013_l28

theorem p013_l29_counterexample :
    let empty : Set ℕ := ∅
    let last : Set ℕ := {0}
    (empty ∩ empty) ∪ last ≠ empty ∩ (empty ∩ last) := by simp
abbrev MixedAssociativityFailure := p013_l29_counterexample

-- Both signs are `∩` because of Errata Copson-004.
theorem p013_l29_corrected : (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧
    (A ∩ B) ∩ C = A ∩ (B ∩ C) := ⟨p011_l24 A B C, p012_l05 A B C⟩
abbrev AssociativePairs := @p013_l29_corrected

theorem p013_l30 : A ⊆ A ∪ B ∧ A ∩ B ⊆ A := ⟨subset_union_left, inter_subset_left⟩
abbrev InclusionPairs := @p013_l30

theorem p013_l31 :
    (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) ∧
    (A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C) := by
  refine ⟨union_inter_distrib_right _ _ _, ?_⟩
  have dual := congrArg (fun s : Set X => sᶜ) (union_inter_distrib_right Aᶜ Bᶜ Cᶜ)
  simpa only [Set.compl_union, Set.compl_inter, compl_compl] using dual
abbrev DistributivePairs := @p013_l31

theorem p014_l02 : A = B ↔ Aᶜ = Bᶜ := by
  refine ⟨congrArg (fun s : Set X => sᶜ), fun dual => ?_⟩
  simpa using congrArg (fun s : Set X => sᶜ) dual
abbrev ComplementDuality := @p014_l02

theorem p014_l22_counterexample :
    let first : Set ℕ := univ
    let second : Set ℕ := ∅
    let last : Set ℕ := univ
    (first ∪ second)ᶜ ∪ lastᶜ ≠ (first ∩ last)ᶜ ∪ (second ∩ last)ᶜ := by
  simp [Set.empty_ne_univ]
abbrev ComplementedUnionMismatch := p014_l22_counterexample

-- `∩` between the complements because of Errata Copson-005.
theorem p014_l22_corrected :
    (A ∪ B)ᶜ ∪ Cᶜ = (A ∩ C)ᶜ ∩ (B ∩ C)ᶜ := by
  rw [(p012_l11 _ _).1, (p012_l11 A C).2, (p012_l11 B C).2]
  exact (p013_l31 Aᶜ Bᶜ Cᶜ).2
abbrev ComplementedDistribution := @p014_l22_corrected

end Copson.MetricSpaces.Chapter01
