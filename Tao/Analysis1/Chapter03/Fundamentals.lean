import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Tao.Analysis1.Chapter02.Peano

/-! §3.1. Extensional sets, objects, finite displays and inclusion. -/

namespace Tao.Analysis1.Chapter03

variable {α β : Type*}

abbrev definition_3_1_1 (α : Type*) := Set α

abbrev Collection := definition_3_1_1

theorem p051_l05 (x : α) (A : Set α) :
    (x ∈ A ↔ A x) ∧ (x ∉ A ↔ ¬ A x) ∧
    3 ∈ ({1,2,3,4,5} : Set ℕ) ∧ 7 ∉ ({1,2,3,4,5} : Set ℕ) := by
  exact ⟨Iff.rfl, Iff.rfl, by simp, by simp⟩

abbrev MembershipAndNegation := @p051_l05

theorem axiom_3_1 (A B : ZFSet.{0}) :
    (∃ x : ZFSet.{0}, x = A) ∧ (A ∈ B ∨ A ∉ B) :=
  ⟨⟨A, rfl⟩, Classical.em _⟩

abbrev SetsAsObjects := axiom_3_1

-- An impure, one-level illustration; the right argument must be a set tag.
def p051_l38 (x : ℕ) : ℕ ⊕ Set ℕ → Option Prop
  | .inl _ => none
  | .inr A => some (x ∈ A)

abbrev PartialMembership := p051_l38

theorem p052_l04 (x : ℕ) (A : Set ℕ) :
    p051_l38 3 (.inl 4) = none ∧
    (p051_l38 x (.inr A) = some True ∨ p051_l38 x (.inr A) = some False) := by
  by_cases h : x ∈ A <;> simp [p051_l38, h]

abbrev MembershipDefinedOnSets := p052_l04

theorem example_3_1_2 :
    let A : Set (ℕ ⊕ Set ℕ) := {.inl 3, .inr {3,4}, .inl 4}
    A.ncard = 3 ∧ Sum.inr ({3,4} : Set ℕ) ∈ A ∧ ({3,4} : Set ℕ).ncard = 2 ∧
      ∀ B : Set ℕ, (Sum.inl 3 : ℕ ⊕ Set ℕ) ≠ .inr B := by
  simp [Set.ncard_insert_of_notMem]

abbrev ThreeMixedObjects := example_3_1_2

theorem remark_3_1_3 :
    let z : ZFSet.{0} := ∅
    let s := fun x : ZFSet.{0} => insert x x
    s z = {z} ∧ s (s z) = {z, {z}} := by
  dsimp
  constructor
  · rfl
  · apply SetLike.ext
    intro x
    simp only [ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false, ZFSet.mem_singleton]
    exact or_comm

abbrev FirstPureNumerals := remark_3_1_3

theorem definition_3_1_4 (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  ⟨by rintro rfl x; exact Iff.rfl, Set.ext⟩

abbrev EqualityByMembership := @definition_3_1_4

theorem p052_l09 :
    ({3,8,5,2} : Set ℕ) = {2,3,5,8} ∧
    ({3,8,5,2} : Set ℕ) ≠ {3,8,5,2,1} ∧ ({3,8,5,2} : Set ℕ) ≠ {3,8,5} := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have : 1 ∈ ({3,8,5,2} : Set ℕ) := h.symm ▸ (by simp : 1 ∈ ({3,8,5,2,1} : Set ℕ))
    simp at this
  · have : 2 ∈ ({3,8,5} : Set ℕ) := h ▸ (by simp : 2 ∈ ({3,8,5,2} : Set ℕ))
    simp at this

abbrev ReorderAddOrRemove := p052_l09

theorem example_3_1_5 :
    ({1,2,3,4,5} : Set ℕ) = {3,4,2,1,5} ∧
    ({3,3,1,5,2,4,2} : Set ℕ) = {1,2,3,4,5} := by
  constructor <;> ext x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

abbrev IgnoreOrderAndRepetition := example_3_1_5

theorem exercise_3_1_1 (A B C : Set α) :
    (∀ x, x ∈ A ↔ x ∈ A) ∧
    ((∀ x, x ∈ A ↔ x ∈ B) → ∀ x, x ∈ B ↔ x ∈ A) ∧
    ((∀ x, x ∈ A ↔ x ∈ B) → (∀ x, x ∈ B ↔ x ∈ C) → ∀ x, x ∈ A ↔ x ∈ C) :=
  ⟨fun _ => Iff.rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

abbrev ExtensionalEquivalence := @exercise_3_1_1

theorem p052_l23 (x : α) (A B : Set α) (h : A = B) (F : Set α → β) :
    (x ∈ A → x ∈ B) ∧ F A = F B :=
  ⟨((definition_3_1_4 _ _).mp h x).mp, congrArg F h⟩

abbrev SubstituteEqualSets := @p052_l23

theorem p052_l31 :
    ¬ ∃ F : Set ℕ → ℕ, F {1,2,3,4,5} = 1 ∧ F {3,4,2,1,5} = 3 := by
  rintro ⟨F, h, k⟩
  rw [example_3_1_5.1, k] at h
  contradiction

abbrev NoFirstDisplayedElement := p052_l31

theorem p052_l32 :
    ¬ ∃ F : Set ℕ → ℕ, ∀ a b, F {a,b} = b := by
  rintro ⟨F, h⟩
  have e : ({1,2} : Set ℕ) = {2,1} := by ext; simp [or_comm]
  have k := h 1 2
  rw [e, h 2 1] at k
  contradiction

abbrev NoLastDisplayedElement := p052_l32

theorem axiom_3_2 (α : Type*) : ∃ A : Set α, ∀ x, x ∉ A :=
  ⟨∅, fun _ h => h⟩

abbrev EmptySetExists := axiom_3_2

theorem p053_l06 (A B : Set α) (h : ∀ x, x ∉ A) (k : ∀ x, x ∉ B) : A = B :=
  Set.ext fun x => iff_of_false (h x) (k x)

abbrev EmptySetUnique := @p053_l06

theorem lemma_3_1_6 (A : Set α) : A ≠ ∅ ↔ ∃ x, x ∈ A :=
  Set.nonempty_iff_ne_empty.symm

abbrev SingleChoice := @lemma_3_1_6

theorem remark_3_1_7 {ι : Type*} (A : ι → Set α) (h : ∀ i, A i ≠ ∅) :
    ∃ f : ι → α, ∀ i, f i ∈ A i := by
  have k := fun i => (lemma_3_1_6 _).mp (h i)
  exact ⟨fun i => Classical.choose (k i), fun i => Classical.choose_spec (k i)⟩

abbrev ArbitraryChoiceUsingChoice := @remark_3_1_7

theorem remark_3_1_8 (α : Type*) :
    (Sum.inl 0 : ℕ ⊕ Set α) ≠ .inr ∅ ∧ (∅ : Set α).ncard = 0 :=
  ⟨by simp, Set.ncard_empty α⟩

abbrev EmptyVersusZero := remark_3_1_8

theorem p053_l29 :
    ∃ M : Unit → Unit → Prop, (∃ e, ∀ x, ¬ M x e) ∧ ∀ a b : Unit, a = b :=
  ⟨fun _ _ => False, ⟨(), fun _ => id⟩, fun _ _ => Subsingleton.elim _ _⟩

abbrev OneObjectEmptyModel := p053_l29

theorem axiom_3_3 (a b : α) :
    (∃ A : Set α, ∀ y, y ∈ A ↔ y = a) ∧
    (∃ B : Set α, ∀ y, y ∈ B ↔ y = a ∨ y = b) :=
  ⟨⟨{a}, fun _ => Iff.rfl⟩, ⟨{a,b}, fun _ => Iff.rfl⟩⟩

abbrev SingletonsAndPairsExist := @axiom_3_3

theorem remark_3_1_9 (a b : α) :
    (∃! A : Set α, ∀ y, y ∈ A ↔ y = a) ∧
    (∃! A : Set α, ∀ y, y ∈ A ↔ y = a ∨ y = b) ∧
    ({a,b} : Set α) = {b,a} ∧ ({a,a} : Set α) = {a} := by
  refine ⟨⟨{a}, fun _ => Iff.rfl, fun _ h => Set.ext h⟩,
    ⟨{a,b}, fun _ => Iff.rfl, fun _ h => Set.ext h⟩, ?_, ?_⟩
  · exact Set.ext fun _ => or_comm
  · exact Set.ext fun _ => or_self_iff

abbrev UniqueSingletonAndUnorderedPair := @remark_3_1_9

theorem p054_l09 (M : α → α → Prop)
    (pair : ∀ a b, ∃ p, ∀ x, M x p ↔ x = a ∨ x = b) (a : α) :
    ∃ s, ∀ x, M x s ↔ x = a := by
  obtain ⟨p,h⟩ := pair a a
  exact ⟨p,fun x => (h x).trans or_self_iff⟩

abbrev SingletonFromPair := @p054_l09

theorem p054_l10 (M : α → α → Prop)
    (single : ∀ a, ∃ s, ∀ x, M x s ↔ x = a)
    (join : ∀ A B, ∃ u, ∀ x, M x u ↔ M x A ∨ M x B) (a b : α) :
    ∃ p, ∀ x, M x p ↔ x = a ∨ x = b := by
  obtain ⟨A,h⟩ := single a
  obtain ⟨B,k⟩ := single b
  obtain ⟨p,l⟩ := join A B
  exact ⟨p,fun x => (l x).trans (or_congr (h x) (k x))⟩

abbrev PairFromSingletonAndUnion := @p054_l10

-- Only transport of membership and the empty, singleton and pair rules.
theorem exercise_3_1_2 :
    let z : ZFSet.{0} := ∅
    let a : ZFSet.{0} := {z}
    let b : ZFSet.{0} := {a}
    let c : ZFSet.{0} := {z,a}
    z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  intro z a b c
  have za : z ∈ a := ZFSet.mem_singleton.mpr rfl
  have ab : a ∈ b := ZFSet.mem_singleton.mpr rfl
  have zc : z ∈ c := ZFSet.mem_pair.mpr (.inl rfl)
  have ac : a ∈ c := ZFSet.mem_pair.mpr (.inr rfl)
  have h : z ≠ a := fun e => ZFSet.notMem_empty z ((congrArg (z ∈ ·) e).mpr za)
  have k : z ∉ b := fun m => h (ZFSet.mem_singleton.mp m)
  exact ⟨h, fun e => ZFSet.notMem_empty a (show a ∈ z by rw [e]; exact ab),
    fun e => ZFSet.notMem_empty z (show z ∈ z from (congrArg (z ∈ ·) e).mpr zc),
    fun e => k ((congrArg (z ∈ ·) e).mp za),
    fun e => h (ZFSet.mem_singleton.mp ((congrArg (a ∈ ·) e).mpr ac)).symm,
    fun e => k ((congrArg (z ∈ ·) e).mpr zc)⟩

abbrev FourDistinctPureSets := exercise_3_1_2

theorem example_3_1_10 :
    ({∅} : ZFSet.{0}) ≠ ∅ ∧ ({{∅}} : ZFSet.{0}) ≠ {∅} ∧
    ({∅,{∅}} : ZFSet.{0}) ≠ {{∅}} ∧ ({∅,{∅}} : ZFSet.{0}) ≠ {∅} :=
  ⟨exercise_3_1_2.1.symm, exercise_3_1_2.2.2.2.1.symm,
   exercise_3_1_2.2.2.2.2.2.symm, exercise_3_1_2.2.2.2.2.1.symm⟩

abbrev NestedEmptySets := example_3_1_10

theorem p054_l21 (a b : α) :
    (∅ : Set α).ncard ≤ 2 ∧ ({a} : Set α).ncard ≤ 2 ∧ ({a,b} : Set α).ncard ≤ 2 := by
  by_cases h : a = b <;> simp [h, Set.ncard_insert_of_notMem]

abbrev PairSizeBound := @p054_l21

theorem axiom_3_4 (A B : Set α) : ∃ U : Set α, ∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B :=
  ⟨A ∪ B, fun _ => Iff.rfl⟩

abbrev BinaryUnionExists := @axiom_3_4

theorem example_3_1_11 : ({1,2} : Set ℕ) ∪ {2,3} = {1,2,3} := by
  ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

abbrev OverlappingPairs := example_3_1_11

theorem remark_3_1_12 (A A' B B' : Set α) (h : A = A') (k : B = B') :
    A ∪ B = A' ∪ B ∧ A ∪ B = A ∪ B' :=
  ⟨Set.ext fun x => or_congr ((definition_3_1_4 _ _).mp h x) Iff.rfl,
   Set.ext fun x => or_congr Iff.rfl ((definition_3_1_4 _ _).mp k x)⟩

abbrev SubstituteInUnion := @remark_3_1_12

theorem exercise_3_1_3 (a b : α) (A B : Set α) :
    ({a,b} : Set α) = {a} ∪ {b} ∧ A ∪ B = B ∪ A ∧
    A ∪ A = A ∧ A ∪ ∅ = A ∧ ∅ ∪ A = A :=
  ⟨rfl, Set.union_comm A B, Set.union_self A, Set.union_empty A, Set.empty_union A⟩

abbrev RemainingUnionLaws := @exercise_3_1_3

theorem lemma_3_1_13 (a b : α) (A B C : Set α) :
    ({a,b} : Set α) = {a} ∪ {b} ∧ A ∪ B = B ∪ A ∧
    (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧ A ∪ A = A ∧ A ∪ ∅ = A ∧ ∅ ∪ A = A := by
  obtain ⟨p, q, r⟩ := exercise_3_1_3 a b A B
  exact ⟨p, q, Set.ext fun _ => or_assoc, r⟩

abbrev UnionLaws := @lemma_3_1_13

theorem p055_l24 (A B C D : Set α) : ((A ∪ B) ∪ C) ∪ D = A ∪ (B ∪ (C ∪ D)) := by
  simp only [Set.union_assoc]

abbrev FourfoldUnion := @p055_l24

theorem remark_3_1_14 : ({2} : Set ℕ) ∪ {3} = {2,3} ∧ (2 : ℕ) + 3 = 5 := ⟨rfl, rfl⟩

abbrev UnionVersusAddition := remark_3_1_14

theorem p055_l33 (a b c d : α) :
    ({a,b,c} : Set α) = {a} ∪ {b} ∪ {c} ∧
    ({a,b,c,d} : Set α) = {a} ∪ {b} ∪ {c} ∪ {d} := by
  constructor <;> simp only [Set.union_assoc] <;> rfl

abbrev TriplesAndQuadruples := @p055_l33

theorem p055_l37 (P : Set α → Prop) (empty : P ∅) (single : ∀ x, P {x})
    (join : ∀ A B, P A → P B → P (A ∪ B)) (A : Set α) (h : A.Finite) : P A := by
  induction A, h using Set.Finite.induction_on with
  | empty => exact empty
  | @insert x A _ _ ih =>
    rw [← Set.singleton_union]
    exact join _ _ (single x) ih

abbrev FiniteDisplaysFromUnions := @p055_l37

theorem definition_3_1_15 (A B : Set α) :
    (A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B) ∧ (A ⊂ B ↔ A ⊆ B ∧ A ≠ B) :=
  ⟨Iff.rfl, Set.ssubset_iff_subset_ne⟩

abbrev InclusionAndStrictInclusion := @definition_3_1_15

theorem remark_3_1_16 {A B A' B' : Set α} (h : A = A') (k : B = B') :
    (A ⊆ B ↔ A' ⊆ B') ∧ (A ⊂ B ↔ A' ⊂ B') := by rw [h, k]; simp

abbrev SubstituteInInclusion := @remark_3_1_16

theorem example_3_1_17 (A : Set α) :
    ({1,2,4} : Set ℕ) ⊆ {1,2,3,4,5} ∧ ({1,2,4} : Set ℕ) ⊂ {1,2,3,4,5} ∧
    A ⊆ A ∧ ∅ ⊆ A := by
  have h : ({1,2,4} : Set ℕ) ⊆ {1,2,3,4,5} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    tauto
  exact ⟨h, (Set.ssubset_iff_of_subset h).mpr ⟨3, by simp, by simp⟩,
    fun _ hx => hx, Set.empty_subset A⟩

abbrev InclusionExamples := @example_3_1_17

theorem exercise_3_1_4 (A B C : Set α) :
    (A ⊆ B → B ⊆ A → A = B) ∧ (A ⊂ B → B ⊂ C → A ⊂ C) :=
  ⟨fun h k => Set.ext fun _ => ⟨fun m => h m, fun m => k m⟩,
    fun h k => ⟨fun _ m => k.1 (h.1 m), fun l => h.2 fun _ m => l (k.1 m)⟩⟩

abbrev AntisymmetryAndStrictTransitivity := @exercise_3_1_4

theorem proposition_3_1_18 (A B C : Set α) :
    (A ⊆ B → B ⊆ C → A ⊆ C) ∧ (A ⊆ B → B ⊆ A → A = B) ∧
    (A ⊂ B → B ⊂ C → A ⊂ C) :=
  ⟨fun h k _ m => k (h m), exercise_3_1_4 A B C⟩

abbrev InclusionOrder := @proposition_3_1_18

theorem remark_3_1_19 (A B : Set α) : A ⊆ B ↔ A ∪ B = B := Set.union_eq_right.symm

abbrev InclusionViaUnion := @remark_3_1_19

theorem remark_3_1_20 (m n : ℕ) (h : m ≠ n) :
    let E := Set.range (fun i : ℕ => 2*i)
    let O := Set.range (fun i : ℕ => 2*i+1)
    (m < n ∨ n < m) ∧ ¬ E ⊆ O ∧ ¬ O ⊆ E := by
  intro E O
  refine ⟨by omega, fun k => ?_, fun k => ?_⟩
  · obtain ⟨i, hi⟩ := k (show 0 ∈ E from ⟨0, rfl⟩)
    change 2*i+1 = 0 at hi
    omega
  · obtain ⟨i, hi⟩ := k (show 1 ∈ O from ⟨0, rfl⟩)
    change 2*i = 1 at hi
    omega

abbrev ParityIncomparable := remark_3_1_20

theorem remark_3_1_21 :
    let A : Set ℕ := {1,2,3}
    2 ∈ A ∧ ({2} : Set ℕ) ⊆ A ∧ Sum.inr ({2} : Set ℕ) ∉
      (Sum.inl : ℕ → ℕ ⊕ Set ℕ) '' A ∧ (Sum.inl 2 : ℕ ⊕ Set ℕ) ≠ .inr {2} := by
  simp

abbrev ElementVersusSingleton := remark_3_1_21

theorem p057_l22 :
    Infinite ℕ ∧ (∀ n : ℕ, Finite (Fin n)) ∧
    ∃ T : Fin 4 → Type, T 0 = ℕ ∧ T 1 = ℤ ∧ T 2 = ℚ ∧ T 3 = ℝ ∧
      Fintype.card (Fin 4) = 4 ∧ ∀ i, Infinite (T i) := by
  refine ⟨inferInstance, fun _ => inferInstance,
    fun i => if i = 0 then ℕ else if i = 1 then ℤ else if i = 2 then ℚ else ℝ,
    rfl, rfl, rfl, rfl, Fintype.card_fin _, ?_⟩
  intro i
  dsimp
  split_ifs <;> infer_instance

abbrev SizesOfContainersAndMembers := p057_l22

end Tao.Analysis1.Chapter03
