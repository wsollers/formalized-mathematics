import Mathlib.Logic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Nth

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

def definition_2_1 (A B : Type*) := A → B
abbrev MappingBetweenSets := @definition_2_1

def function_range {A B : Type*} (f : A → B) : Set B := Set.range f
abbrev RangeOfMapping := @function_range

def definition_2_2_image {A B : Type*} (f : A → B) (E : Set A) : Set B := f '' E
abbrev ImageOfSet := @definition_2_2_image

def definition_2_2_onto {A B : Type*} (f : A → B) : Prop := Function.Surjective f
abbrev OntoMapping := @definition_2_2_onto

def definition_2_2_inverse_image {A B : Type*} (f : A → B) (E : Set B) : Set A := f ⁻¹' E
abbrev InverseImageOfSet := @definition_2_2_inverse_image

def definition_2_2_fiber {A B : Type*} (f : A → B) (y : B) : Set A := f ⁻¹' {y}
abbrev InverseImageOfPoint := @definition_2_2_fiber

def definition_2_2_one_to_one {A B : Type*} (f : A → B) : Prop := Function.Injective f
abbrev OneToOneMapping := @definition_2_2_one_to_one

theorem image_domain_is_range {A B : Type*} (f : A → B) :
    definition_2_2_image f Set.univ = function_range f := Set.image_univ
abbrev DomainImageEqualsRange := @image_domain_is_range

theorem range_subset_codomain {A B : Type*} (f : A → B) : function_range f ⊆ Set.univ := Set.subset_univ _
abbrev MappingRangeInsideCodomain := @range_subset_codomain

theorem onto_iff_range_eq_codomain {A B : Type*} (f : A → B) :
    definition_2_2_onto f ↔ function_range f = Set.univ := Set.range_eq_univ.symm
abbrev OntoExactlyWhenRangeIsCodomain := @onto_iff_range_eq_codomain

theorem one_to_one_iff_fibers_subsingleton {A B : Type*} (f : A → B) :
    definition_2_2_one_to_one f ↔ ∀ y, (definition_2_2_fiber f y).Subsingleton := by
  constructor
  · intro hf y x hx z hz; exact hf (hx.trans hz.symm)
  · intro h x z hxz; exact h (f z) hxz rfl
abbrev OneToOneExactlyWhenFibersHaveAtMostOneElement := @one_to_one_iff_fibers_subsingleton

theorem one_to_one_iff_distinct_images {A B : Type*} (f : A → B) :
    definition_2_2_one_to_one f ↔ ∀ x y, x ≠ y → f x ≠ f y := by
  constructor
  · exact fun hf _ _ h he => h (hf he)
  · intro h x y he; by_contra hn; exact h x y hn he
abbrev OneToOnePreservesDistinctness := @one_to_one_iff_distinct_images

def definition_2_3 (A B : Type*) : Prop := Nonempty (A ≃ B)
abbrev SetsHaveSameCardinality := @definition_2_3

theorem same_cardinality_iff_bijection (A B : Type*) :
    definition_2_3 A B ↔ ∃ f : A → B, Function.Bijective f := by
  constructor
  · rintro ⟨e⟩; exact ⟨e,e.bijective⟩
  · rintro ⟨f,hf⟩; exact ⟨Equiv.ofBijective f hf⟩
abbrev SameCardinalityExactlyWhenBijectionExists := @same_cardinality_iff_bijection

theorem cardinal_equivalence_reflexive (A : Type*) : definition_2_3 A A := ⟨Equiv.refl A⟩
abbrev CardinalEquivalenceReflexive := @cardinal_equivalence_reflexive

theorem cardinal_equivalence_symmetric {A B : Type*} : definition_2_3 A B → definition_2_3 B A := by
  rintro ⟨e⟩; exact ⟨e.symm⟩
abbrev CardinalEquivalenceSymmetric := @cardinal_equivalence_symmetric

theorem cardinal_equivalence_transitive {A B C : Type*} :
    definition_2_3 A B → definition_2_3 B C → definition_2_3 A C := by
  rintro ⟨e⟩ ⟨f⟩; exact ⟨e.trans f⟩
abbrev CardinalEquivalenceTransitive := @cardinal_equivalence_transitive

def equivalence_relation {A : Type*} (R : A → A → Prop) : Prop := Equivalence R
abbrev ReflexiveSymmetricTransitiveRelation := @equivalence_relation

def definition_2_4_finite (A : Type*) : Prop := Finite A
abbrev FiniteSet := @definition_2_4_finite

def definition_2_4_infinite (A : Type*) : Prop := ¬ definition_2_4_finite A
abbrev InfiniteSet := @definition_2_4_infinite

def definition_2_4_countable (A : Type*) : Prop := Nonempty (A ≃ ℕ+)
abbrev CountablyInfiniteSet := @definition_2_4_countable

def definition_2_4_uncountable (A : Type*) : Prop :=
  ¬definition_2_4_finite A ∧ ¬definition_2_4_countable A
abbrev UncountableSet := @definition_2_4_uncountable

def definition_2_4_at_most_countable (A : Type*) : Prop :=
  definition_2_4_finite A ∨ definition_2_4_countable A
abbrev AtMostCountableSet := @definition_2_4_at_most_countable

theorem finite_iff_equivalent_initial_segment (A : Type*) :
    definition_2_4_finite A ↔ ∃ n : ℕ, Nonempty (A ≃ Fin n) := finite_iff_exists_equiv_fin
abbrev FiniteExactlyWhenEquivalentToFiniteIndexSet := @finite_iff_equivalent_initial_segment

theorem helper_countable_iff (A : Type*) : definition_2_4_countable A ↔ Countable A ∧ Infinite A := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.injective.countable,Infinite.of_injective e.symm e.symm.injective⟩
  · rintro ⟨h1,h2⟩
    letI := h1; letI := h2
    exact nonempty_equiv_of_countable
abbrev RudinCountableMeansCountableAndInfinite := @helper_countable_iff

theorem helper_at_most_countable_iff (A : Type*) : definition_2_4_at_most_countable A ↔ Countable A := by
  constructor
  · rintro (h | h)
    · letI : Finite A := h; infer_instance
    · exact ((helper_countable_iff A).mp h).1
  · intro h; letI := h
    rcases finite_or_infinite A with hf | hi
    · exact Or.inl hf
    · exact Or.inr ((helper_countable_iff A).mpr ⟨h,hi⟩)
abbrev RudinAtMostCountableAgreesWithMathlib := @helper_at_most_countable_iff

theorem finite_cardinality_criterion (A B : Type*) [Fintype A] [Fintype B] :
    definition_2_3 A B ↔ Fintype.card A = Fintype.card B := Fintype.card_eq.symm
abbrev FiniteEquivalenceExactlyWhenCardinalitiesEqual := @finite_cardinality_criterion

def example_2_5_enumeration (n : ℕ+) : ℤ :=
  if (n : ℤ) % 2 = 0 then (n : ℤ)/2 else -((n : ℤ)-1)/2
abbrev ExplicitIntegerEnumeration := @example_2_5_enumeration

def helper_integer_enumeration_inverse (z : ℤ) : ℕ+ :=
  if h : 0 < z then ⟨(2*z).toNat,by omega⟩ else ⟨(1-2*z).toNat,by omega⟩
abbrev ExplicitIntegerEnumerationInverse := @helper_integer_enumeration_inverse

theorem example_2_5_enumeration_bijective : Function.Bijective example_2_5_enumeration := by
  have left : Function.LeftInverse helper_integer_enumeration_inverse example_2_5_enumeration := by
    rintro ⟨n,hn⟩
    apply Subtype.ext
    simp only [helper_integer_enumeration_inverse,example_2_5_enumeration,PNat.mk_coe]
    split_ifs <;> simp only [PNat.mk_coe] <;> omega
  have right : Function.RightInverse helper_integer_enumeration_inverse example_2_5_enumeration := by
    intro z
    simp only [helper_integer_enumeration_inverse,example_2_5_enumeration]
    split_ifs <;> simp_all only [PNat.mk_coe] <;> omega
  exact ⟨left.injective,right.surjective⟩
abbrev ExplicitIntegerEnumerationIsBijective := @example_2_5_enumeration_bijective

theorem example_2_5 : definition_2_4_countable ℤ :=
  ⟨(Equiv.ofBijective _ example_2_5_enumeration_bijective).symm⟩
abbrev IntegersAreCountablyInfinite := @example_2_5

theorem remark_2_6_finite (A : Type*) [Finite A] (s : Set A) (hs : s ⊂ Set.univ) :
    ¬ definition_2_3 A s := by
  rintro ⟨e⟩
  have hinj : Function.Injective (fun a : A => (e a).val) := Subtype.val_injective.comp e.injective
  have hsurj := Finite.surjective_of_injective hinj
  apply hs.ne
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨b,hb⟩ := hsurj a
  exact hb ▸ (e b).property
abbrev FiniteSetNotEquivalentToProperSubset := @remark_2_6_finite

theorem helper_infinite_self_embedding (A : Type*) [Infinite A] :
    ∃ f : A → A, Function.Injective f ∧ ¬Function.Surjective f := by
  classical
  let e := Infinite.natEmbedding A
  let f : A → A := fun a => if h : a ∈ Set.range e then e (Classical.choose h + 1) else a
  have hf : ∀ n, f (e n) = e (n+1) := by
    intro n
    have hn : e n ∈ Set.range e := ⟨n,rfl⟩
    have hc : Classical.choose hn = n := e.injective (Classical.choose_spec hn)
    simp only [f,dif_pos hn,hc]
  have hi : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ Set.range e
    · obtain ⟨n,rfl⟩ := ha
      rw [hf] at hab
      by_cases hb : b ∈ Set.range e
      · obtain ⟨m,rfl⟩ := hb
        rw [hf] at hab
        have hnm := e.injective hab
        congr 1; omega
      · rw [show f b=b by simp only [f,dif_neg hb]] at hab
        exact (hb ⟨n+1,hab⟩).elim
    · by_cases hb : b ∈ Set.range e
      · obtain ⟨m,rfl⟩ := hb
        rw [hf,show f a=a by simp only [f,dif_neg ha]] at hab
        exact (ha ⟨m+1,hab.symm⟩).elim
      · simpa only [f,dif_neg ha,dif_neg hb] using hab
  refine ⟨f,hi,?_⟩
  intro hsurj
  obtain ⟨a,ha⟩ := hsurj (e 0)
  by_cases hm : a ∈ Set.range e
  · obtain ⟨n,rfl⟩ := hm
    rw [hf] at ha
    have hh := e.injective ha
    omega
  · rw [show f a=a by simp only [f,dif_neg hm]] at ha
    exact hm ⟨0,ha.symm⟩
abbrev InfiniteSetAdmitsProperSelfEmbedding := @helper_infinite_self_embedding

theorem remark_2_6_infinite_iff (A : Type*) :
    definition_2_4_infinite A ↔ ∃ s : Set A, s ⊂ Set.univ ∧ definition_2_3 A s := by
  constructor
  · intro h
    haveI : Infinite A := not_finite_iff_infinite.mp h
    obtain ⟨f,hi,hs⟩ := helper_infinite_self_embedding A
    refine ⟨Set.range f,?_,⟨Equiv.ofInjective f hi⟩⟩
    exact (Set.ssubset_univ_iff).mpr (fun he => hs (Set.range_eq_univ.mp he))
  · rintro ⟨s,hs,he⟩ hf
    letI : Finite A := hf
    exact remark_2_6_finite A s hs he
abbrev InfiniteExactlyWhenEquivalentToProperSubset := @remark_2_6_infinite_iff

def definition_2_7 (A : Type*) := ℕ+ → A
abbrev SequenceInSet := @definition_2_7

theorem countable_has_distinct_enumeration (A : Type*) (h : definition_2_4_countable A) :
    ∃ x : definition_2_7 A, Function.Injective x ∧ Set.range x = Set.univ := by
  obtain ⟨e⟩ := h
  exact ⟨(fun n => e.symm n),e.symm.injective,e.symm.surjective.range_eq⟩
abbrev CountableSetIsRangeOfDistinctSequence := @countable_has_distinct_enumeration

def sequence_zero_based_equivalence (A : Type*) : (ℕ+ → A) ≃ (ℕ → A) :=
  Equiv.arrowCongr Equiv.pnatEquivNat (Equiv.refl A)
abbrev PositiveAndZeroBasedSequencesEquivalent := @sequence_zero_based_equivalence

theorem theorem_2_8 (A : Type*) (hA : definition_2_4_countable A) (E : Set A)
    (hE : E.Infinite) : definition_2_4_countable E := by
  haveI : Countable A := ((helper_countable_iff A).mp hA).1
  haveI : Infinite E := hE.to_subtype
  exact (helper_countable_iff E).mpr ⟨inferInstance,inferInstance⟩
abbrev InfiniteSubsetOfCountableSetIsCountable := @theorem_2_8

theorem theorem_2_8_index_construction (s : Set ℕ) (hs : s.Infinite) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Set.range n = s ∧
      (∀ m ∈ s, n 0 ≤ m) ∧ (∀ k m, m ∈ s → n k < m → n (k+1) ≤ m) := by
  letI : Infinite s := hs.to_subtype
  let e := Nat.Subtype.orderIsoOfNat (s := s)
  refine ⟨fun k => (e k).val,?_,?_,?_,?_⟩
  · exact e.strictMono
  · ext m
    constructor
    · rintro ⟨k,rfl⟩; exact (e k).property
    · intro hm; exact ⟨e.symm ⟨m,hm⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  · intro m hm
    have hh := e.monotone (Nat.zero_le (e.symm ⟨m,hm⟩))
    change (e 0).val ≤ (e (e.symm ⟨m,hm⟩)).val at hh
    simpa only [e.apply_symm_apply] using hh
  · intro k m hm hkm
    have hh : e k < (⟨m,hm⟩ : s) := hkm
    have hk : k < e.symm ⟨m,hm⟩ := by simpa using e.symm.strictMono hh
    have hh' := e.monotone (Nat.succ_le_of_lt hk)
    change (e (k+1)).val ≤ (e (e.symm ⟨m,hm⟩)).val at hh'
    simpa only [e.apply_symm_apply] using hh'
abbrev InfiniteIndexSetEnumeratedBySuccessiveLeastElements := @theorem_2_8_index_construction

theorem no_uncountable_subset_of_countable (A : Type*) (hA : definition_2_4_countable A)
    (E : Set A) : ¬definition_2_4_uncountable E := by
  haveI : Countable A := ((helper_countable_iff A).mp hA).1
  have hc := (helper_at_most_countable_iff E).mpr inferInstance
  rintro ⟨hf,hi⟩
  exact hc.elim hf hi
abbrev UncountableSetCannotBeSubsetOfCountableSet := @no_uncountable_subset_of_countable

def definition_2_4_initial_segment (n : ℕ) := {k : ℕ // 0 < k ∧ k ≤ n}
abbrev PositiveIntegerInitialSegment := @definition_2_4_initial_segment

def helper_initial_segment_equiv (n : ℕ) : Fin n ≃ definition_2_4_initial_segment n where
  toFun i := ⟨i.val+1,by omega⟩
  invFun k := ⟨k.val-1,by have := k.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv k := by apply Subtype.ext; have := k.property; dsimp; omega
abbrev ZeroBasedFiniteIndicesMatchSourceIndices := @helper_initial_segment_equiv

theorem sequence_terms_need_not_be_distinct {A : Type*} (a : A) :
    ∃ x : definition_2_7 A, x 1 = x 2 := ⟨fun _ => a,rfl⟩
abbrev SequencesMayRepeatTerms := @sequence_terms_need_not_be_distinct

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
