import Halmos.NaiveSetTheory.Section14.Examples
import Mathlib.SetTheory.ZFC.Class

/-! Choice as ordinary propositions about Mathlib sets and functions. -/
namespace Halmos.NaiveSetTheory.Section15
universe u v
variable {α : Type u} {ι : Type v}

theorem prose_candidate_P067L007 (E : Set α) : E ≠ ∅ ↔ ∃ x, x ∈ E := Set.nonempty_iff_ne_empty.symm
abbrev NonemptyIffHasMember := @prose_candidate_P067L007
theorem theorem_P067L015 (n : ℕ) (A : Fin n → Set α) :
    Set.pi Set.univ A = ∅ ↔ ∃ i, A i = ∅ := Set.univ_pi_eq_empty_iff
abbrev FiniteProductEmptyIffFactorEmpty := @theorem_P067L015
theorem theorem_P067L017 (A : Fin 0 → Set α) :
    Set.pi Set.univ A = {fun i => Fin.elim0 i} := by
  ext f
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_singleton_iff]
  constructor
  · intro _; funext i; exact Fin.elim0 i
  · intro _ i; exact Fin.elim0 i
abbrev EmptyIndexedProduct := @theorem_P067L017

theorem axiom_P067L020 (C : ZFSet.{u}) (_hne : C ≠ ∅) (hC : ∅ ∉ C) :
    ∃ f : ZFSet.{u}, ZFSet.IsFunc C (ZFSet.sUnion C) f ∧
      ∀ A ∈ C, ∃ x ∈ A, ZFSet.pair A x ∈ f := by
  refine ⟨ZFSet.choice C, ZFSet.choice_isFunc C hC, ?_⟩
  intro A hA
  refine ⟨Classical.epsilon fun x : ZFSet.{u} => x ∈ A, ZFSet.choice_mem_aux C hC A hA, ?_⟩
  unfold ZFSet.choice
  letI : ZFSet.Definable₁ (fun y : ZFSet.{u} => Classical.epsilon fun z => z ∈ y) :=
    Classical.allZFSetDefinable _
  exact ZFSet.mem_map.mpr ⟨A,hA,rfl⟩
abbrev Choice := @axiom_P067L020
theorem prose_candidate_P067L022 [Nonempty ι] (A : ι → Set α) (h : ∀ i, (A i).Nonempty) :
    ∃ f : ι → α, ∀ i, f i ∈ A i := ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
abbrev ChoiceAsIndexedSelection := @prose_candidate_P067L022
theorem prose_candidate_P068L010 (C : Set (Set α)) (h : ∀ A ∈ C, A.Nonempty) :
    ∃ f : C → α, ∀ A, f A ∈ A.val :=
  ⟨fun A => (h A.val A.property).choose, fun A => (h A.val A.property).choose_spec⟩
abbrev ChoiceForCollection := @prose_candidate_P068L010
abbrev prose_candidate_P068L018 (X : Set α) (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) :=
  ∀ A, f A ∈ A.val
abbrev ChoiceFunction := @prose_candidate_P068L018
theorem prose_candidate_P068L013 (X : Set α) :
    ∃ f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α, ChoiceFunction X f :=
  ⟨fun A => A.property.2.choose, fun A => A.property.2.choose_spec⟩
abbrev ChoiceFunctionExists := @prose_candidate_P068L013
theorem theorem_P068L019 (C : Set (Set α)) (hC : C.Finite) (h : ∀ A ∈ C, A.Nonempty) :
    ∃ f : C → α, ∀ A, f A ∈ A.val := by
  classical
  revert h
  induction C, hC using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨fun A => False.elim A.property, fun A => False.elim A.property⟩
  | @insert A C hn hC ih =>
    intro h
    obtain ⟨a,ha⟩ := h A (Set.mem_insert A C)
    obtain ⟨f,hf⟩ := ih (fun B hB => h B (Set.mem_insert_of_mem A hB))
    let g : {B : Set α // B ∈ insert A C} → α := fun B =>
      if he : B.val = A then a else f ⟨B.val,(Set.mem_insert_iff.mp B.property).resolve_left he⟩
    refine ⟨g,fun B => ?_⟩
    dsimp [g]
    split_ifs with he
    · exact he.symm ▸ ha
    · exact hf ⟨B.val,(Set.mem_insert_iff.mp B.property).resolve_left he⟩
abbrev FiniteCollectionChoiceWithoutChoiceAxiom := @theorem_P068L019

theorem theorem_P068L025 :
    (∀ (ι α : Type u) (A : ι → Set α), (∀ i, (A i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ A i) ↔
    (∀ (α : Type u) (C : Set (Set α)), (∀ A ∈ C, A.Nonempty) → ∃ f : C → α, ∀ A, f A ∈ A.val) := by
  constructor
  · intro h α C hC
    exact h C α Subtype.val (fun A => hC A.val A.property)
  · intro h ι α A hA
    obtain ⟨f,hf⟩ := h α (Set.range A) (by rintro _ ⟨i,rfl⟩; exact hA i)
    exact ⟨fun i => f ⟨A i, Set.mem_range_self i⟩, fun i => hf ⟨A i, Set.mem_range_self i⟩⟩
abbrev ChoiceIffCollectionSelection := theorem_P068L025

theorem theorem_P068L025O02 :
    (∀ (ι α : Type u) (A : ι → Set α), (∀ i, (A i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ A i) ↔
    (∀ (α : Type u) (X : Set α), X.Nonempty →
      ∃ f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α, ChoiceFunction X f) := by
  constructor
  · intro h α X _
    exact h _ α Subtype.val (fun A => A.property.2)
  · intro h ι α A hA
    classical
    by_cases hi : Nonempty ι
    · obtain ⟨i⟩ := hi
      have hX : (⋃ j, A j).Nonempty := (hA i).mono (Set.subset_iUnion A i)
      obtain ⟨f,hf⟩ := h α (⋃ j, A j) hX
      exact ⟨fun j => f ⟨A j,Set.subset_iUnion A j,hA j⟩,
        fun j => hf ⟨A j,Set.subset_iUnion A j,hA j⟩⟩
    · haveI : IsEmpty ι := not_nonempty_iff.mp hi
      exact ⟨isEmptyElim, fun i => isEmptyElim i⟩
abbrev ChoiceIffChoiceFunctions := theorem_P068L025O02

theorem exercise_P068L031 :
    (∀ (ι α : Type u) (A : ι → Set α), (∀ i, (A i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ A i) ↔
    (∀ (α β : Type u) (R : SetRel α β), ∃ f : PFun α β,
      f.graph ⊆ R ∧ f.Dom = R.dom) := by
  constructor
  · intro h α β R
    obtain ⟨g,hg⟩ := h R.dom β (fun x => {y | (x.val,y) ∈ R}) (fun x => x.property)
    let f : PFun α β := fun x => ⟨x ∈ R.dom, fun hx => g ⟨x,hx⟩⟩
    refine ⟨f,?_,rfl⟩
    rintro ⟨x,y⟩ ⟨hx,he⟩
    change g ⟨x,hx⟩ = y at he
    exact he ▸ hg ⟨x,hx⟩
  · intro h ι α A hA
    let R : SetRel ι α := {p | p.2 ∈ A p.1}
    obtain ⟨f,hf,hd⟩ := h ι α R
    have hdom (i : ι) : (f i).Dom := by
      change i ∈ f.Dom
      rw [hd]
      exact hA i
    refine ⟨fun i => (f i).get (hdom i), fun i => ?_⟩
    exact hf (show (i,(f i).get (hdom i)) ∈ f.graph from ⟨hdom i,rfl⟩)
abbrev ChoiceIffRelationUniformization := exercise_P068L031

theorem prose_candidate_P068L033 :
    (∀ (ι α : Type u) (A : ι → Set α), (∀ i, (A i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ A i) ↔
    (∀ (α : Type u) (C : Set (Set α)), (∀ A ∈ C, A.Nonempty) → C.PairwiseDisjoint id →
      ∃ T : Set α, ∀ A ∈ C, ∃ a, T ∩ A = {a}) := by
  constructor
  · intro h α C hC hd
    obtain ⟨f,hf⟩ := h C α Subtype.val (fun A => hC A.val A.property)
    refine ⟨Set.range f, fun A hA => ⟨f ⟨A,hA⟩, ?_⟩⟩
    ext x
    constructor
    · rintro ⟨⟨B,rfl⟩,hx⟩
      have he : B.val = A := by
        by_contra hn
        exact Set.disjoint_left.mp (hd B.property hA hn) (hf B) hx
      have hB : B = ⟨A,hA⟩ := Subtype.ext he
      simp [hB]
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨Set.mem_range_self _,hf ⟨A,hA⟩⟩
  · intro h ι α A hA
    let B : ι → Set (ι × α) := fun i => {p | p.1 = i ∧ p.2 ∈ A i}
    have hB : ∀ E ∈ Set.range B, E.Nonempty := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨a,ha⟩ := hA i
      exact ⟨(i,a),rfl,ha⟩
    have hd : (Set.range B).PairwiseDisjoint id := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
      apply Set.disjoint_left.mpr
      intro p hi hj
      exact hn (congrArg B (hi.1.symm.trans hj.1))
    obtain ⟨T,hT⟩ := h (ι × α) (Set.range B) hB hd
    have hs (i : ι) : ∃ p : ι × α, T ∩ B i = {p} := hT (B i) (Set.mem_range_self i)
    let p (i : ι) : ι × α := Classical.choose (hs i)
    have hp (i : ι) : p i ∈ B i := by
      have he := Classical.choose_spec (hs i)
      have hm : p i ∈ T ∩ B i := he.symm ▸ Set.mem_singleton (p i)
      exact hm.2
    exact ⟨fun i => (p i).2, fun i => (hp i).2⟩
abbrev ChoiceIffDisjointTransversal := prose_candidate_P068L033

end Halmos.NaiveSetTheory.Section15
