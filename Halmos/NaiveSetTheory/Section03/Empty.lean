import Halmos.NaiveSetTheory.Foundation.ContextRules
import Halmos.NaiveSetTheory.SourceDeclarations

namespace Halmos.NaiveSetTheory.Section03
open Foundation

def FalseEqualityCondition : Formula := Negation (.equal 0 0)
def EmptySpecification : Formula := SpecificationInstance FalseEqualityCondition
def EmptyExistsStatement : Formula := Existential (EmptyFormula 0)

theorem EmptyExistsMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EmptyExistsStatement ↔ ∃ e, ∀ x, ¬ mem x e := by
  simp only [EmptyExistsStatement, InterpretExistential, EmptyMeaning, Extend]

theorem EmptySpecificationRegistered : SourceInstance EmptySpecification :=
  .early (.specification FalseEqualityCondition (Or.inl (Or.inl rfl)))

def EmptyFiber : Formula :=
  .universal (Biconditional (.member 0 1)
    (.conjunction (.member 0 2) (Negation (.equal 0 0))))

def EmptyFiberHasNoMembers : Derivation [EmptySpecification] [EmptyFiber] (EmptyFormula 0) := by
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  have hf : Derivation [EmptySpecification]
      [.member 0 1, Rename Nat.succ EmptyFiber] (Rename Nat.succ EmptyFiber) :=
    .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hx : Derivation [EmptySpecification]
      [.member 0 1, Rename Nat.succ EmptyFiber] (.member 0 1) :=
    .assumption (List.mem_cons_self ..)
  have contra := Derivation.conjunctionRight
    (Derivation.implicationElim (Derivation.conjunctionLeft (Derivation.universalElim 0 hf)) hx)
  exact .implicationElim contra (.equalityRefl 0)

noncomputable def EmptyFiberWitness :
    Derivation [EmptySpecification] [EmptyFiber] EmptyExistsStatement :=
  ExistsIntro 0 EmptyFiberHasNoMembers

noncomputable def prose_candidate_P016L008 :
    Derivation [EmptySpecification] [] EmptyExistsStatement := by
  let spec : Derivation [EmptySpecification] [] EmptySpecification :=
    .source (List.mem_cons_self ..)
  have fiber : Derivation [EmptySpecification] [] (Existential EmptyFiber) :=
    .universalElim 0 spec
  exact ExistsElim fiber EmptyFiberWitness
noncomputable abbrev EmptySetExists := @prose_candidate_P016L008

theorem EmptyExistsUsesSpecification : UsedSources EmptySetExists = [EmptySpecification] := by
  have hw : UsedSources EmptyFiberWitness = [] :=
    (ExistsIntroSources (p := EmptyFormula 0) 0 EmptyFiberHasNoMembers).trans rfl
  let spec : Derivation [EmptySpecification] [] EmptySpecification :=
    .source (List.mem_cons_self ..)
  have he := ExistsElimSources (p := EmptyFiber) (q := EmptyExistsStatement)
    (Derivation.universalElim 0 spec) EmptyFiberWitness
  exact he.trans (congrArg (fun l => [EmptySpecification] ++ l) hw)

theorem EmptyExistsSourcesRegistered : SourceTheory (UsedSources EmptySetExists) := by
  rw [EmptyExistsUsesSpecification]
  intro p hp
  have hp' := List.mem_singleton.mp hp
  subst p
  exact EmptySpecificationRegistered

def EmptyUniqueStatement : Formula :=
  .universal (.universal (.implies (.conjunction (EmptyFormula 1) (EmptyFormula 0)) (.equal 1 0)))

theorem EmptyUniqueMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EmptyUniqueStatement ↔ ∀ a b,
      (∀ x, ¬ mem x a) ∧ (∀ x, ¬ mem x b) → a = b := by
  simp only [EmptyUniqueStatement, Interpret, EmptyMeaning, Extend]

def prose_candidate_P016L012 : Derivation [ExtensionSentence] [] EmptyUniqueStatement := by
  apply Derivation.universalIntro
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  have ax : Derivation [ExtensionSentence] [.conjunction (EmptyFormula 1) (EmptyFormula 0)]
      ExtensionSentence := .source (List.mem_cons_self ..)
  apply Derivation.implicationElim
    (.conjunctionRight (.universalElim 0 (.universalElim 1 ax)))
  apply Derivation.universalIntro
  apply Derivation.conjunctionIntro
  · apply Derivation.implicationIntro
    have h : Derivation [ExtensionSentence]
        [.member 0 2, .conjunction (EmptyFormula 2) (EmptyFormula 1)]
        (.conjunction (EmptyFormula 2) (EmptyFormula 1)) :=
      .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .explosion (.implicationElim (.universalElim 0 (.conjunctionLeft h))
      (.assumption (List.mem_cons_self ..)))
  · apply Derivation.implicationIntro
    have h : Derivation [ExtensionSentence]
        [.member 0 1, .conjunction (EmptyFormula 2) (EmptyFormula 1)]
        (.conjunction (EmptyFormula 2) (EmptyFormula 1)) :=
      .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .explosion (.implicationElim (.universalElim 0 (.conjunctionRight h))
      (.assumption (List.mem_cons_self ..)))
abbrev EmptySetIsUnique := @prose_candidate_P016L012

theorem EmptyUniqueUsesOnlyExtension : UsedSources EmptySetIsUnique = [ExtensionSentence] := rfl

end Halmos.NaiveSetTheory.Section03
