import Halmos.NaiveSetTheory.Foundation.SourceAxioms

namespace Halmos.NaiveSetTheory.Foundation

def PairFormula (s a b : Nat) : Formula :=
  .universal (Biconditional (.member 0 (s+1))
    (Disjunction (.equal 0 (a+1)) (.equal 0 (b+1))))

def IsPair {D : Type u} (mem : D → D → Prop) (s a b : D) : Prop :=
  ∀ x, mem x s ↔ x = a ∨ x = b

theorem PairMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (s a b : Nat) :
    Interpret mem v (PairFormula s a b) ↔ IsPair mem (v s) (v a) (v b) := by
  simp only [PairFormula, Interpret, InterpretBiconditional, InterpretDisjunction,
    Extend, IsPair]

def OrderedPairFormula (q a b : Nat) : Formula :=
  Existential (Existential (.conjunction (PairFormula 1 (a+2) (a+2))
    (.conjunction (PairFormula 0 (a+2) (b+2)) (PairFormula (q+2) 1 0))))

def IsOrderedPair {D : Type u} (mem : D → D → Prop) (q a b : D) : Prop :=
  ∃ s t, IsPair mem s a a ∧ IsPair mem t a b ∧ IsPair mem q s t

theorem OrderedPairMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (q a b : Nat) :
    Interpret mem v (OrderedPairFormula q a b) ↔ IsOrderedPair mem (v q) (v a) (v b) := by
  simp only [OrderedPairFormula, InterpretExistential, Interpret, PairMeaning,
    Extend, IsOrderedPair, Nat.add_succ]

def GraphValueFormula (f a b : Nat) : Formula :=
  Existential (.conjunction (.member 0 (f+1)) (OrderedPairFormula 0 (a+1) (b+1)))

def GraphValue {D : Type u} (mem : D → D → Prop) (f a b : D) : Prop :=
  ∃ q, mem q f ∧ IsOrderedPair mem q a b

theorem GraphValueMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (f a b : Nat) :
    Interpret mem v (GraphValueFormula f a b) ↔ GraphValue mem (v f) (v a) (v b) := by
  simp only [GraphValueFormula, InterpretExistential, Interpret, OrderedPairMeaning,
    Extend, GraphValue]

/-! A graph has no junk members, has exactly the stated domain, and is globally
single valued. Its codomain is not part of the graph identity. -/
def FunctionOnFormula (f a : Nat) : Formula :=
  .conjunction
    (.universal (.implies (.member 0 (f+1))
      (Existential (Existential (.conjunction (OrderedPairFormula 2 1 0)
        (.member 1 (a+3)))))))
    (.conjunction
      (.universal (.implies (.member 0 (a+1)) (Existential (GraphValueFormula (f+2) 1 0))))
      (.conjunction
        (.universal (.universal (.universal (.implies
          (.conjunction (GraphValueFormula (f+3) 2 1) (GraphValueFormula (f+3) 2 0))
          (.equal 1 0)))))
        (.universal (.universal (.implies (GraphValueFormula (f+2) 1 0)
          (.member 1 (a+2)))))))

def IsFunctionOn {D : Type u} (mem : D → D → Prop) (f a : D) : Prop :=
  (∀ q, mem q f → ∃ x y, IsOrderedPair mem q x y ∧ mem x a) ∧
  (∀ x, mem x a → ∃ y, GraphValue mem f x y) ∧
  (∀ x y z, GraphValue mem f x y → GraphValue mem f x z → y = z) ∧
  (∀ x y, GraphValue mem f x y → mem x a)

theorem FunctionOnMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (f a : Nat) :
    Interpret mem v (FunctionOnFormula f a) ↔ IsFunctionOn mem (v f) (v a) := by
  simp only [FunctionOnFormula, Interpret, InterpretExistential, OrderedPairMeaning,
    GraphValueMeaning, Extend, Nat.add_succ, IsFunctionOn, and_imp]

def NonemptyFormula (a : Nat) : Formula := Existential (.member 0 (a+1))

theorem NonemptyMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a : Nat) :
    Interpret mem v (NonemptyFormula a) ↔ ∃ x, mem x (v a) := by
  simp only [NonemptyFormula, InterpretExistential, Interpret, Extend]

theorem GraphDomainExact {D : Type u} (mem : D → D → Prop) (f a x : D)
    (h : IsFunctionOn mem f a) : (∃ y, GraphValue mem f x y) ↔ mem x a := by
  constructor
  · rintro ⟨y, hy⟩
    exact h.2.2.2 x y hy
  · exact h.2.1 x

theorem EmptyDomainGraphEmpty {D : Type u} (mem : D → D → Prop) (f a : D)
    (h : IsFunctionOn mem f a) (empty : ∀ x, ¬ mem x a) : ∀ q, ¬ mem q f := by
  intro q hq
  obtain ⟨x, y, _, hx⟩ := h.1 q hq
  exact empty x hx

end Halmos.NaiveSetTheory.Foundation
