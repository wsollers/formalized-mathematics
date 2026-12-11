import Halmos.NaiveSetTheory.Foundation.GraphEncoding

namespace Halmos.NaiveSetTheory.Foundation

def EmptyFormula (a : Nat) : Formula := .universal (Negation (.member 0 (a+1)))

def SuccessorFormula (s a : Nat) : Formula :=
  .universal (Biconditional (.member 0 (s+1))
    (Disjunction (.member 0 (a+1)) (.equal 0 (a+1))))

theorem EmptyMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a : Nat) :
    Interpret mem v (EmptyFormula a) ↔ ∀ x, ¬ mem x (v a) := by
  simp only [EmptyFormula, Interpret, InterpretNegation, Extend]

theorem SuccessorMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (s a : Nat) :
    Interpret mem v (SuccessorFormula s a) ↔ ∀ x, (mem x (v s) ↔ mem x (v a) ∨ x = v a) := by
  simp only [SuccessorFormula, Interpret, InterpretBiconditional, InterpretDisjunction, Extend]

/-! PDF 52, lines 26-27: one set contains an empty set and a successor of
each member. Exact empty/successor graphs are expanded, not primitive symbols. -/
def InfinitySentence : Formula :=
  Existential (.conjunction
    (Existential (.conjunction (.member 0 1) (EmptyFormula 0)))
    (.universal (.implies (.member 0 1)
      (Existential (.conjunction (.member 0 2) (SuccessorFormula 0 1))))))

theorem InfinityMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v InfinitySentence ↔
      ∃ i, (∃ e, mem e i ∧ ∀ x, ¬ mem x e) ∧
        ∀ a, mem a i → ∃ s, mem s i ∧ ∀ x, (mem x s ↔ mem x a ∨ x = a) := by
  simp only [InfinitySentence, InterpretExistential, Interpret, EmptyMeaning,
    SuccessorMeaning, Extend]

/-! PDF 67, lines 20-23: nonempty indexed family, nonempty values, and a
selection graph on exactly that index set. Empty-index product is a later theorem. -/
def ChoiceSentence : Formula :=
  .universal (.universal (.implies
    (.conjunction (NonemptyFormula 1)
      (.conjunction (FunctionOnFormula 0 1)
        (.universal (.universal (.implies (GraphValueFormula 2 1 0) (NonemptyFormula 0))))))
    (Existential (.conjunction (FunctionOnFormula 0 2)
      (.universal (.universal (.universal (.implies
        (.conjunction (GraphValueFormula 4 2 1) (GraphValueFormula 3 2 0))
        (.member 0 1)))))))))

theorem ChoiceMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v ChoiceSentence ↔
      ∀ i family, ((∃ x, mem x i) ∧ IsFunctionOn mem family i ∧
        ∀ j x, GraphValue mem family j x → ∃ y, mem y x) →
      ∃ choice, IsFunctionOn mem choice i ∧
        ∀ j x y, GraphValue mem family j x → GraphValue mem choice j y → mem y x := by
  simp only [ChoiceSentence, Interpret, InterpretExistential, NonemptyMeaning,
    FunctionOnMeaning, GraphValueMeaning, Extend, and_imp]

/-! In p: 0=b, 1=a, 2=A, remaining indices are free parameters.
In FiberInstance: 0=the proposed fiber, 1=a, 2=A, then those parameters.
The fiber variable does not occur in the substituted condition. -/
def FiberInstance (p : Formula) : Formula :=
  .universal (Biconditional (.member 0 1)
    (Rename (fun n => match n with | 0 => 0 | k+1 => k+2) p))

theorem FiberValuation {D : Type u} (v : Nat → D) (y b : D) :
    (fun n => Extend (Extend v y) b (match n with | 0 => 0 | k+1 => k+2)) =
      Extend v b := by
  funext n
  cases n <;> rfl

theorem FiberMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (p : Formula) (y : D) :
    Interpret mem (Extend v y) (FiberInstance p) ↔
      ∀ b, (mem b y ↔ Interpret mem (Extend v b) p) := by
  simp only [FiberInstance, Interpret, InterpretBiconditional, InterpretRename, FiberValuation]
  rfl

theorem FiberGraphValuation {D : Type u} (v : Nat → D) (a y f : D) :
    (fun n => Extend (Extend (Extend v f) a) y (Lift (Lift Nat.succ) n)) =
      Extend (Extend v a) y := by
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-! PDF 83, lines 14-19. The conclusion collects whole fiber sets into a
function with domain A; it is not the relation (a,b) iff p(a,b). -/
def SubstitutionInstance (p : Formula) : Formula :=
  .universal (.implies
    (.universal (.implies (.member 0 1) (Existential (FiberInstance p))))
    (Existential (.conjunction (FunctionOnFormula 0 1)
      (.universal (.universal (.implies (GraphValueFormula 2 1 0)
        (Rename (Lift (Lift Nat.succ)) (FiberInstance p))))))))

theorem SubstitutionMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (p : Formula) :
    Interpret mem v (SubstitutionInstance p) ↔
      ∀ aSet, (∀ a, mem a aSet → ∃ y, ∀ b,
        (mem b y ↔ Interpret mem (Extend (Extend (Extend v aSet) a) b) p)) →
      ∃ f, IsFunctionOn mem f aSet ∧ ∀ a y, GraphValue mem f a y →
        ∀ b, (mem b y ↔ Interpret mem (Extend (Extend (Extend v aSet) a) b) p) := by
  simp only [SubstitutionInstance, Interpret, InterpretExistential,
    FunctionOnMeaning, GraphValueMeaning, InterpretRename, FiberGraphValuation, FiberMeaning]
  rfl

inductive SourceInstance : Formula → Prop where
  | early {p} : EarlySourceInstance p → SourceInstance p
  | infinity : SourceInstance InfinitySentence
  | choice : SourceInstance ChoiceSentence
  | substitution (p : Formula) : SourceInstance (SubstitutionInstance p)

def SourceTheory (theory : List Formula) : Prop := ∀ p ∈ theory, SourceInstance p

theorem UsedRegisteredSources {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) (h : SourceTheory theory) :
    SourceTheory (UsedSources d) := fun q hq => h q (UsedSourcesInTheory d q hq)

end Halmos.NaiveSetTheory.Foundation
