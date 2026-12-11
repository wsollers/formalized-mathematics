import Halmos.NaiveSetTheory.Foundation.Dependencies

namespace Halmos.NaiveSetTheory.Foundation

def Biconditional (p q : Formula) : Formula :=
  .conjunction (.implies p q) (.implies q p)

theorem InterpretBiconditional {D : Type u} (mem : D → D → Prop)
    (p q : Formula) (v : Nat → D) :
    Interpret mem v (Biconditional p q) ↔ (Interpret mem v p ↔ Interpret mem v q) := by
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-! PDF 10, line 35: equality iff the same elements, not merely one direction. -/
def ExtensionSentence : Formula :=
  .universal (.universal (Biconditional (.equal 1 0)
    (.universal (Biconditional (.member 0 2) (.member 0 1)))))

theorem ExtensionMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v ExtensionSentence ↔
      ∀ a b, (a = b ↔ ∀ x, (mem x a ↔ mem x b)) := by
  simp only [ExtensionSentence, Interpret, InterpretBiconditional, Extend]

/-! PDF 14, line 13. In condition p, variable 0 is x, variable 1 is A,
and remaining variables are arbitrary parameters. The new witness B is
inserted at index 1 and is absent from p by construction. -/
def SpecificationInstance (p : Formula) : Formula :=
  .universal (Existential (.universal (Biconditional (.member 0 1)
    (.conjunction (.member 0 2)
      (Rename (fun n => match n with | 0 => 0 | k + 1 => k + 2) p)))))

theorem SpecificationValuation {D : Type u} (v : Nat → D) (a b x : D) :
    (fun n => Extend (Extend (Extend v a) b) x
      (match n with | 0 => 0 | k + 1 => k + 2)) = Extend (Extend v a) x := by
  funext n
  cases n <;> rfl

theorem SpecificationMeaning {D : Type u} (mem : D → D → Prop)
    (p : Formula) (v : Nat → D) :
    Interpret mem v (SpecificationInstance p) ↔
      ∀ a, ∃ b, ∀ x, (mem x b ↔ mem x a ∧ Interpret mem (Extend (Extend v a) x) p) := by
  simp only [SpecificationInstance, Interpret, InterpretExistential,
    InterpretBiconditional, InterpretRename, SpecificationValuation]
  rfl

/-! PDF 17, line 13: a containing pair, not yet the exact unordered pair. -/
def PairingSentence : Formula :=
  .universal (.universal (Existential (.conjunction (.member 2 0) (.member 1 0))))

theorem PairingMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v PairingSentence ↔ ∀ a b, ∃ c, mem a c ∧ mem b c := by
  simp only [PairingSentence, Interpret, InterpretExistential, Extend]

/-! PDF 20, line 8: an upper bound on the union, with no reverse inclusion. -/
def UnionsSentence : Formula :=
  .universal (Existential (.universal (.implies
    (Existential (.conjunction (.member 0 3) (.member 1 0))) (.member 0 1))))

theorem UnionsMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v UnionsSentence ↔
      ∀ c, ∃ u, ∀ x, (∃ a, mem a c ∧ mem x a) → mem x u := by
  simp only [UnionsSentence, Interpret, InterpretExistential, Extend]

/-! PDF 27, line 30: a set containing all subsets, not yet the exact power set. -/
def PowersSentence : Formula :=
  .universal (Existential (.universal (.implies
    (.universal (.implies (.member 0 1) (.member 0 3))) (.member 0 1))))

theorem PowersMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v PowersSentence ↔
      ∀ e, ∃ p, ∀ x, (∀ y, mem y x → mem y e) → mem x p := by
  simp only [PowersSentence, Interpret, InterpretExistential, Extend]

/-! Only the five currently encoded source principles are accepted by this
register. It will be extended explicitly for Infinity, Choice and Substitution. -/
def FreeOccurs (i : Nat) : Formula → Prop
  | .equal j k => i = j ∨ i = k
  | .member j k => i = j ∨ i = k
  | .falsum => False
  | .implies p q => FreeOccurs i p ∨ FreeOccurs i q
  | .conjunction p q => FreeOccurs i p ∨ FreeOccurs i q
  | .universal p => FreeOccurs (i + 1) p

inductive EarlySourceInstance : Formula → Prop where
  | extension : EarlySourceInstance ExtensionSentence
  | specification (p : Formula) : FreeOccurs 0 p →
      EarlySourceInstance (SpecificationInstance p)
  | pairing : EarlySourceInstance PairingSentence
  | unions : EarlySourceInstance UnionsSentence
  | powers : EarlySourceInstance PowersSentence

def EarlySourceTheory (theory : List Formula) : Prop :=
  ∀ p ∈ theory, EarlySourceInstance p

theorem UsedEarlySources {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) (h : EarlySourceTheory theory) :
    EarlySourceTheory (UsedSources d) :=
  fun q hq => h q (UsedSourcesInTheory d q hq)

end Halmos.NaiveSetTheory.Foundation
