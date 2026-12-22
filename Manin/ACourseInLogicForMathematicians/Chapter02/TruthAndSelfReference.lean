import Mathlib.ModelTheory.Semantics
import Manin.ACourseInLogicForMathematicians.Chapter01.ExpressionsAndTranslations

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter02

open FirstOrder FirstOrder.Language
universe u
variable {L : Language.{u,u}} {X M : Type*} [L.Structure M]

abbrev item_2_1_1 (A : Type*) (n : ℕ) := Fin n → A
abbrev IndexedSequence := @item_2_1_1

abbrev item_2_2_2 (L : Language) (A : Type*) := L.Structure A
abbrev PrimaryInterpretation := @item_2_2_2

abbrev item_2_2_3 (t : L.Term X) (v : X → M) := t.realize v
abbrev TermInterpretation := @item_2_2_3

theorem item_2_2_4 (s t : L.Term X) (v : X → M) : (s.equal t).Realize v ↔ s.realize v = t.realize v :=
  Formula.realize_equal
abbrev AtomicEquality := @item_2_2_4

abbrev item_2_2_5 (p : L.Formula X) (v : X → M) := p.Realize v
abbrev FormulaTruth := @item_2_2_5

def item_2_2_8 {n : ℕ} (p : L.Formula X) (S : Set (Fin (n+1) → M)) :=
  ∃ vars : Fin (n+1) → X, ∀ v : X → M, p.Realize v ↔ (v ∘ vars) ∈ S
abbrev DefinableBy := @item_2_2_8

theorem item_2_2_10 [DecidableEq X] (p : L.BoundedFormula X 0) (v w : X → M)
    (h : ∀ x ∈ p.freeVarFinset, v x = w x) : p.Realize v default ↔ p.Realize w default := by
  have a := BoundedFormula.realize_restrictFreeVar (φ := p) (f := id)
    (v := fun i => v i.val) (xs := default) v (fun _ => rfl)
  have b := BoundedFormula.realize_restrictFreeVar (φ := p) (f := id)
    (v := fun i => v i.val) (xs := default) w (fun i => h i.val i.property)
  exact a.symm.trans b
abbrev FreeVariableAgreement := @item_2_2_10

theorem item_2_2_11 (p : L.Sentence) (v w : Empty → M) : Formula.Realize p v ↔ Formula.Realize p w := by
  rw [Subsingleton.elim v w]
abbrev SentenceIndependence := @item_2_2_11

theorem p041_l20 [DecidableEq X] (t : L.Term X) (v w : X → M)
    (h : ∀ x ∈ t.varFinset, v x = w x) : t.realize v = t.realize w := by
  have a := Term.realize_restrictVar (t := t) (f := id) (v := fun i => v i.val) v (fun _ => rfl)
  have b := Term.realize_restrictVar (t := t) (f := id) (v := fun i => v i.val) w (fun i => h i.val i.property)
  exact a.symm.trans b
abbrev TermAgreement := @p041_l20

theorem item_2_3_1 (M : Type*) [L.Structure M] (p : L.Sentence) :
    (∀ v : Empty → M, Formula.Realize p v) ∨ (∀ v : Empty → M, Formula.Realize p.not v) := by
  rcases Classical.em (Formula.Realize p (default : Empty → M)) with h | h
  · exact .inl fun v => (item_2_2_11 p _ v).mp h
  · exact .inr fun v => Formula.realize_not.mpr fun hv => h ((item_2_2_11 p v _).mp hv)
abbrev CompleteTruth := @item_2_3_1

theorem item_2_3_2 (M : Type*) [Nonempty M] [L.Structure M] (p : L.Formula X) :
    ¬((∀ v : X → M, p.Realize v) ∧ (∀ v : X → M, p.not.Realize v)) := by
  let v : X → M := fun _ => Classical.arbitrary M
  exact fun h => (Formula.realize_not.mp (h.2 v)) (h.1 v)
abbrev ConsistentTruth := @item_2_3_2

theorem item_2_3_3_mp (p q : L.Formula X) (hp : ∀ v : X → M, p.Realize v)
    (hi : ∀ v : X → M, (p.imp q).Realize v) (v : X → M) : q.Realize v :=
  Formula.realize_imp.mp (hi v) (hp v)
abbrev TruthModusPonens := @item_2_3_3_mp

theorem item_2_3_3_gen (p : L.BoundedFormula X 1) (hp : ∀ v : X → M, ∀ xs, p.Realize v xs)
    (v : X → M) : p.all.Realize v default := BoundedFormula.realize_all.mpr fun _ => hp _ _
abbrev TruthGeneralization := @item_2_3_3_gen

inductive item_2_9_2 where
  | expand | star | pred | neg
abbrev SelfSymbol := @item_2_9_2

abbrev Word := List SelfSymbol

def label (x : Word) : Word := [.star] ++ x ++ [.star]
def display (x : Word) : Word := x ++ label x

structure SelfFormula where
  negative : Bool
  depth : ℕ
  payload : Word

def spelling (p : SelfFormula) : Word :=
  (if p.negative then [.neg, .pred] else [.pred]) ++ List.replicate p.depth .expand ++ label p.payload

def denotation : ℕ → Word → Word
  | 0, x => x
  | n+1, x => display (denotation n x)

def item_2_9_4 (R : Set Word) (p : SelfFormula) : Prop :=
  if p.negative then denotation p.depth p.payload ∉ R else denotation p.depth p.payload ∈ R
abbrev SelfTruth := @item_2_9_4

theorem item_2_9_5 (R : Set Word) : (¬∀ p, spelling p ∈ R ↔ item_2_9_4 R p) ∧
    (¬∀ p, spelling p ∈ R ↔ ¬item_2_9_4 R p) := by
  have diagonal (P : Prop) (e : P ↔ ¬P) : False := by
    rcases Classical.em P with h | h
    · exact e.mp h h
    · exact h (e.mpr h)
  constructor
  · intro h
    let p : SelfFormula := ⟨true, 1, [.neg, .pred, .expand]⟩
    exact diagonal (spelling p ∈ R) (h p)
  · intro h
    let p : SelfFormula := ⟨false, 1, [.pred, .expand]⟩
    exact diagonal (spelling p ∈ R) (h p)
abbrev SelfUndefinability := @item_2_9_5

end Manin.ACourseInLogicForMathematicians.Chapter02
