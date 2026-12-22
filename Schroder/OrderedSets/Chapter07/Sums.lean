import Schroder.OrderedSets.Chapter06.Graphs
import Mathlib.Data.Sigma.Order

namespace Schroder.OrderedSets.Chapter07

open Set Chapter06
variable {P T : Type*} [PartialOrder P] [PartialOrder T]

abbrev definition_7_1 (F : T → Type*) := Lex (Sigma F)
abbrev LexicographicSum := @definition_7_1

def definition_7_2_4 (F : T → Type*) : Prop := Subsingleton T ∨ ∀ t, Subsingleton (F t)
abbrev TrivialDecomposition := @definition_7_2_4

theorem lemma_7_5 (F : T → Type*) [∀ t, PartialOrder (F t)] [∀ t, Nonempty (F t)] :
    ∃ i : T → Lex (Sigma F), ∃ q : Lex (Sigma F) → T,
      Monotone i ∧ Monotone q ∧ Function.LeftInverse q i := by
  let i : T → Lex (Sigma F) := fun t => toLex ⟨t, Classical.choice (inferInstance : Nonempty (F t))⟩
  let q : Lex (Sigma F) → T := fun x => (ofLex x).1
  refine ⟨i, q, ?_, ?_, fun _ => rfl⟩
  · intro x y xy
    rcases xy.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact Sigma.Lex.left _ _ lt
  · intro x y xy
    change (ofLex x).1 ≤ (ofLex y).1
    rcases Sigma.Lex.le_def.mp xy with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
abbrev IndexRetraction := @lemma_7_5

def definition_7_8 (S : Set P) : Prop := S.Nonempty ∧ ∀ p ∉ S, ∀ x ∈ S, ∀ y ∈ S,
  (p ≤ x → p ≤ y) ∧ (x ≤ p → y ≤ p)
abbrev AutonomousBlock := @definition_7_8

theorem lemma_7_9 {A B : Set P} (ha : definition_7_8 A) (hb : definition_7_8 B)
    (h : (A ∩ B).Nonempty) : definition_7_8 (A ∪ B) := by
  obtain ⟨z, za, zb⟩ := h
  refine ⟨⟨z, Or.inl za⟩, ?_⟩
  intro p hp x hx y hy
  have a := ha.2 p (fun h => hp (.inl h))
  have b := hb.2 p (fun h => hp (.inr h))
  rcases hx with xa | xb <;> rcases hy with ya | yb
  · exact a x xa y ya
  · exact ⟨fun e => (b z zb y yb).1 ((a x xa z za).1 e),
      fun e => (b z zb y yb).2 ((a x xa z za).2 e)⟩
  · exact ⟨fun e => (a z za y ya).1 ((b x xb z zb).1 e),
      fun e => (a z za y ya).2 ((b x xb z zb).2 e)⟩
  · exact b x xb y yb
abbrev OverlappingBlocks := @lemma_7_9

def definition_7_10 (S : Set P) : Prop := definition_7_8 S ∧ S ≠ univ ∧
  ∀ Q, definition_7_8 Q → S ⊆ Q → Q = S ∨ Q = univ
abbrev MaximalProperBlock := @definition_7_10

theorem exercise_7_7 {A B : Set P} (ha : definition_7_8 A) (hb : definition_7_8 B)
    (h : (A ∩ B).Nonempty) : definition_7_8 (A ∪ B) := lemma_7_9 ha hb h
abbrev AutonomousUnion := @exercise_7_7

def definition_7_15 {ι X : Type*} (F : ι → Type*) [∀ i, PartialOrder (F i)] (v : ι → X) : Prop :=
  ∀ i j, Nonempty (definition_6_6 (F i) ≃g definition_6_6 (F j)) → v i = v j
abbrev ComparabilityInvariant := @definition_7_15

def p208_l06 (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x ⋖ y ∨ y ⋖ x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim covBy_irrefl covBy_irrefl⟩
abbrev UndirectedCoverGraph := @p208_l06

theorem lemma_7_21_1 {A : Set P} (ha : definition_7_8 A) (x : P) :
    let C := {y : P // y ≠ x}
    let B := {y : C | y.val ∈ A}
    definition_7_8 B ∨ B = ∅ := by
  intro C B
  by_cases h : B.Nonempty
  · left
    refine ⟨h, ?_⟩
    intro p hp y hy z hz
    exact ha.2 p.val hp y.val hy z.val hz
  · exact .inr (Set.not_nonempty_iff_eq_empty.mp h)
abbrev AutonomousBlocksSurviveDeletion := @lemma_7_21_1

theorem proposition_7_26_cycle {X Y Z : Set P} {f : P → P}
    (h : (MapsTo f X Y ∧ MapsTo f Y Z ∧ MapsTo f Z X) ∨
         (MapsTo f X Z ∧ MapsTo f Z Y ∧ MapsTo f Y X)) : MapsTo (f ∘ f ∘ f) X X := by
  intro x hx
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> exact c (b (a hx))
abbrev BlockCyclesReturnInThreeSteps := @proposition_7_26_cycle

def example_7_28 {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  ∃ v : Fin n → Bool, ∀ j, ∃ k, v (clauses j k).1 = (clauses j k).2
abbrev ThreeLiteralSatisfiability := @example_7_28

def definition_7_2_1 (T : Type*) [PartialOrder T] : Prop := ∀ x y : T, x ≤ y ∨ y ≤ x
abbrev LinearIndex := @definition_7_2_1

abbrev definition_7_2_2 {n : ℕ} (F : Fin n → Type*) := Lex (Sigma F)
abbrev FiniteLinearSum := @definition_7_2_2

abbrev definition_7_2_3 {n : ℕ} (F : Fin n → Type*) := Sigma F
abbrev DisjointSum := @definition_7_2_3

universe u

def definition_7_3_1 (P : Type u) [PartialOrder P] : Prop :=
  ∃ (T : Type u) (_ : Nonempty T) (o : PartialOrder T) (F : T → Type u)
    (_ : ∀ i, Nonempty (F i)) (p : ∀ i, PartialOrder (F i)),
    letI : PartialOrder T := o
    letI : ∀ i, PartialOrder (F i) := p
    ¬definition_7_2_4 F ∧ Nonempty (P ≃o Lex (Sigma F))
abbrev Decomposable := @definition_7_3_1

def definition_7_3_2 (P : Type u) [PartialOrder P] : Prop :=
  ∃ (T : Type u) (_ : Nonempty T) (o : LinearOrder T) (F : T → Type u)
    (_ : ∀ i, Nonempty (F i)) (p : ∀ i, PartialOrder (F i)),
    letI : LinearOrder T := o
    letI : ∀ i, PartialOrder (F i) := p
    ¬definition_7_2_4 F ∧ Nonempty (P ≃o Lex (Sigma F))
abbrev SeriesDecomposable := @definition_7_3_2

def definition_7_12 (P : Type u) [PartialOrder P] : Prop := ¬definition_7_3_2 P
abbrev CoConnected := @definition_7_12

end Schroder.OrderedSets.Chapter07
