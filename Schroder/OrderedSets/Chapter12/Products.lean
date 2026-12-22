import Schroder.OrderedSets.Chapter04.Retractions
import Mathlib.Order.CompleteLattice.Basic

namespace Schroder.OrderedSets.Chapter12

open Set Chapter01 Chapter04
universe u v w
variable {P Q X Y Z : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder X]
  [PartialOrder Y] [PartialOrder Z]

abbrev definition_12_1 (Q P : Type*) [PartialOrder Q] [PartialOrder P] := Q →o P
abbrev PosetHom := @definition_12_1

abbrev notation_12_2 (P Q : Type*) [PartialOrder P] [PartialOrder Q] := Q →o P
abbrev OrderedPower := @notation_12_2

theorem lemma_12_4_corrected (q : Q) : ∃ i : P →o (Q →o P), ∃ r : (Q →o P) →o P,
    Function.LeftInverse r i :=
  ⟨OrderHom.const Q, ⟨fun f => f q, fun _ _ h => h q⟩, fun _ => rfl⟩
abbrev EvaluationSplitsConstants := @lemma_12_4_corrected

theorem lemma_12_4_counterexample [IsEmpty Q] {x y : P} (h : x ≠ y) :
    ¬∃ i : P →o (Q →o P), ∃ r : (Q →o P) →o P, Function.LeftInverse r i := by
  rintro ⟨i, r, hi⟩
  apply h
  apply hi.injective
  ext q
  exact isEmptyElim q
abbrev EmptyExponentObstruction := @lemma_12_4_counterexample

abbrev definition_12_7 {ι : Type*} (F : ι → Type*) := ∀ i, F i
abbrev CartesianProduct := @definition_12_7

theorem proposition_12_9_1 (A B : Type*) [Lattice A] [Lattice B] : Nonempty (Lattice (A × B)) :=
  ⟨inferInstance⟩
abbrev ProductLattice := proposition_12_9_1

theorem proposition_12_9_1_complete (A B : Type*) [CompleteLattice A] [CompleteLattice B] :
    Nonempty (CompleteLattice (A × B)) := ⟨inferInstance⟩
abbrev ProductCompleteLattice := proposition_12_9_1_complete

def definition_12_13 (f : P × X →o P × X) : (X → P →o P) × (P → X →o X) :=
  (fun x => ⟨fun p => (f (p,x)).1, fun a b e => (f.monotone (show (a, x) ≤ (b, x) from ⟨e, le_rfl⟩)).1⟩,
   fun p => ⟨fun x => (f (p,x)).2, fun a b e => (f.monotone (show (p, a) ≤ (p, b) from ⟨le_rfl, e⟩)).2⟩)
abbrev FactorEndomorphisms := @definition_12_13

def definition_12_14_1 (f : P →o P) : Prop := ∀ x ∈ range f, p019_l20 x (f x) ↔ f x = x
abbrev FlatMap := @definition_12_14_1

abbrev definition_12_14_2 (f : P →o P) := InjOn f (range f)
abbrev ImageInjection := @definition_12_14_2

def definition_12_14_3 (f : P →o P) : Prop :=
  ∃ r : P → P, definition_4_1 r ∧ range r = range f ∧ f ∘ r = ⇑f
abbrev FactorThroughRetraction := @definition_12_14_3

abbrev definition_12_27 {ι : Type*} (P : Type*) [PartialOrder P] (F : ι → Type*)
    [∀ i, PartialOrder (F i)] := P ≃o (∀ i, F i)
abbrev ProductDecomposition := @definition_12_27

def definition_12_28 {ι : Type*} {F G : ι → Type*} [∀ i, PartialOrder (F i)]
    [∀ i, PartialOrder (G i)] (f : ∀ i, F i →o G i) : (∀ i, F i) →o (∀ i, G i) :=
  ⟨fun x i => f i (x i), fun _ _ h i => (f i).monotone (h i)⟩
abbrev CoordinatewiseMap := @definition_12_28

def definition_12_35 (P : Type u) [PartialOrder P] : Prop :=
  ∀ (A : Type v) (B : Type w) [PartialOrder A] [PartialOrder B], (P ≃o (A × B)) →
    (Nonempty A ∧ Subsingleton A) ∨ (Nonempty B ∧ Subsingleton B)
abbrev ProductIndecomposable := @definition_12_35.{u, v, w}

theorem proposition_12_39_product : Nonempty (X × Y ≃o Y × X) ∧
    Nonempty ((X × Y) × Z ≃o X × Y × Z) :=
  ⟨⟨OrderIso.prodComm⟩, ⟨OrderIso.prodAssoc X Y Z⟩⟩
abbrev ProductSymmetryAndAssociation := @proposition_12_39_product

theorem exercise_12_34 : Nonempty ((Z →o X × Y) ≃o (Z →o X) × (Z →o Y)) :=
  ⟨OrderHom.prodIso⟩
abbrev MapsIntoProducts := @exercise_12_34

theorem lemma_12_45_up (P : Type*) [PartialOrder P] (r : Q →o Q) (h : definition_4_9_2 (⇑r)) :
    definition_4_9_2 (fun f : Q →o P => f.comp r) := by
  refine ⟨⟨fun _ _ e x => e (r x), ?_⟩, fun f x => f.monotone (h.2 x)⟩
  intro f
  ext x
  exact congrArg f (h.1.2 x)
abbrev LiftUpRetraction := @lemma_12_45_up

def definition_12_14 (f : P →o P) : Prop :=
  definition_12_14_1 f ∧ definition_12_14_2 f ∧ definition_12_14_3 f
abbrev NiceMap := @definition_12_14

theorem lemma_12_18_projection {ι : Type*} {F : ι → Type*} [∀ i, PartialOrder (F i)]
    {x y : ∀ i, F i} (path : Relation.ReflTransGen p019_l20 x y) (i : ι) :
    Relation.ReflTransGen p019_l20 (x i) (y i) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with h | h
    · exact ih.tail (Or.inl (h i))
    · exact ih.tail (Or.inr (h i))
abbrev ProjectComparabilityPath := @lemma_12_18_projection

def definition_12_16 {n : ℕ} (f : P × X →o P × X) (r : X → P →o P)
    (a : Fin (n + 1) → P) (x : X) : Prop :=
  (∃ parity : ℕ, parity < 2 ∧ ∀ i : Fin n,
    if i.val % 2 = parity then a i.castSucc ≤ a i.succ else a i.succ ≤ a i.castSucc) ∧
    (definition_12_13 f).2 (a 0) x = x ∧
    (∀ j : Fin (n + 1), 0 < j.val → r x (a j) = a j) ∧
    (definition_12_13 f).1 x (a (Fin.last n)) = a (Fin.last n)
abbrev SpecialFence := @definition_12_16

def definition_12_29 (P : Type u) [PartialOrder P] : Prop :=
  ∀ (A B : Type u) (U : A → Type u) (V : B → Type u)
    [∀ a, PartialOrder (U a)] [∀ b, PartialOrder (V b)]
    (f : P ≃o (∀ a, U a)) (g : P ≃o (∀ b, V b)),
    ∃ (Z : A → B → Type u) (o : ∀ a b, PartialOrder (Z a b)),
      letI : ∀ a b, PartialOrder (Z a b) := o
      ∃ (i : ∀ a, U a ≃o (∀ b, Z a b)) (j : ∀ b, V b ≃o (∀ a, Z a b)),
        ∀ p a b, i a (f p a) b = j b (g p b) a
abbrev StrictRefinement := @definition_12_29

end Schroder.OrderedSets.Chapter12
