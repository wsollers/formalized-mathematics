import Mathlib.Combinatorics.SimpleGraph.Maps
import Schroder.OrderedSets.Chapter01.Basics
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Schroder.OrderedSets.Chapter05

open Set Chapter01
variable {P X Y : Type*}

theorem example_5_2_test [PartialOrder P] {x y : P} :
    x ⋖ y ↔ x < y ∧ ¬∃ z, x < z ∧ z < y := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, fun ⟨_, a, b⟩ => k a b⟩
  · rintro ⟨h, k⟩
    exact ⟨h, fun z a b => k ⟨z, a, b⟩⟩
abbrev CoverDeletionTest := @example_5_2_test

def definition_5_4 (size : X → ℕ) (haltsWithin : X → ℕ → Prop) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, haltsWithin x (p.eval (size x))
abbrev PolynomialStepBound := @definition_5_4

abbrev definition_5_9 (X : Type*) := X → Bool
abbrev DecisionProblem := definition_5_9

-- Both orientations are tested; omitted constraints are the full relation.
structure definition_5_11 (X Y : Type*) where
  domain : X → Set Y
  unary : X → Set Y
  allowed : ∀ x, unary x ⊆ domain x
  binary : X → X → Y → Y → Prop
  symmetric : ∀ i j a b, binary i j a b → binary j i b a
abbrev BinaryNetwork := definition_5_11

def definition_5_12 (C : definition_5_11 X Y) (S : Set X) (f : S → Y) : Prop :=
  (∀ x : S, f x ∈ C.unary x.val) ∧ ∀ x y : S, x ≠ y → C.binary x y (f x) (f y)
abbrev ConsistentAssignment := @definition_5_12

def p136_l13 (C : definition_5_11 X Y) (f : X → Y) : Prop :=
  (∀ x, f x ∈ C.unary x) ∧ ∀ x y, x ≠ y → C.binary x y (f x) (f y)
abbrev Solution := @p136_l13

def example_5_13_network [PartialOrder P] : definition_5_11 P P where
  domain x := {y | ¬ p019_l20 x y}
  unary x := {y | ¬ p019_l20 x y}
  allowed _ := Subset.rfl
  binary x y u v := (x ≤ y → u ≤ v) ∧ (y ≤ x → v ≤ u)
  symmetric _ _ _ _ h := h.symm
abbrev FixedFreeNetwork := @example_5_13_network

theorem example_5_13_solution [PartialOrder P] (f : P → P) :
    p136_l13 example_5_13_network f ↔ Monotone f ∧ ∀ x, ¬p019_l20 x (f x) := by
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, a⟩
    intro x y xy
    rcases xy.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (b x y lt.ne).1 xy
  · rintro ⟨h, a⟩
    exact ⟨a, fun _ _ _ => ⟨fun k => h k, fun k => h k⟩⟩
abbrev NetworkSolutionTest := @example_5_13_solution

def definition_5_14 {r : ℕ} (C : definition_5_11 (Fin r) Y) : Set ((Set (Fin r × Y))ᵒᵈ) :=
  {A | ∃ k : ℕ, k ≤ r ∧ ∃ f : {i : Fin r // i.val < k} → Y,
    (∀ i : {i : Fin r // i.val < k}, f i ∈ C.domain i.val) ∧
    OrderDual.ofDual A = range (fun i : {i : Fin r // i.val < k} => (i.val, f i))}
abbrev SearchSpace := @definition_5_14

def definition_5_18 (C : definition_5_11 X Y) (S : Set X) (f : S → Y) : Prop :=
  definition_5_12 C S f ∧ ∀ i ∉ S, ∃ y ∈ C.unary i, ∀ x : S, C.binary x i (f x) y
abbrev ForwardConsistency := @definition_5_18

def definition_5_22 (C D : definition_5_11 X Y) : Prop := ∀ f, p136_l13 C f ↔ p136_l13 D f
abbrev SolutionEquivalence := @definition_5_22

def definition_5_23 (C : definition_5_11 X Y) : SimpleGraph {z : X × Y // z.2 ∈ C.unary z.1} where
  Adj a b := a.val.1 ≠ b.val.1 ∧ C.binary a.val.1 b.val.1 a.val.2 b.val.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, C.symmetric _ _ _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
abbrev ExpandedConstraintGraph := @definition_5_23

def definition_5_24 (G : SimpleGraph X) (K : Set X) : Prop := K.Nonempty ∧ G.IsClique K
abbrev NonemptyClique := @definition_5_24

abbrev definition_5_41 (X : Type*) := definition_5_11 X X
abbrev EndomorphicNetwork := definition_5_41

abbrev definition_5_47 (r : X → X) := (∀ x, r (r x) = r x)
abbrev NetworkRetraction := @definition_5_47

theorem exercise_5_47_a [PartialOrder P] [LocallyFiniteOrder P] (f : P → P)
    (choice : ∀ x, ¬p019_l20 x (f x)) (cons : ∀ x y, x ⋖ y → f x ≤ f y) :
    Monotone f ∧ ∀ x, f x ≠ x := by
  exact ⟨(exercise_1_11_a_iii f).mpr cons, fun x e => choice x (.inr e.le)⟩
abbrev CoverConstraintsSuffice := @exercise_5_47_a

theorem proposition_5_25_pairwise (C : definition_5_11 X Y) (f : X → Y)
    (hf : ∀ x, f x ∈ C.unary x) :
    p136_l13 C f ↔ ∀ x y, x ≠ y → (definition_5_23 C).Adj ⟨(x,f x), hf x⟩ ⟨(y,f y), hf y⟩ :=
  ⟨fun h x y ne => ⟨ne, h.2 x y ne⟩, fun h => ⟨hf, fun x y ne => (h x y ne).2⟩⟩
abbrev PairwiseSolutionTest := @proposition_5_25_pairwise

def definition_5_17 (C : definition_5_11 X Y) (A B : Set X) (_d : Disjoint A B)
    (f : A → Y) (g : B → Y) : Prop :=
  definition_5_12 C A f ∧ definition_5_12 C B g ∧ ∀ (a : A) (b : B), C.binary a b (f a) (g b)
abbrev JointConsistency := @definition_5_17

private abbrev Vertex (C : definition_5_11 X Y) := {z : X × Y // z.2 ∈ C.unary z.1}

private def extendsOn (C : definition_5_11 X Y) (K : Set (Vertex C)) (n : ℕ) : Prop :=
  ∀ u : Fin n → X, Function.Injective u → (∀ i, ∀ z ∈ K, u i ≠ z.val.1) →
    ∃ v : Fin n → Vertex C, (∀ i, (v i).val.1 = u i) ∧ (definition_5_23 C).IsClique (K ∪ range v)

def definition_5_26 (C : definition_5_11 X Y) (n : ℕ) (_hn : 0 < n) (a b : Vertex C) : Prop :=
  (definition_5_23 C).Adj a b ∧ extendsOn C {a,b} n
abbrev EdgeExtensionConsistency := @definition_5_26

def definition_5_27 (C : definition_5_11 X Y) (n : ℕ) (_hn : 0 < n) (a : Vertex C) : Prop :=
  extendsOn C {a} n
abbrev VertexExtensionConsistency := @definition_5_27

def definition_5_29 (C : definition_5_11 X Y) (n : ℕ) (hn : 0 < n) (a b : Vertex C) : Prop :=
  (definition_5_23 C).Adj a b ∧ definition_5_27 C n hn a ∧ definition_5_27 C n hn b
abbrev ConsistencyAtBothEndpoints := @definition_5_29

def definition_5_38 (G : SimpleGraph X) : Prop := ∀ x y, ¬G.Adj x y
abbrev EdgelessNetwork := @definition_5_38

def definition_5_42 (C : definition_5_11 X X) (R : Set X) :=
  (definition_5_23 C).induce {z : Vertex C | z.val.1 ∈ R ∧ z.val.2 ∈ R}
abbrev RestrictedEndomorphicNetwork := @definition_5_42

end Schroder.OrderedSets.Chapter05
