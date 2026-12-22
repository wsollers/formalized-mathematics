import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Order.Zorn
import Mathlib.Data.Int.ModEq

noncomputable section
namespace Gorodentsev.Algebra1.Chapter01

theorem p019_l15 {X : Type*} (A B : Set X) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff
abbrev SetExtensionality := @p019_l15

theorem exercise_1_1 (X : Type*) [Fintype X] : Fintype.card (Set X) = 2 ^ Fintype.card X :=
  Fintype.card_set
abbrev NumberOfSubsets := @exercise_1_1

abbrev p020_l15 {X Y : Type*} (f : X → Y) (y : Y) := f ⁻¹' {y}
abbrev Fiber := @p020_l15

theorem proposition_1_1 (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] :
    Fintype.card (X → Y) = Fintype.card Y ^ Fintype.card X := Fintype.card_fun
abbrev CountMaps := @proposition_1_1

theorem proposition_1_2 (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (h : Fintype.card X = Fintype.card Y) :
    Fintype.card (X ≃ Y) = Nat.factorial (Fintype.card X) :=
  Fintype.card_equiv (Fintype.equivOfCardEq h)
abbrev CountBijections := @proposition_1_2

abbrev definition_1_1 {X : Type*} (r : X → X → Prop) := Equivalence r
abbrev EquivalenceRelation := @definition_1_1

theorem exercise_1_9 {X : Type*} {r : X → X → Prop} (h : Equivalence r) (x y : X) :
    {z | r x z} = {z | r y z} ∨ Disjoint {z | r x z} {z | r y z} := by
  by_cases hxy : r x y
  · left
    exact Set.ext fun _ => ⟨h.trans (h.symm hxy), h.trans hxy⟩
  · exact Or.inr (Set.disjoint_left.mpr fun _ hx hy => hxy (h.trans hx (h.symm hy)))
abbrev EqualOrDisjointClasses := @exercise_1_9

theorem exercise_1_10 {m x x' y y' : ℤ} (hx : Int.ModEq m x x') (hy : Int.ModEq m y y') :
    Int.ModEq m (x + y) (x' + y') ∧ Int.ModEq m (x * y) (x' * y') :=
  ⟨hx.add hy, hx.mul hy⟩
abbrev ResidueOperations := @exercise_1_10

theorem p029_l17 {A B C D : Type*} (f : A → B) (g : B → C) (h : C → D) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
abbrev AssociativityOfMaps := @p029_l17

theorem p029_l20 : Function.Injective (fun _ : Empty => ()) ∧
    ¬ Function.HasLeftInverse (fun _ : Empty => ()) := by
  refine ⟨by intro x; exact Empty.elim x, ?_⟩
  rintro ⟨g, _⟩
  exact Empty.elim (g ())
abbrev EmptyDomainObstruction := @p029_l20

theorem p029_l21 {X Y : Type*} [Nonempty X] (f : X → Y) :
    (Function.Injective f ↔ Function.HasLeftInverse f) ∧
    (Function.Injective f ↔ ∀ (Z : Type) (g h : Z → X), f ∘ g = f ∘ h → g = h) := by
  refine ⟨Function.injective_iff_hasLeftInverse, ?_, ?_⟩
  · exact fun hf _ _ _ he => funext fun z => hf (congrFun he z)
  · intro hc x y he
    exact congrFun (hc Unit (fun _ => x) (fun _ => y) (funext fun _ => he)) ()
abbrev NonemptyDomainSplitting := @p029_l21

def definition_1_2 (P : Type*) [PartialOrder P] : Prop := ∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c
abbrev ChainUpperBounds := @definition_1_2

theorem lemma_1_3 {P : Type*} [PartialOrder P] (h : ChainUpperBounds P) : ∃ m : P, IsMax m :=
  zorn_le h
abbrev MaximalElement := @lemma_1_3

theorem problem_1_8 {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hlt : k < p) : p ∣ p.choose k :=
  hp.dvd_choose_self hk hlt
abbrev PrimeDividesInteriorBinomial := @problem_1_8

theorem problem_1_9_a (n : ℕ) : (∑ k ∈ Finset.range (n + 1), n.choose k) = 2 ^ n := Nat.sum_range_choose n
abbrev BinomialRowSum := @problem_1_9_a

theorem problem_1_9_g (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2) = (2 * n).choose n :=
  Nat.sum_range_choose_sq n
abbrev BinomialSquareSum := @problem_1_9_g

end Gorodentsev.Algebra1.Chapter01
