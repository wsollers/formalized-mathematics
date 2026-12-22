import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Subsingleton
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Zorn
import Mathlib.Data.Int.ModEq

noncomputable section
namespace Gorodentsev.Algebra1.Chapter01

theorem p019_l15 {X : Type*} (A B : Set X) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff
abbrev SetExtensionality := @p019_l15

theorem p019_l16 (X : Type*) : ∃! S : Set X, ∀ x, x ∉ S :=
  ⟨∅, Set.notMem_empty, fun _ h => Set.eq_empty_iff_forall_notMem.mpr h⟩
abbrev UniqueEmptySubset := @p019_l16

theorem p019_l19 {X : Type*} (S : Set X) : ∅ ⊆ S ∧ S ⊆ S := ⟨Set.empty_subset S, Set.Subset.refl S⟩
abbrev BasicInclusions := @p019_l19

theorem exercise_1_1 (X : Type*) [Fintype X] : Fintype.card (Set X) = 2 ^ Fintype.card X :=
  Fintype.card_set
abbrev NumberOfSubsets := @exercise_1_1

theorem hint_1_1 (n : ℕ) : Fintype.card (Set (Fin n)) = 2 ^ n := by
  rw [exercise_1_1, Fintype.card_fin]
abbrev SubsetCountForStandardSet := @hint_1_1

theorem exercise_1_2 {A : Type*} (X Y : Set A) :
    X ∩ Y = X \ (X \ Y) ∧
    ¬ (∀ P : (Set ℕ → Set ℕ → Set ℕ) → Prop,
        P (fun U _ => U) → P (fun _ V => V) →
        (∀ f g, P f → P g → P (fun U V => f U V ∩ g U V)) →
        (∀ f g, P f → P g → P (fun U V => f U V ∪ g U V)) →
        P (fun U V => U \ V)) := by
  refine ⟨(Set.sdiff_sdiff_right_self X Y).symm, ?_⟩
  intro h
  have hd := h (fun f => 2 ∈ f {1, 2} {2}) (by simp) (by simp)
    (fun _ _ hu hv => ⟨hu, hv⟩) (fun _ _ hu _ => Or.inl hu)
  exact hd.2 (Set.mem_singleton 2)
abbrev IntersectionButNotDifference := @exercise_1_2

theorem hint_1_2 :
    let X : Set ℕ := {1, 2}
    let Y : Set ℕ := {2}
    X \ Y = {1} ∧ ∀ U ∈ ({X, Y} : Set (Set ℕ)), ∀ V ∈ ({X, Y} : Set (Set ℕ)),
      U ∩ V ∈ ({X, Y} : Set (Set ℕ)) ∧ U ∪ V ∈ ({X, Y} : Set (Set ℕ)) := by
  intro X Y
  have h : Y ⊆ X := Set.subset_insert 1 Y
  constructor
  · ext x
    change (x = 1 ∨ x = 2) ∧ x ≠ 2 ↔ x = 1
    exact ⟨fun hx => hx.1.resolve_right hx.2, by rintro rfl; exact ⟨Or.inl rfl, by decide⟩⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro U (rfl | rfl) V (rfl | rfl) <;>
      simp [Set.inter_eq_self_of_subset_left h, Set.inter_eq_self_of_subset_right h,
        Set.union_eq_self_of_subset_left h, Set.union_eq_self_of_subset_right h]
abbrev TwoNestedSetsAreClosed := @hint_1_2

theorem p020_l14 {X Y : Type*} (f g : X → Y) : f = g ↔ ∀ x, f x = g x :=
  ⟨congrFun, funext⟩
abbrev PointwiseMapEquality := @p020_l14

abbrev p020_l15 {X Y : Type*} (f : X → Y) (y : Y) := f ⁻¹' {y}
abbrev Fiber := @p020_l15

theorem p020_l19 {X Y : Type*} (f : X → Y) {y z : Y} (h : y ≠ z) :
    Disjoint (Fiber f y) (Fiber f z) :=
  Set.disjoint_left.mpr fun x hy hz => h ((show f x = y from hy).symm.trans hz)
abbrev DistinctFibersDisjoint := @p020_l19

theorem p020_l21 {X Y : Type*} (f : X → Y) (y : Y) :
    (Fiber f y).Nonempty ↔ y ∈ Set.range f := Set.preimage_singleton_nonempty
abbrev RangeByNonemptyFibers := @p020_l21

theorem p020_l24 {X Y : Type*} (f : X → Y) :
    (Function.Surjective f ↔ ∀ y, (Fiber f y).Nonempty) ∧
    (Function.Surjective f ↔ Set.range f = Set.univ) := ⟨Iff.rfl, Set.range_eq_univ.symm⟩
abbrev SurjectiveByFibers := @p020_l24

theorem p020_l26 {X Y : Type*} (f : X → Y) : Function.Injective f ↔ ∀ y, (Fiber f y).Subsingleton := by
  constructor
  · intro hf y x hx z hz
    exact hf ((show f x = y from hx).trans (show f z = y from hz).symm)
  · intro h x z e
    exact h (f z) (show x ∈ Fiber f (f z) from e) (show z ∈ Fiber f (f z) from rfl)
abbrev InjectiveByFibers := @p020_l26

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
