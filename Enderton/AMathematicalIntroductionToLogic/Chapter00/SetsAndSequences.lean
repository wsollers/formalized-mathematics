import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Order.Zorn

noncomputable section
namespace Enderton.AMathematicalIntroductionToLogic.Chapter00

open Cardinal
universe u

theorem p015_l05 {α : Type*} (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff
abbrev SetExtensionality := @p015_l05

abbrev p015_l14 {α : Type*} (A : Set α) (x : α) := insert x A
abbrev Adjoin := @p015_l14

theorem p015_l20 {α : Type*} (A : Set α) (x : α) : x ∈ A ↔ p015_l14 A x = A :=
  Set.insert_eq_self.symm
abbrev AdjoinFixedPoint := @p015_l20

theorem p015_l49 {α : Type*} (A : Set α) : A ⊆ A := fun _ h => h
abbrev ReflexiveInclusion := @p015_l49

theorem p015_l51 {α : Type*} (A : Set α) : ∅ ⊆ A := Set.empty_subset A
abbrev EmptySubset := @p015_l51

abbrev p016_l10 {α : Type*} (A B : Set α) := Disjoint A B
abbrev DisjointSets := @p016_l10

theorem p016_l36 (x y u v : ZFSet) : ZFSet.pair x y = ZFSet.pair u v ↔ x = u ∧ y = v :=
  ZFSet.pair_inj
abbrev OrderedPairEquality := @p016_l36

def p016_l45 (x : ZFSet) (xs : List ZFSet) := xs.foldl ZFSet.pair x
abbrev NestedTuple := @p016_l45

private theorem cancelTail (xs ys : List ZFSet) (eqLen : xs.length = ys.length)
    (x y : ZFSet) (h : xs.foldl ZFSet.pair x = ys.foldl ZFSet.pair y) : x = y := by
  induction xs generalizing ys x y with
  | nil =>
    cases ys with
    | nil => exact h
    | cons => simp at eqLen
  | cons a xs ih =>
    cases ys with
    | nil => simp at eqLen
    | cons b ys =>
      have e := ih ys (Nat.succ.inj eqLen) (ZFSet.pair x a) (ZFSet.pair y b) h
      exact (p016_l36 x a y b).mp e |>.1

theorem lemma_0A (x y : ZFSet) (xs initial ys : List ZFSet) (same : xs.length = ys.length)
    (h : p016_l45 x xs = p016_l45 y (initial ++ ys)) : x = p016_l45 y initial := by
  unfold p016_l45 at *
  rw [List.foldl_append] at h
  exact cancelTail xs ys same _ _ h
abbrev UnequalTupleLengths := @lemma_0A

def p017_l43 {α β : Type*} (R : Set (α × β)) : Set α := {x | ∃ y, (x, y) ∈ R}
abbrev RelationDomain := @p017_l43

def p018_l10 {α β : Type*} (F : Set (α × β)) : Prop :=
  ∀ x y z, (x, y) ∈ F → (x, z) ∈ F → y = z
abbrev SingleValued := @p018_l10

abbrev p018_l24 (α : Type*) (n : ℕ) := (Fin n → α) → α
abbrev Operation := @p018_l24

def p019_l09 {α : Type*} (R : α → α → Prop) (x : α) : Set α := {y | R x y}
abbrev RelationClass := @p019_l09

theorem p019_l12 {α : Type*} {R : α → α → Prop} (e : Equivalence R) (x y : α) :
    p019_l09 R x = p019_l09 R y ↔ R x y := by
  constructor
  · intro h
    change y ∈ p019_l09 R x
    rw [h]
    exact e.refl y
  · intro h
    exact Set.ext fun _ => ⟨e.trans (e.symm h), e.trans h⟩
abbrev ClassEquality := @p019_l12

abbrev p019_l22 (α : Type*) := Countable α
abbrev CountableCarrier := @p019_l22

theorem theorem_0B (α : Type*) [Countable α] : Countable (α × List α) := inferInstance
abbrev CountableWords := @theorem_0B

abbrev p020_l26 {α : Type*} (C : Set (Set α)) := IsChain (· ⊆ ·) C
abbrev InclusionChain := @p020_l26

theorem p020_l28 {α : Type*} (A : Set (Set α))
    (closed : ∀ C ⊆ A, p020_l26 C → ⋃₀ C ∈ A) : ∃ m, Maximal (· ∈ A) m :=
  zorn_subset A fun C sub chain =>
    ⟨⋃₀ C, closed C sub chain, fun _ h => Set.subset_sUnion_of_mem h⟩
abbrev MaximalMember := @p020_l28

abbrev p021_l13 (α β : Type*) := Nonempty (α ≃ β)
abbrev Equinumerous := @p021_l13

theorem p021_l21 {α β : Type u} : Cardinal.mk α = Cardinal.mk β ↔ p021_l13 α β := Cardinal.eq
abbrev CardinalInvariant := @p021_l21

abbrev p021_l42 (α β : Type*) := Nonempty (α ↪ β)
abbrev DominatedBy := @p021_l42

theorem schroeder_bernstein_a {α β : Type*} (h : p021_l42 α β) (k : p021_l42 β α) : p021_l13 α β := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact Function.Embedding.antisymm f g
abbrev MutualEmbeddings := @schroeder_bernstein_a

theorem schroeder_bernstein_b {a b : Cardinal} (h : a ≤ b) (k : b ≤ a) : a = b := le_antisymm h k
abbrev CardinalAntisymmetry := @schroeder_bernstein_b

theorem theorem_0C_a (α β : Type*) : p021_l42 α β ∨ p021_l42 β α := Function.Embedding.total α β
abbrev EmbeddingComparison := @theorem_0C_a

theorem theorem_0C_b (a b : Cardinal) : a ≤ b ∨ b ≤ a := le_total a b
abbrev CardinalComparison := @theorem_0C_b

theorem p022_l37 {a b : Cardinal} (h : a ≤ b) (hb : ℵ₀ ≤ b) :
    a + b = b ∧ (a ≠ 0 → a * b = b) := ⟨Cardinal.add_eq_right hb h, Cardinal.mul_eq_right hb h⟩
abbrev InfiniteCardinalArithmetic := @p022_l37

theorem theorem_0D (α : Type*) [Infinite α] : Cardinal.mk (α × List α) = Cardinal.mk α := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_list_eq_mk,
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
abbrev InfiniteAlphabetWords := @theorem_0D

end Enderton.AMathematicalIntroductionToLogic.Chapter00
