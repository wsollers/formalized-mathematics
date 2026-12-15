import Zoerich.MathematicalAnalysis1.Chapter01.Logic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Prod
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

/-! §§1.2.1–1.2.3. Distinguish a fixed carrier from a universe with internal membership. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open Set

variable {α β : Type*}

theorem naive_1_2_1 (f : β → α) : ∃ A : Set α, ∀ x, x ∈ A ↔ ∃ i, f i = x :=
  ⟨range f, fun _ => Iff.rfl⟩

theorem naive_1_2_2 (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff

theorem naive_1_2_3_typed (P : α → Prop) : ∃ A : Set α, ∀ x, x ∈ A ↔ P x :=
  ⟨{x | P x}, fun _ => Iff.rfl⟩

theorem p026_l33 (n : ℕ) (f : Fin n → α) (a : α) :
    (∀ x, x ∈ range f ↔ ∃ i, f i = x) ∧ range (fun _ : Fin 1 => a) = {a} :=
  ⟨fun _ => Iff.rfl, by ext; simp [eq_comm]⟩

theorem p027_l04 : {i : Fin 1 | (fun _ : Fin 1 => 'I') i = 'a'} = ∅ := by
  ext; simp [show 'I' ≠ 'a' by decide]

def p027_l06 (wifeOf : α → α → Prop) (adam : α) := {x | wifeOf x adam}

theorem p027_l07 : Fintype.card (Fin 10) = 10 := Fintype.card_fin _

def p027_l08 (bean sand onEarth : α → Prop) : Set α × Set α :=
  ({x | bean x}, {x | sand x ∧ onEarth x})

theorem p027_l10 (a b x y u v : ℝ) :
    (x-a)^2 + (y-b)^2 = (x-u)^2 + (y-v)^2 ↔
      2*((u-a)*x + (v-b)*y) = u^2 + v^2 - a^2 - b^2 := by
  constructor <;> intro h <;> nlinarith

abbrev p027_l11 (X : Type*) := Set (Set X)

theorem p027_l16 (mem : α → α → Prop) : ¬ ∃ K, ∀ x, mem x K ↔ ¬ mem x x := by
  rintro ⟨K, h⟩
  have hn : ¬ mem K K := fun k => (h K).mp k k
  exact hn ((h K).mpr hn)

theorem naive_1_2_3_obstruction (mem : α → α → Prop) :
    ¬ ∀ P : α → Prop, ∃ A, ∀ x, mem x A ↔ P x :=
  fun h => p027_l16 mem (h fun x => ¬ mem x x)

theorem p027_l12 (mem : α → α → Prop)
    (sep : ∀ A (P : α → Prop), ∃ B, ∀ x, mem x B ↔ mem x A ∧ P x) :
    ¬ ∃ M, ∀ x, mem x M := by
  rintro ⟨M, hM⟩
  obtain ⟨K, hK⟩ := sep M (fun x => ¬ mem x x)
  exact p027_l16 mem ⟨K, fun x => (hK x).trans ⟨And.right, fun h => ⟨hM x,h⟩⟩⟩

abbrev p028_l06 (x : α) (A : Set α) :=
  (x ∈ A, x ∉ A, (∃ y, y ∈ A), (∀ y, y ∈ A))

theorem p028_l18 (A B : Set α) : A ≠ B ↔ ¬ ∀ x, x ∈ A ↔ x ∈ B :=
  not_congr (naive_1_2_2 A B)

theorem p028_l25 (A B : Set α) : A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B :=
  ⟨fun h _ hx => h hx, fun h x hx => h x hx⟩

theorem figure_1_1 (A B M : Set α) (h : A ⊆ B) (k : B ⊆ M) : A ⊆ B ∩ M :=
  fun _ hx => ⟨h hx, k (h hx)⟩

theorem p028_l35 (A B : Set α) : A ⊂ B ↔ A ⊆ B ∧ A ≠ B := Set.ssubset_iff_subset_ne

theorem p028_l37 (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A :=
  ⟨by rintro rfl; exact ⟨Subset.rfl, Subset.rfl⟩, fun h => h.1.antisymm h.2⟩

theorem p029_l05 (M : Set α) (P : α → Prop) : {x ∈ M | P x} ⊆ M := fun _ h => h.1

theorem p029_l10 (M : Set α) : M = {x ∈ M | x ∈ M} ∧ ∅ = {x ∈ M | x ≠ x} := by
  constructor <;> ext <;> simp

theorem figure_1_2 (M A B : Set α) (a : A ⊆ M) (b : B ⊆ M) :
    A ∪ B = {x ∈ M | x ∈ A ∨ x ∈ B} :=
  Set.ext fun _ => ⟨fun h => ⟨Or.elim h (fun x => a x) (fun x => b x), h⟩, fun h => h.2⟩

theorem figure_1_3 (M A B : Set α) (a : A ⊆ M) :
    A ∩ B = {x ∈ M | x ∈ A ∧ x ∈ B} :=
  Set.ext fun _ => ⟨fun h => ⟨a h.1, h⟩, fun h => h.2⟩

theorem figure_1_4 (M A B : Set α) (a : A ⊆ M) :
    A \ B = {x ∈ M | x ∈ A ∧ x ∉ B} :=
  Set.ext fun _ => ⟨fun h => ⟨a h.1, h⟩, fun h => h.2⟩

theorem figure_1_5 (M A : Set α) (x : α) : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A := Iff.rfl

theorem equation_1_3 (M A B : Set α) : M \ (A ∪ B) ⊆ (M \ A) ∩ (M \ B) :=
  fun _ h => ⟨⟨h.1, fun a => h.2 (.inl a)⟩, ⟨h.1, fun b => h.2 (.inr b)⟩⟩

theorem equation_1_4 (M A B : Set α) : (M \ A) ∩ (M \ B) ⊆ M \ (A ∪ B) :=
  fun _ h => ⟨h.1.1, fun ab => Or.elim ab h.1.2 h.2.2⟩

theorem equation_1_1 (M A B : Set α) : M \ (A ∪ B) = (M \ A) ∩ (M \ B) :=
  (p028_l37 _ _).mpr ⟨equation_1_3 M A B, equation_1_4 M A B⟩

theorem equation_1_2 (M A B : Set α) : M \ (A ∩ B) = (M \ A) ∪ (M \ B) := by
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_union, exercise_1_1_2_a, and_or_left]

theorem p031_l32 (a b : α) :
    ({a,b} : Set α) = {b,a} ∧ (a ≠ b → ({a,b} : Set α).ncard = 2) ∧
    (a = b → ({a,b} : Set α).ncard = 1) := by
  exact ⟨by ext; simp [or_comm], Set.ncard_pair, by rintro rfl; simp⟩

theorem p031_l35 (a b c d : α) :
    ((a,b) = (c,d) ↔ a = c ∧ b = d) ∧ (a ≠ b → (a,b) ≠ (b,a)) :=
  ⟨by simp, fun h e => h (congrArg Prod.fst e)⟩

abbrev p031_l41 (X : Set α) (Y : Set β) := X ×ˢ Y

theorem p031_l50_obstruction :
    (∅ : Set ℕ) ×ˢ ({0} : Set ℕ) = ({0} : Set ℕ) ×ˢ (∅ : Set ℕ) ∧
    (∅ : Set ℕ) ≠ {0} := by simp

theorem p031_l50_corrected (X Y : Set α) (h : (X ×ˢ Y).Nonempty) :
    X ×ˢ Y = Y ×ˢ X ↔ X = Y := by
  rw [prod_eq_prod_iff_of_nonempty h]
  exact ⟨And.left, fun e => ⟨e, e.symm⟩⟩

theorem p031_l55 : ((0,1) : ℝ × ℝ) ≠ (1,0) := by simp

abbrev p032_l04 (X Y : Type*) : (X × Y → X) × (X × Y → Y) := (Prod.fst, Prod.snd)

abbrev ArbitraryCollection := @naive_1_2_1
abbrev ExtensionalCollections := @naive_1_2_2
abbrev TypedComprehension := @naive_1_2_3_typed
abbrev EnumeratedCollection := @p026_l33
abbrev AbsentLetter := @p027_l04
abbrev WivesOfAdam := @p027_l06
abbrev DecimalDigits := @p027_l07
abbrev BeansAndSand := @p027_l08
abbrev EquidistantLocus := @p027_l10
abbrev FamilyOfSets := @p027_l11
abbrev RussellDiagonal := @p027_l16
abbrev NoUnrestrictedComprehension := @naive_1_2_3_obstruction
abbrev NoUniversalSet := @p027_l12
abbrev MembershipAndQuantification := @p028_l06
abbrev EqualityByMembership := @p028_l18
abbrev InclusionCriterion := @p028_l25
abbrev NestedRegions := @figure_1_1
abbrev ProperInclusion := @p028_l35
abbrev TwoInclusions := @p028_l37
abbrev SeparationWithin := @p029_l05
abbrev FullAndEmptySubsets := @p029_l10
abbrev UnionRegion := @figure_1_2
abbrev OverlapRegion := @figure_1_3
abbrev DifferenceRegion := @figure_1_4
abbrev RelativeComplement := @figure_1_5
abbrev FirstDeMorganForward := @equation_1_3
abbrev FirstDeMorganReverse := @equation_1_4
abbrev ComplementOfUnion := @equation_1_1
abbrev ComplementOfIntersection := @equation_1_2
abbrev UnorderedPairs := @p031_l32
abbrev OrderedPairs := @p031_l35
abbrev CartesianProduct := @p031_l41
abbrev EmptyFactorSwap := @p031_l50_obstruction
abbrev SwapNonemptyProduct := @p031_l50_corrected
abbrev DistinctPlanePoints := @p031_l55
abbrev CoordinateProjections := @p032_l04

end Zoerich.MathematicalAnalysis1.Chapter01
