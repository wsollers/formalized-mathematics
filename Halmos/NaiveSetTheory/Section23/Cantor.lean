import Halmos.NaiveSetTheory.Section23.Partitions

namespace Halmos.NaiveSetTheory.Section23
open Set Function Section22
open scoped Cardinal
universe u v

theorem theorem_P100L047 {α : Type u} (X : ℕ → Set α) (h : ∀ n, (X n).Countable) :
    (⋃ n, X n).Countable := countable_iUnion h
abbrev CountableSequenceUnionCountable := @theorem_P100L047

theorem theorem_P100L051 {α : Type u} (C : Set (Set α)) (hC : C.Countable)
    (h : ∀ X ∈ C, X.Countable) : (⋃₀ C).Countable := hC.sUnion h
abbrev CountableUnionOfCountableSets := @theorem_P100L051

theorem theorem_P100L054 {α : Type u} {β : Type v} (X : Set α) (Y : Set β) :
    X ×ˢ Y = ⋃ y ∈ Y, X ×ˢ {y} := by
  ext p
  simp
abbrev ProductAsUnionOfSlices := @theorem_P100L054

theorem theorem_P100L056 {α : Type u} {β : Type v} (X : Set α) (y : β) (h : X.Countable) :
    (X ×ˢ {y}).Countable := h.prod (countable_singleton y)
abbrev CountableProductSlice := @theorem_P100L056

theorem theorem_P100L052 {α : Type u} {β : Type v} (X : Set α) (Y : Set β)
    (hX : X.Countable) (hY : Y.Countable) : (X ×ˢ Y).Countable := hX.prod hY
abbrev ProductOfTwoCountableSets := @theorem_P100L052

theorem exercise_P100L059 {α : Type u} (X : Set α) (h : X.Countable) :
    {S : Set α | S.Finite ∧ S ⊆ X}.Countable := countable_setOf_finite_subset h
abbrev FiniteSubsetsOfCountableSetCountable := @exercise_P100L059

theorem prose_candidate_P100L060 {X : Type u} [LinearOrder X]
    (h : ∀ S : Set X, S.Countable → WellFounded ((· < ·) : S → S → Prop)) :
    WellFounded ((· < ·) : X → X → Prop) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  have hs := h (range f) (countable_range f)
  have he := wellFounded_iff_isEmpty_descending_chain.mp hs
  exact he.false ⟨fun n => ⟨f n,mem_range_self n⟩,hf⟩
abbrev CountableSubsetsTestWellOrdering := @prose_candidate_P100L060

theorem theorem_P101L014 (X : Type u) : Injective (fun x : X => ({x} : Set X)) :=
  singleton_injective
abbrev SingletonInjectionIntoPowerSet := theorem_P101L014

def definition_P101L018 {X : Type u} (f : X → Set X) : Set X := {x | x ∉ f x}
abbrev CantorDiagonalSubset := @definition_P101L018

theorem prose_candidate_P101L020 {X : Type u} (f : X → Set X) :
    (∀ x, f x ≠ CantorDiagonalSubset f) ∧ ¬ Surjective f := by
  have hn : ∀ x, f x ≠ CantorDiagonalSubset f := by
    intro x he
    have hi : x ∈ f x ↔ x ∉ f x := by
      conv_lhs => rw [he]
      rfl
    exact iff_not_self hi
  exact ⟨hn,fun hs => let ⟨x,hx⟩ := hs (CantorDiagonalSubset f); hn x hx⟩
abbrev CantorDiagonalNotInRange := @prose_candidate_P101L020

theorem theorem_P101L007 (X : Type u) : StrictlyDominatedBy X (Set X) := by
  apply (StrictDominationBridge X (Set X)).mpr
  exact ⟨⟨⟨fun x => {x},singleton_injective⟩⟩,fun ⟨e⟩ => cantor_injective e e.injective⟩
abbrev CantorsTheorem := theorem_P101L007

theorem prose_candidate_P101L025 (X : Type u) : StrictlyDominatedBy X (X → Bool) := by
  obtain ⟨e⟩ := ComparePowerSetWithBinaryFunctions X
  have hc := (StrictDominationBridge X (Set X)).mp (CantorsTheorem X)
  apply (StrictDominationBridge X (X → Bool)).mpr
  exact ⟨DominationTransitive hc.1 ⟨e.toEmbedding⟩,
    fun hn => hc.2 (DominationTransitive ⟨e.toEmbedding⟩ hn)⟩
abbrev SetStrictlyBelowBinaryFunctionSet := prose_candidate_P101L025

abbrev definition_P101L027 := Uncountable
abbrev UncountableSet := definition_P101L027

theorem UncountabilityBridge (X : Type u) : UncountableSet X ↔ ¬ CountableSet X :=
  uncountable_iff_not_countable X

theorem theorem_P101L027O02 : UncountableSet (Set ℕ) := by
  apply (UncountabilityBridge _).mpr
  intro hc
  obtain ⟨e⟩ := countable_iff_nonempty_embedding.mp hc
  exact cantor_injective e e.injective
abbrev PowerSetOmegaUncountable := theorem_P101L027O02

theorem theorem_P101L028 : UncountableSet (ℕ → Bool) := by
  obtain ⟨e⟩ := ComparePowerSetWithBinaryFunctions ℕ
  exact e.uncountable_iff.mp PowerSetOmegaUncountable
abbrev BinarySequencesUncountable := theorem_P101L028

theorem theorem_P101L030 :
    (2 : Ordinal.{u}) ^ Ordinal.omega0 = Ordinal.omega0 ∧
    CountablyInfiniteSet (((2 : Ordinal.{u}) ^ Ordinal.omega0).ToType) := by
  have he : (2 : Ordinal.{u}) ^ Ordinal.omega0 = Ordinal.omega0 :=
    Ordinal.natCast_opow_omega0 (by decide : 2 ≤ (2 : ℕ))
  refine ⟨he,?_⟩
  change Nonempty (_ ≃ ℕ)
  apply Cardinal.lift_mk_eq'.mp
  simp only [Cardinal.lift_uzero,Cardinal.mk_toType,he,Ordinal.card_omega0,
    Cardinal.mk_nat,Cardinal.lift_aleph0]
abbrev OrdinalTwoPowerOmegaCountable := theorem_P101L030

end Halmos.NaiveSetTheory.Section23
