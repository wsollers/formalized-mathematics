import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Set.Prod

/-! Kuratowski pairs where their encoding matters; typed products elsewhere. -/
namespace Halmos.NaiveSetTheory.Section06

universe u v
variable {α : Type u} {β : Type v}

abbrev definition_P031L022 := @ZFSet.pair.{u}
abbrev OrderedPair := @definition_P031L022

theorem prose_candidate_P031L028 (a b c d : ZFSet.{u}) :
    OrderedPair a b = OrderedPair c d ↔ a = c ∧ b = d := ZFSet.pair_inj
abbrev OrderedPairEquality := @prose_candidate_P031L028

theorem theorem_P031L029 (a b : ZFSet.{u}) :
    ((∃ z : ZFSet.{u}, OrderedPair a b = {z}) ↔ a = b) ∧ OrderedPair a a = {{a}} := by
  constructor
  · simp only [OrderedPair, definition_P031L022, ZFSet.pair, ZFSet.pair_eq_singleton_iff]
    constructor
    · rintro ⟨z, ha, hab⟩
      have he : ({a, b} : ZFSet.{u}) = {a} := hab.trans ha.symm
      exact (ZFSet.pair_eq_singleton_iff.mp he).2.symm
    · rintro rfl; exact ⟨{a}, rfl, ZFSet.pair_eq_singleton a⟩
  · simp [OrderedPair, definition_P031L022, ZFSet.pair, ZFSet.pair_eq_singleton]
abbrev OrderedPairIsSingletonIffCoordinatesEqual := @theorem_P031L029

theorem theorem_P031L034 (a b : ZFSet.{u}) (hne : a ≠ b) :
    (∀ z, (z ∈ OrderedPair a b ∧ ∃ x : ZFSet.{u}, z = {x}) ↔ z = {a}) ∧
    (∀ z, (z ∈ OrderedPair a b ∧ ¬ ∃ x : ZFSet.{u}, z = {x}) ↔ z = {a, b}) := by
  have hn : ¬ ∃ x : ZFSet.{u}, ({a, b} : ZFSet.{u}) = {x} := by
    rintro ⟨x, hx⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_eq_singleton_iff.mp hx
    exact hne (ha.trans hb.symm)
  constructor
  · intro z
    constructor
    · rintro ⟨hz, hs⟩
      rcases ZFSet.mem_pair.mp hz with h | h
      · exact h
      · exact (hn (h ▸ hs)).elim
    · rintro rfl; exact ⟨by simp [OrderedPair, definition_P031L022, ZFSet.pair], ⟨a, rfl⟩⟩
  · intro z
    constructor
    · rintro ⟨hz, hs⟩
      rcases ZFSet.mem_pair.mp hz with h | h
      · exact (hs ⟨a, h⟩).elim
      · exact h
    · rintro rfl; exact ⟨by simp [OrderedPair, definition_P031L022, ZFSet.pair], hn⟩
abbrev DistinctCoordinatePairMembers := @theorem_P031L034

theorem theorem_P031L040 (a b A B : ZFSet.{u}) (ha : a ∈ A) (hb : b ∈ B) :
    OrderedPair a b ∈ ZFSet.powerset (ZFSet.powerset (A ∪ B)) := by
  apply ZFSet.mem_powerset.mpr
  intro z hz
  apply ZFSet.mem_powerset.mpr
  rcases ZFSet.mem_pair.mp hz with rfl | rfl
  · intro x hx
    rcases ZFSet.mem_singleton.mp hx with rfl
    exact ZFSet.mem_union.mpr (Or.inl ha)
  · intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl | rfl
    · exact ZFSet.mem_union.mpr (Or.inl ha)
    · exact ZFSet.mem_union.mpr (Or.inr hb)
abbrev OrderedPairsHaveDoublePowerSetBound := @theorem_P031L040

theorem theorem_P032L010 (A : Set α) (B : Set β) :
    ∃! R : Set (α × β), ∀ p, p ∈ R ↔ p.1 ∈ A ∧ p.2 ∈ B :=
  ⟨A ×ˢ B, fun _ => Iff.rfl, fun _ h => Set.ext h⟩
abbrev CartesianProductExistsUnique := @theorem_P032L010

abbrev prose_candidate_P032L012 := @Set.prod α β
abbrev CartesianProduct := @prose_candidate_P032L012

theorem theorem_P032L016 (A : Set α) (B : Set β) (R : Set (α × β)) (hR : R ⊆ A ×ˢ B) :
    ∀ p ∈ R, ∃ a ∈ A, ∃ b ∈ B, p = (a, b) :=
  fun p hp => ⟨p.1, (hR hp).1, p.2, (hR hp).2, rfl⟩
abbrev ProductSubsetsContainOrderedPairs := @theorem_P032L016

theorem theorem_P032L019 (R : ZFSet.{u})
    (hR : ∀ p ∈ R, ∃ a b : ZFSet.{u}, p = OrderedPair a b) :
    R ⊆ ZFSet.prod (ZFSet.sUnion (ZFSet.sUnion R)) (ZFSet.sUnion (ZFSet.sUnion R)) := by
  intro p hp
  obtain ⟨a, b, rfl⟩ := hR p hp
  have hm : ({a, b} : ZFSet.{u}) ∈ ZFSet.sUnion R :=
    ZFSet.mem_sUnion.mpr ⟨OrderedPair a b, hp, by simp [OrderedPair, definition_P031L022, ZFSet.pair]⟩
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sUnion.mpr ⟨{a, b}, hm, by simp⟩,
    ZFSet.mem_sUnion.mpr ⟨{a, b}, hm, by simp⟩⟩
abbrev PairSetHasProductBound := @theorem_P032L019

theorem theorem_P032L031 (R a b : ZFSet.{u}) (h : OrderedPair a b ∈ R) :
    a ∈ ZFSet.sUnion (ZFSet.sUnion R) ∧ b ∈ ZFSet.sUnion (ZFSet.sUnion R) := by
  have hm : ({a, b} : ZFSet.{u}) ∈ ZFSet.sUnion R :=
    ZFSet.mem_sUnion.mpr ⟨OrderedPair a b, h, by simp [OrderedPair, definition_P031L022, ZFSet.pair]⟩
  exact ⟨ZFSet.mem_sUnion.mpr ⟨{a, b}, hm, by simp⟩,
    ZFSet.mem_sUnion.mpr ⟨{a, b}, hm, by simp⟩⟩
abbrev CoordinatesBelongToDoubleUnion := @theorem_P032L031

theorem theorem_P032L033 (R : Set (α × β)) :
    R ⊆ (Prod.fst '' R) ×ˢ (Prod.snd '' R) ∧
      ∀ A B, R ⊆ A ×ˢ B → Prod.fst '' R ⊆ A ∧ Prod.snd '' R ⊆ B := by
  constructor
  · intro p hp; exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  · intro A B h
    exact ⟨fun _ ⟨p, hp, he⟩ => he ▸ (h hp).1, fun _ ⟨p, hp, he⟩ => he ▸ (h hp).2⟩
abbrev CoordinateProjectionsAreLeastProductBounds := @theorem_P032L033

abbrev definition_P032L036 (R : Set (α × β)) := Prod.fst '' R
abbrev FirstCoordinateProjectionSet := @definition_P032L036

abbrev definition_P032L038 (R : Set (α × β)) := Prod.snd '' R
abbrev SecondCoordinateProjectionSet := @definition_P032L038

theorem theorem_P033L019 (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) ∈ OrderedPair a b :=
  by simp [OrderedPair, definition_P031L022, ZFSet.pair]
abbrev UnorderedPairBelongsToOrderedPair := @theorem_P033L019

theorem exercise_P033L031 (A B : Set α) (X : Set β) : (A ∪ B) ×ˢ X = (A ×ˢ X) ∪ (B ×ˢ X) :=
  Set.union_prod
abbrev ProductDistributesOverUnion := @exercise_P033L031

theorem exercise_P033L037 (A B : Set α) (X Y : Set β) :
    (A ∩ B) ×ˢ (X ∩ Y) = (A ×ˢ X) ∩ (B ×ˢ Y) := Set.prod_inter_prod.symm
abbrev ProductIntersection := @exercise_P033L037

theorem exercise_P033L041 (A B : Set α) (X : Set β) : (A \ B) ×ˢ X = (A ×ˢ X) \ (B ×ˢ X) :=
  by
    ext p
    simp only [Set.mem_prod, Set.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun k => h.1.2 k.1⟩,
      fun h => ⟨⟨h.1.1, fun k => h.2 ⟨k, h.1.2⟩⟩, h.1.2⟩⟩
abbrev ProductDifference := @exercise_P033L041

theorem theorem_P033L042 (A : Set α) (B : Set β) : A ×ˢ B = ∅ ↔ A = ∅ ∨ B = ∅ := Set.prod_eq_empty_iff
abbrev ProductEmptyIffFactorEmpty := @theorem_P033L042

theorem theorem_P033L043 {A B : Set α} {X Y : Set β} (hA : A ⊆ B) (hX : X ⊆ Y) :
    A ×ˢ X ⊆ B ×ˢ Y := Set.prod_mono hA hX
abbrev ProductMonotone := @theorem_P033L043

theorem theorem_P033L043O02 (A X : Set α) (B Y : Set β) (hne : (A ×ˢ B).Nonempty)
    (h : A ×ˢ B ⊆ X ×ˢ Y) : A ⊆ X ∧ B ⊆ Y := by
  obtain ⟨⟨a, b⟩, ha, hb⟩ := hne
  exact ⟨fun x hx => (h (show (x, b) ∈ A ×ˢ B from ⟨hx, hb⟩)).1,
    fun y hy => (h (show (a, y) ∈ A ×ˢ B from ⟨ha, hy⟩)).2⟩
abbrev NonemptyProductInclusionReflectsFactors := @theorem_P033L043O02

end Halmos.NaiveSetTheory.Section06
