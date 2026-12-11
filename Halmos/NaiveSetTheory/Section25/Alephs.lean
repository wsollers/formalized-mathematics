import Halmos.NaiveSetTheory.Section25.CountableOrdinals

namespace Halmos.NaiveSetTheory.Section25
open Set Function
open scoped Cardinal Ordinal
universe u

abbrev definition_P110L022 (a : Cardinal.{u}) := Ico Cardinal.aleph0 a
abbrev SmallerInfiniteCardinals := definition_P110L022

theorem theorem_P110L023 :
    SmallerInfiniteCardinals (AlephZero : Cardinal.{u}) = ∅ ∧
    SmallerInfiniteCardinals (AlephOne : Cardinal.{u}) = {AlephZero} := by
  constructor
  · exact Ico_self _
  · ext c
    change (Cardinal.aleph0≤c ∧ c<Cardinal.aleph 1) ↔ c=Cardinal.aleph0
    rw [Cardinal.lt_aleph_one_iff]
    exact ⟨fun h => le_antisymm h.2 h.1,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
abbrev FirstCardinalPredecessorSets := theorem_P110L023

noncomputable abbrev definition_P110L024 (a : Cardinal.{u}) : Ordinal.{u+1} :=
  Ordinal.type ((· < ·) : SmallerInfiniteCardinals a → SmallerInfiniteCardinals a → Prop)
noncomputable abbrev AlephIndex := definition_P110L024

theorem AlephPredecessorOrderIso (a : Ordinal.{u}) :
    Nonempty (Iio a ≃o SmallerInfiniteCardinals (Cardinal.aleph a)) := by
  let f : Iio a → SmallerInfiniteCardinals (Cardinal.aleph a) :=
    fun b => ⟨Cardinal.aleph b,Cardinal.aleph0_le_aleph _,Cardinal.aleph_lt_aleph.mpr b.property⟩
  have hf : Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (Cardinal.aleph.injective (congrArg Subtype.val he))
    · intro c
      obtain ⟨b,hb⟩ := Cardinal.mem_range_aleph_iff.mpr c.property.1
      have hba : b<a := Cardinal.aleph_lt_aleph.mp (by rw [hb]; exact c.property.2)
      exact ⟨⟨b,hba⟩,Subtype.ext hb⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f hf
           map_rel_iff' := by intro x y; exact Cardinal.aleph_le_aleph }⟩

theorem AlephIndexEnumerationBridge (a : Ordinal.{u}) :
    AlephIndex (Cardinal.aleph a) = Ordinal.lift.{u+1} a := by
  obtain ⟨e⟩ := AlephPredecessorOrderIso a
  change Ordinal.type ((· < ·) : SmallerInfiniteCardinals (Cardinal.aleph a) → _ → Prop) = _
  rw [← e.toRelIsoLT.ordinalType_congr,Ordinal.type_Iio_lt,Ordinal.typein_ordinal]

noncomputable abbrev prose_candidate_P110L025 := Cardinal.aleph.{u}
noncomputable abbrev AlephEnumeration := prose_candidate_P110L025

theorem theorem_P110L026 (a : Ordinal.{u}) :
    ∃! c : Cardinal.{u}, Cardinal.aleph0≤c ∧ AlephIndex c=Ordinal.lift.{u+1} a := by
  refine ⟨Cardinal.aleph a,⟨Cardinal.aleph0_le_aleph a,AlephIndexEnumerationBridge a⟩,?_⟩
  intro c hc
  obtain ⟨b,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr hc.1
  rw [AlephIndexEnumerationBridge] at hc
  have hba := Ordinal.lift_inj.mp hc.2
  exact congrArg Cardinal.aleph hba
abbrev AlephEnumerationExistsUnique := theorem_P110L026

theorem theorem_P110L026O02 :
    AlephEnumeration (0 : Ordinal.{u}) = Cardinal.aleph0 ∧
    (∀ a : Ordinal.{u}, 0<a → IsLeast {c : Cardinal.{u} | ∀ b<a, AlephEnumeration b<c} (AlephEnumeration a)) ∧
    (∀ a : Ordinal.{u}, AlephEnumeration (a+1)=Order.succ (AlephEnumeration a)) ∧
    (∀ a : Ordinal.{u}, Order.IsSuccLimit a → AlephEnumeration a=⨆ b : Iio a, AlephEnumeration b) := by
  refine ⟨Cardinal.aleph_zero,?_,fun a => (Cardinal.succ_aleph a).symm,fun _ h => Cardinal.aleph_limit h⟩
  intro a ha
  refine ⟨fun b hb => Cardinal.aleph_lt_aleph.mpr hb,?_⟩
  intro c hc
  have h0 : Cardinal.aleph0≤c := (Cardinal.aleph_zero ▸ hc 0 ha).le
  obtain ⟨b,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr h0
  apply Cardinal.aleph_le_aleph.mpr
  apply le_of_not_gt
  intro hba
  exact lt_irrefl _ (hc b hba)
abbrev AlephEnumerationRecursion := theorem_P110L026O02

def definition_P110L028 : Prop :=
  ∀ a : Ordinal.{0}, Cardinal.aleph (a+1)=2^(Cardinal.aleph a)
abbrev GeneralizedContinuumHypothesis := definition_P110L028

end Halmos.NaiveSetTheory.Section25
