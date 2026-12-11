import Halmos.NaiveSetTheory.Section24.InfiniteArithmetic
import Mathlib.SetTheory.Cardinal.Aleph

namespace Halmos.NaiveSetTheory.Section25
open Set Function
open scoped Cardinal
universe u

theorem TaggedZFSetEquinumerous (X z : ZFSet.{u}) :
    ∃ Y : ZFSet.{u}, Nonempty (X ≃ Y) ∧ ∀ x ∈ X, ZFSet.pair z x ∈ Y := by
  classical
  let f := fun x => ZFSet.pair z x
  letI : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  let Y := ZFSet.image f X
  let g : X → Y := fun x => ⟨f x,ZFSet.mem_image.mpr ⟨x,x.property,rfl⟩⟩
  have hg : Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val he)).2
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,he⟩ := ZFSet.mem_image.mp hy
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  exact ⟨Y,⟨Equiv.ofBijective g hg⟩,fun x hx => ZFSet.mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem theorem_P107L008 :
    (∀ X : ZFSet.{u}, X.Nonempty → ¬ ∃ C : ZFSet.{u}, ∀ Y : ZFSet.{u},
      Y ∈ C ↔ Nonempty (X ≃ Y)) ∧
    (∀ Y : ZFSet.{u}, Y ∈ ({∅} : ZFSet.{u}) ↔ Nonempty ((∅ : ZFSet.{u}) ≃ Y)) := by
  constructor
  · rintro X ⟨x,hx⟩ ⟨C,hC⟩
    have hall : ∀ z : ZFSet.{u}, z ∈ ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion C)) := by
      intro z
      obtain ⟨Y,he,hY⟩ := TaggedZFSetEquinumerous X z
      have hp := ZFSet.mem_sUnion_of_mem (hY x hx) ((hC Y).mpr he)
      have hs : ({z} : ZFSet.{u}) ∈ ZFSet.pair z x := by simp [ZFSet.pair]
      exact ZFSet.mem_sUnion_of_mem (by simp) (ZFSet.mem_sUnion_of_mem hs hp)
    obtain ⟨z,hz⟩ := Section02.NoUniversalSet (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion C)))
    exact hz (hall z)
  · intro Y
    constructor
    · intro hY
      have he := ZFSet.mem_singleton.mp hY
      subst Y
      exact ⟨Equiv.refl _⟩
    · rintro ⟨e⟩
      apply ZFSet.mem_singleton.mpr
      apply (ZFSet.eq_empty Y).mpr
      intro y hy
      exact ZFSet.notMem_empty _ (e.symm ⟨y,hy⟩).property
abbrev EquinumerosityClassNotASet := theorem_P107L008

theorem theorem_P107L014 (X : Type u) : ∃ a : Ordinal.{u}, Nonempty (X ≃ a.ToType) := by
  refine ⟨(#X).ord,Cardinal.eq.mp ?_⟩
  simp
abbrev EverySetHasOrdinalSizeRepresentative := theorem_P107L014

theorem theorem_P107L019 (X : Type u) {a g : Ordinal.{u}}
    (ha : a.card = #X) (hg : g.card = #(Set X)) : a<g := by
  by_contra hn
  have hc := Ordinal.card_le_card (le_of_not_gt hn)
  rw [ha,hg,Cardinal.mk_set] at hc
  exact (Cardinal.cantor #X).not_ge hc
abbrev PowerSetOrdinalBoundsRepresentatives := theorem_P107L019

def prose_candidate_P107L018 (X : Type u) : Set Ordinal.{u} := {a | a.card = #X}
abbrev OrdinalSizeRepresentatives := prose_candidate_P107L018

theorem OrdinalSizeRepresentativesBridge (X : Type u) (g : Ordinal.{u}) (hg : g.card = #(Set X)) :
    (OrdinalSizeRepresentatives X).Nonempty ∧
    OrdinalSizeRepresentatives X = {a ∈ Iio g | a.card = #X} := by
  refine ⟨⟨(#X).ord,Cardinal.card_ord _⟩,?_⟩
  ext a
  exact ⟨fun ha => ⟨PowerSetOrdinalBoundsRepresentatives X ha hg,ha⟩,fun ha => ha.2⟩

abbrev prose_candidate_P108L009 := Ordinal.IsInitial
abbrev CardinalNumber := prose_candidate_P108L009

theorem CardinalNumberBridge (a : Ordinal.{u}) :
    CardinalNumber a ↔ ∀ b : Ordinal.{u}, b.card = a.card → a≤b := by
  constructor
  · intro ha b hb
    exact ha.card_le_card.mp hb.ge
  · intro h
    exact le_antisymm (Cardinal.ord_card_le a) (h a.card.ord (Cardinal.card_ord _))

noncomputable abbrev prose_candidate_P108L012 (X : Type u) := Cardinal.mk X
noncomputable abbrev Cardinality := prose_candidate_P108L012

theorem CardinalityLeastRepresentative (X : Type u) :
    IsLeast (OrdinalSizeRepresentatives X) (Cardinality X).ord := by
  refine ⟨Cardinal.card_ord _,fun b hb => ?_⟩
  exact Cardinal.ord_le.mpr hb.ge

theorem prose_candidate_P108L019 (X : Type u) :
    Nonempty (X ≃ (Cardinality X).ord.ToType) ∧ CardinalNumber (Cardinality X).ord ∧
    ∀ c : Cardinal.{u}, c.ord.card=c := by
  refine ⟨Cardinal.eq.mp (by simp [Cardinality,prose_candidate_P108L012]),Ordinal.isInitial_ord _,Cardinal.card_ord⟩
abbrev SetEquinumerousCardinality := prose_candidate_P108L019

theorem theorem_P108L020 (X Y : Type u) : Cardinality X = Cardinality Y ↔ Nonempty (X ≃ Y) := Cardinal.eq
abbrev CardinalityEqualityIffEquinumerous := theorem_P108L020

abbrev prose_candidate_P108L034 (a b : Cardinal.{u}) := a≤b
abbrev CardinalOrder := prose_candidate_P108L034

theorem CardinalOrderOrdinalBridge (a b : Cardinal.{u}) :
    CardinalOrder a b ↔ a.ord≤b.ord := Cardinal.ord_le_ord.symm

theorem prose_candidate_P108L035 (X Y : Type u) :
    Cardinality X < Cardinality Y ↔ Section23.StrictlyDominatedBy X Y := by
  simp only [Cardinality,prose_candidate_P108L012,Section23.StrictlyDominatedBy,
    Section23.definition_P098L006,Cardinal.lift_id]
abbrev CardinalStrictOrderIffStrictDomination := prose_candidate_P108L035

theorem theorem_P108L035O02 (X Y : Type u) :
    CardinalOrder (Cardinality X) (Cardinality Y) ↔ Section22.DominatedBy X Y := Iff.rfl
abbrev CardinalOrderIffDomination := theorem_P108L035O02

theorem theorem_P108L025 (X : Type u) [Fintype X] :
    OrdinalSizeRepresentatives X = {(Fintype.card X : Ordinal.{u})} := by
  ext a
  change a.card = #X ↔ a = _
  rw [Cardinal.mk_fintype,Ordinal.card_eq_nat]
abbrev FiniteOrdinalSizeRepresentativeUnique := theorem_P108L025

theorem theorem_P108L027 (n : ℕ) (X : Type u) [Fintype X] (r : X → X → Prop) [IsWellOrder X r] :
    CardinalNumber (n : Ordinal.{u}) ∧ Cardinality X = (Fintype.card X : Cardinal.{u}) ∧
    Ordinal.type r = (Fintype.card X : Ordinal.{u}) :=
  ⟨Ordinal.isInitial_natCast n,Cardinal.mk_fintype X,Ordinal.type_fintype r⟩
abbrev FiniteCardinalityAgreesWithNatural := theorem_P108L027

theorem exercise_P108L015 (a : Cardinal.{u}) (ha : ℵ₀≤a) :
    Ordinal.omega0≤a.ord ∧ Order.IsSuccLimit a.ord :=
  ⟨Cardinal.omega0_le_ord.mpr ha,Cardinal.isSuccLimit_ord ha⟩
abbrev InfiniteCardinalIsLimitOrdinal := exercise_P108L015

theorem theorem_P108L030 (A : Type u) : Cardinality (Set A)=2^(Cardinality A) := Cardinal.mk_set
abbrev PowerSetCardinality := theorem_P108L030

theorem theorem_P108L041 (a : Cardinal.{u}) : a<2^a := Cardinal.cantor a
abbrev CardinalCantorInequality := theorem_P108L041

end Halmos.NaiveSetTheory.Section25
