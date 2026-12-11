import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Cardinal.Aleph

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_2
open Set Function
open scoped Ordinal Cardinal InitialSeg
universe u v

abbrev ordinalNumber := Ordinal.{u}
abbrev OrdinalNumber := ordinalNumber
abbrev ordinalType {α : Type u} (r : α → α → Prop) [IsWellOrder α r] := Ordinal.type r
abbrev OrderTypeOfWellOrder := @ordinalType
abbrev ordinalComparison : Ordinal.{u} → Ordinal.{u} → Prop := (· ≤ ·)
abbrev OrdinalComparison := ordinalComparison
abbrev initialOrdinal : Cardinal.{u} → Ordinal.{u} := Cardinal.ord
abbrev InitialOrdinal := initialOrdinal
abbrev countablyInfiniteOrdinal (o : Ordinal.{u}) : Prop := o.card = Cardinal.aleph0
abbrev CountablyInfiniteOrdinal := countablyInfiniteOrdinal
abbrev limitOrdinal : Ordinal.{u} → Prop := Order.IsSuccLimit
abbrev LimitOrdinal := limitOrdinal
abbrev aleph : Ordinal.{u} → Cardinal.{u} := Cardinal.aleph
abbrev AlephEnumeration := aleph
abbrev limitCardinal : Cardinal.{u} → Prop := Order.IsSuccLimit
abbrev LimitCardinal := limitCardinal
abbrev firstUncountableOrdinal : Ordinal.{u} := Ordinal.omega 1
abbrev FirstUncountableOrdinal := firstUncountableOrdinal

abbrev ordinalAddition : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} := (· + ·)
abbrev OrdinalAddition := ordinalAddition

theorem theorem_24 (o : Ordinal.{u}) : WellFoundedLT (Iio o) ∧
    typeLT (Iio o) = Ordinal.lift.{u + 1} o :=
  ⟨inferInstance, Ordinal.type_lt_Iio o⟩
abbrev OrdinalsBelowAnOrdinalHaveItsOrderType := theorem_24

theorem theorem_25 (S : Set Ordinal.{u}) : WellFoundedLT S := inferInstance
abbrev SetsOfOrdinalsAreWellOrdered := theorem_25

theorem orderTypeEquality {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    [IsWellOrder α r] [IsWellOrder β s] :
    Ordinal.type r = Ordinal.type s ↔ Nonempty (r ≃r s) := Ordinal.type_eq
abbrev OrderTypeEquality := @orderTypeEquality

theorem ordinalOrderRepresentation {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    [IsWellOrder α r] [IsWellOrder β s] :
    Ordinal.type r ≤ Ordinal.type s ↔ Nonempty (r ≼i s) := Ordinal.type_le_iff
abbrev OrdinalOrderRepresentation := @ordinalOrderRepresentation

theorem buraliForti : ¬ Small.{u} Ordinal.{u} := not_small_ordinal
abbrev BuraliFortiParadox := buraliForti

theorem initialOrdinalIsLeast (c : Cardinal.{u}) :
    IsLeast {o : Ordinal.{u} | o.card = c} c.ord := by
  refine ⟨Cardinal.card_ord c, ?_⟩
  intro o ho
  exact Cardinal.ord_le.mpr ho.ge
abbrev InitialOrdinalIsLeast := initialOrdinalIsLeast

end Kaplansky.SetTheoryAndMetricSpaces.Section3_2
