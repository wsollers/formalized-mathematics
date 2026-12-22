import Mathlib.ModelTheory.Syntax
import Mathlib.SetTheory.ZFC.Ordinal

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter01

open FirstOrder

abbrev item_1_1_1 (A : Type*) := List A
abbrev Expression := @item_1_1_1

abbrev item_1_1_1_text (A : Type*) := List (item_1_1_1 A)
abbrev Text := @item_1_1_1_text

structure item_1_1_1_language (A : Type*) where
  expressions : Set (item_1_1_1 A)
  texts : Set (item_1_1_1_text A)
abbrev DistinguishedLanguage := @item_1_1_1_language

abbrev item_1_2_2 (L : Language) (X : Type*) := L.Term X
abbrev FirstOrderTerm := @item_1_2_2

abbrev item_1_2_3 (L : Language) (X : Type*) := L.Formula X
abbrev FirstOrderFormula := @item_1_2_3

theorem item_1_3_2 (x : ZFSet) : x ∉ (∅ : ZFSet) := ZFSet.notMem_empty x
abbrev EmptyInterpretation := @item_1_3_2

theorem item_1_3_3 (x y : ZFSet) : (∀ z, z ∈ x ↔ z ∈ y) ↔ x = y :=
  ⟨ZFSet.ext, fun e => by rw [e]; exact fun _ => Iff.rfl⟩
abbrev ExtensionalTranslation := @item_1_3_3

theorem item_1_3_4 (u v : ZFSet) : ∃ x : ZFSet, ∀ z, z ∈ x ↔ z = u ∨ z = v :=
  ⟨{u,v}, fun _ => ZFSet.mem_pair⟩
abbrev PairTranslation := @item_1_3_4

theorem item_1_3_5_reading (x : ZFSet) : (∀ y z : ZFSet, ((z ∈ y ∧ y ∈ x) → z ∈ x) ∧ (y ∈ x → y ∉ y)) ↔
    x.IsTransitive := by
  exact ⟨fun h => ZFSet.isTransitive_iff_mem_trans.mpr (fun {z y} a b => (h y z).1 ⟨a,b⟩),
    fun h y _ => ⟨fun t => h.mem_trans t.1 t.2, fun _ => ZFSet.mem_irrefl y⟩⟩
abbrev TransitivityAsWritten := @item_1_3_5_reading

theorem item_1_3_6 (y z : ZFSet) : (∀ _ : ZFSet, y ∈ z) ↔ y ∈ z := ⟨fun h => h ∅, fun h _ => h⟩
abbrev VacuousQuantifier := @item_1_3_6

theorem item_1_3_7 (x y z : ZFSet) : x = ZFSet.prod y z ↔ ∀ t, t ∈ x ↔ ∃ a ∈ y, ∃ b ∈ z, t = ZFSet.pair a b :=
  ⟨fun e => by rw [e]; exact fun _ => ZFSet.mem_prod, fun h => ZFSet.ext fun t => (h t).trans ZFSet.mem_prod.symm⟩
abbrev CartesianProductReading := @item_1_3_7

theorem item_1_3_12 (x y : ℕ) : x < y ↔ ∃ z : ℕ, y = (x+z)+1 := by
  constructor
  · exact fun h => ⟨y-x-1, by omega⟩
  · rintro ⟨z,e⟩; omega
abbrev ArithmeticOrder := @item_1_3_12

theorem item_1_3_13 (x y : ℕ) : x ∣ y ↔ ∃ z, y = x*z := Iff.rfl
abbrev ArithmeticDivisibility := @item_1_3_13

end Manin.ACourseInLogicForMathematicians.Chapter01
