import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Tauto

noncomputable section
namespace Enderton.ElementsOfSetTheory.AppendixA

open scoped ZFSet

theorem p274_l29 (p q : Prop) : ¬(p ∧ q) ↔ ¬p ∨ ¬q := by tauto
abbrev NegatedConjunction := @p274_l29

theorem p274_l50 (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by tauto
abbrev DistributiveTruthTable := @p274_l50

theorem p275_l03 (p q : Prop) : (p → q) ↔ (¬q → ¬p) := by tauto
abbrev Contrapositive := @p275_l03

theorem p275_l09 (p q : Prop) (h : q) : (¬p → ¬q) ↔ p := by tauto
abbrev IndirectProof := @p275_l09

theorem p275_l13 (p q : Prop) : ¬(p → q) ↔ p ∧ ¬q := by tauto
abbrev CounterexampleCriterion := @p275_l13

theorem p275_l29 {A : Type*} (P : A → Prop) : (¬∀ x, P x) ↔ ∃ x, ¬P x := not_forall
abbrev NegatedQuantifiers := @p275_l29

theorem p275_l33 {A : Type*} (P : A → Prop) : (¬∃ x, P x) ↔ ∀ x, ¬P x := not_exists
abbrev NegatedExistential := @p275_l33

theorem p275_l35 {A B : Type*} (P : A → B → Prop) (h : ∃ x, ∀ y, P x y) : ∀ y, ∃ x, P x y := by
  obtain ⟨x,hx⟩ := h
  exact fun y => ⟨x,hx y⟩
abbrev UniformWitness := @p275_l35

theorem p275_l45 : (∀ y : ℝ, ∃ x, y < x) ∧ ¬ ∃ x : ℝ, ∀ y, y < x :=
  ⟨fun _ => exists_gt _, fun ⟨x,h⟩ => lt_irrefl _ (h x)⟩
abbrev NoUniformUpperReal := @p275_l45

theorem p276_l07 {a B : ZFSet} (h : a ∈ B) : a.powerset ∈ (⋃₀ B : ZFSet).powerset.powerset :=
  ZFSet.mem_powerset.mpr fun _ hc => ZFSet.mem_powerset.mpr fun _ hx =>
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_powerset.mp hc hx) h
abbrev PowerSetProof := @p276_l07

theorem p277_l25 (P : ZFSet → Prop) (t : ZFSet) : P t.powerset ↔ ∀ a : ZFSet,
    (∀ x, x ∈ a ↔ ∀ y ∈ x, y ∈ t) → P a := by
  constructor
  · intro h a ha
    have e : a = t.powerset := ZFSet.ext fun x => (ha x).trans ZFSet.mem_powerset.symm
    rwa [e]
  · exact fun h => h _ fun _ => ZFSet.mem_powerset
abbrev EliminatePowerSet := @p277_l25

theorem p277_l37 (x t : ZFSet) : x ∈ ⋃₀ t ↔ ∃ y ∈ t, x ∈ y := ZFSet.mem_sUnion
abbrev EliminateUnion := @p277_l37

end Enderton.ElementsOfSetTheory.AppendixA
