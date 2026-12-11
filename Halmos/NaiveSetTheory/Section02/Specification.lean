import Mathlib.SetTheory.ZFC.Basic

/-! Specification and Russell's argument, using Mathlib's sets and Lean's logic. -/
namespace Halmos.NaiveSetTheory.Section02

universe u

theorem prose_candidate_P013L039 {α : Type u} [Nonempty α] (p : Prop) :
    (∃ _ : α, p) ↔ p := exists_const α
abbrev UnusedExistentialVariable := @prose_candidate_P013L039

theorem prose_candidate_P014L008 {α : Type u} (p : α → Prop) :
    (∃ x, p x) ↔ (∃ y, p y) := Iff.rfl
abbrev BoundVariableRenaming := @prose_candidate_P014L008

theorem axiom_P014L013 (A : ZFSet.{u}) (p : ZFSet.{u} → Prop) :
    ∃ B : ZFSet.{u}, ∀ x, x ∈ B ↔ x ∈ A ∧ p x :=
  ⟨ZFSet.sep p A, fun _ => ZFSet.mem_sep⟩
abbrev Specification := @axiom_P014L013

theorem theorem_P014L019 (A : ZFSet.{u}) (p : ZFSet.{u} → Prop)
    {B C : ZFSet.{u}} (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ p x)
    (hC : ∀ x, x ∈ C ↔ x ∈ A ∧ p x) : B = C :=
  ZFSet.ext fun x => (hB x).trans (hC x).symm
abbrev SpecificationIsUnique := @theorem_P014L019

abbrev notation_P014L026 (x A : ZFSet.{u}) : Prop := x ∉ A
abbrev Nonmembership := @notation_P014L026

abbrev prose_candidate_P014L030 (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => x ∉ x) A
abbrev RussellSubset := @prose_candidate_P014L030

theorem prose_candidate_P014L034 (A : ZFSet.{u}) : RussellSubset A ∉ A := by
  intro h
  have hn : RussellSubset A ∉ RussellSubset A := fun hm => (ZFSet.mem_sep.mp hm).2 hm
  exact hn (ZFSet.mem_sep.mpr ⟨h, hn⟩)
abbrev RussellSubsetIsOutside := @prose_candidate_P014L034

theorem prose_candidate_P014L038 (A : ZFSet.{u}) : ∃ B : ZFSet.{u}, B ∉ A :=
  ⟨RussellSubset A, RussellSubsetIsOutside A⟩
abbrev NoUniversalSet := @prose_candidate_P014L038

def definition_P015L012 (A : ZFSet.{u}) : Prop := ∀ x : ZFSet.{u}, x ∈ A
abbrev UniversalSet := @definition_P015L012

end Halmos.NaiveSetTheory.Section02
