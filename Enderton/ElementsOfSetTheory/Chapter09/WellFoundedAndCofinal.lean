import Mathlib.Order.WellFounded
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.VonNeumann

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter09

open Relation Ordinal Cardinal
universe u
variable {A : Type u}

def p251_l13 (r : A → A → Prop) (S : Set A) (x : A) := x ∈ S ∧ ∀ y ∈ S, ¬r y x
abbrev MinimalMember := @p251_l13

theorem p251_l16 (r : A → A → Prop) : WellFounded r ↔ ∀ S : Set A, S.Nonempty → ∃ x, p251_l13 r S x :=
  WellFounded.wellFounded_iff_has_min
abbrev MinimalityCriterion := @p251_l16

theorem theorem_9A (r : A → A → Prop) : WellFounded r ↔ ¬∃ f : ℕ → A, ∀ n, r (f (n+1)) (f n) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun h ⟨f,hf⟩ => h.false ⟨f,hf⟩, fun h => ⟨fun f => h ⟨f.val,f.property⟩⟩⟩
abbrev DescendingChainCriterion := @theorem_9A

theorem theorem_9B (r : A → A → Prop) : ∃! s : A → A → Prop, IsTrans A s ∧ r ≤ s ∧
    ∀ t : A → A → Prop, IsTrans A t → r ≤ t → s ≤ t := by
  have inc : r ≤ TransGen r := fun _ _ h => .single h
  refine ⟨TransGen r, ⟨inferInstance, inc, ?_⟩, ?_⟩
  · intro t ht h
    exact transGen_minimal h
  · rintro s ⟨hs, incl, least⟩
    exact le_antisymm (least _ inferInstance inc) (transGen_minimal incl)
abbrev LeastTransitiveExtension := @theorem_9B

theorem theorem_9C {r : A → A → Prop} (h : WellFounded r) : WellFounded (TransGen r) := by
  constructor
  intro x
  refine h.induction x ?_
  intro x ih
  constructor
  intro y hy
  cases hy with
  | single t => exact ih _ t
  | tail p t => exact (ih _ t).inv p
abbrev ClosureWellFounded := @theorem_9C

theorem corollary_9D {r : A → A → Prop} (h : WellFounded r) : IsTrans A (TransGen r) ∧ ∀ x, ¬TransGen r x x :=
  ⟨inferInstance, fun x t => (theorem_9C h).asymmetric x x t t⟩
abbrev ClosureStrictOrder := @corollary_9D

theorem exercise_9_1 {r : A → A → Prop} (h : WellFounded r) : WellFounded (TransGen r) := theorem_9C h
abbrev ChoiceFreeClosure := @exercise_9_1

abbrev p264_l03 := Cardinal.IsInaccessible
abbrev Inaccessible := @p264_l03

theorem lemma_9J (a : Ordinal) : ZFSet.card (ZFSet.vonNeumann (omega0 + a)) = beth a :=
  (ZFSet.card_vonNeumann _).trans (beth_eq_preBeth a).symm
abbrev HierarchyCardinality := @lemma_9J

abbrev p267_l22 := Ordinal.cof
abbrev Cofinality := @p267_l22

theorem p267_l24 (a : Ordinal.{u}) : p267_l22.{u} 0 = 0 ∧ p267_l22 (a+1) = 1 := ⟨cof_zero, cof_add_one a⟩
abbrev CofinalityEndpoints := @p267_l24

theorem p267_l31 (a : Ordinal.{u}) : a.cof ≤ a.card ∧ omega0.{u}.cof = ℵ₀ := ⟨cof_le_card _, cof_omega0⟩
abbrev CofinalityBound := @p267_l31

def p267_l37 (c : Cardinal) := c.ord.cof = c
abbrev RegularCardinal := @p267_l37

theorem theorem_9M (a : Ordinal) : p267_l37 (aleph (a+1)) := (isRegular_aleph_add_one a).cof_ord
abbrev SuccessorAlephRegular := @theorem_9M

theorem theorem_9N {a : Ordinal} (h : Order.IsSuccLimit a) : (aleph a).ord.cof = a.cof := by
  rw [ord_aleph, cof_omega h]
abbrev CofinalityOfLimitAleph := @theorem_9N

theorem theorem_9S (o : Ordinal) : p267_l37 o.cof := cof_ord_cof o
abbrev CofinalityRegular := @theorem_9S

theorem p271_l24 {a : Cardinal} (h : ℵ₀ ≤ a) : a < (2^a : Cardinal).ord.cof := lt_cof_ord_power h one_lt_two
abbrev KonigCofinality := @p271_l24

theorem corollary_9U : (2 ^ ℵ₀ : Cardinal.{u}) ≠ aleph omega0 := by
  intro e
  have h := p271_l24 (a := aleph0.{u}) le_rfl
  rw [e, theorem_9N isSuccLimit_omega0, cof_omega0] at h
  exact lt_irrefl _ h
abbrev ContinuumNotAlephOmega := @corollary_9U

end Enderton.ElementsOfSetTheory.Chapter09
