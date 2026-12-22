import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.List.Basic

noncomputable section
variable {G H : Type*} [Group G] [Group H]
namespace Gorodentsev.Algebra1.Chapter12

theorem exercise_12_1 {L : Type*} [Group L] (f : G →* H) (g : H →* L) :
    ∃ u : G →* L, ∀ x, u x = g (f x) := ⟨g.comp f, fun _ => rfl⟩
abbrev CompositeGroupMap := @exercise_12_1

theorem p296_l04 {f g h : G} (h₁ : f * g = 1) (h₂ : g * h = 1) : f = h := by
  calc
    f = f * (g * h) := by rw [h₂, mul_one]
    _ = h := by rw [← mul_assoc, h₁, one_mul]
abbrev UniqueInverse := @p296_l04

theorem exercise_12_2 (xs : List G) : xs.prod⁻¹ = (xs.map fun x => x⁻¹).reverse.prod :=
  List.prod_inv_reverse xs
abbrev InverseOfWord := @exercise_12_2

theorem corollary_12_1 (f : G →* H) : Function.Injective f ↔ f.ker = ⊥ := f.ker_eq_bot_iff.symm
abbrev KernelCriterion := @corollary_12_1

theorem exercise_12_19 {x g : G} (h : x * g⁻¹ = x) : g = 1 :=
  inv_eq_one.mp (mul_left_cancel (h.trans (mul_one x).symm))
abbrev FreeRegularAction := @exercise_12_19

abbrev p316_l24 (K : Subgroup G) := K.index
abbrev SubgroupIndex := @p316_l24

theorem theorem_12_3 [Finite G] (K : Subgroup G) : Nat.card K ∣ Nat.card G := K.card_subgroup_dvd_card
abbrev Lagrange := @theorem_12_3

theorem corollary_12_3 [Finite G] (g : G) : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
abbrev ElementOrderDivides := @corollary_12_3

end Gorodentsev.Algebra1.Chapter12
