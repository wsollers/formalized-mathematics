import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Subgroup.Center

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter06
variable {G H K : Type*} [Group G] [Group H] [Group K]

abbrev p138_l05 (A B : Type*) [Group A] [Group B] := A ≃* B
abbrev GroupIsomorphism := @p138_l05

theorem theorem_6_1 : ∃ H : Subgroup (Equiv.Perm G), Nonempty (G ≃* H) := by
  let f := MulAction.toPermHom G G
  have hi : Function.Injective f := by
    intro a b h
    have he : a * 1 = b * 1 := congrArg (fun σ : Equiv.Perm G => σ 1) h
    simpa using he
  exact ⟨f.range, ⟨MonoidHom.ofInjective hi⟩⟩
abbrev RegularPermutationRepresentation := @theorem_6_1

theorem p143_l43 (f : G ≃* H) : f 1 = 1 := map_one f
abbrev IdentityPreserved := @p143_l43

theorem p143_l45 (f : G ≃* H) (a : G) (n : ℤ) : f (a ^ n) = f a ^ n := map_zpow f a n
abbrev IntegerPowersPreserved := @p143_l45

theorem p143_l47 (f : G ≃* H) (a b : G) :
    a * b = b * a ↔ f a * f b = f b * f a := by
  rw [← map_mul, ← map_mul, f.injective.eq_iff]
abbrev CommutationReflected := @p143_l47

theorem p143_l51 (f : G ≃* H) (x : G) : orderOf (f x) = orderOf x := f.orderOf_eq x
abbrev OrderPreserved := @p143_l51

abbrev p145_l03 (A : Type*) [Group A] := MulAut A
abbrev Automorphisms := @p145_l03

abbrev p145_l22 (a : G) := MulAut.conj a
abbrev InnerAutomorphism := @p145_l22

theorem theorem_6_4 (A : Type*) [Group A] : Nonempty (Group (MulAut A)) ∧
    Nonempty (Group ((MulAut.conj : A →* MulAut A).range)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩
abbrev AutomorphismGroups := @theorem_6_4

theorem exercise_6_6 (f : G ≃* H) (g : H ≃* K) : Nonempty (G ≃* K) := ⟨f.trans g⟩
abbrev IsomorphismTransitivity := @exercise_6_6

theorem exercise_6_15 (A : Type*) [Group A] : Nonempty (Group (MulAut A)) ∧
    Nonempty (Group ((MulAut.conj : A →* MulAut A).range)) := theorem_6_4 A
abbrev AutomorphismGroupStructures := @exercise_6_15

theorem exercise_6_21 (f : G ≃* H) : ∃ g : H ≃* G, ∀ x, g (f x) = x :=
  ⟨f.symm, f.symm_apply_apply⟩
abbrev InverseIsomorphism := @exercise_6_21

theorem exercise_6_22 (f : G ≃* H) (S : Subgroup G) :
    ∃ T : Subgroup H, (T : Set H) = f '' (S : Set G) :=
  ⟨S.map f.toMonoidHom, rfl⟩
abbrev ImageSubgroup := @exercise_6_22

end Gallian.ContemporaryAbstractAlgebra.Chapter06
