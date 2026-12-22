import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Prod

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter10
open scoped Pointwise
variable {G H : Type*} [Group G] [Group H]

abbrev p215_l12 (A B : Type*) [Group A] [Group B] := A →* B
abbrev GroupHomomorphism := @p215_l12

abbrev p215_l22 (f : G →* H) := f.ker
abbrev Kernel := @p215_l22

theorem example_10_1 (f : G ≃* H) : Function.Bijective f ∧ f.toMonoidHom.ker = ⊥ :=
  ⟨f.bijective, f.toMonoidHom.ker_eq_bot f.injective⟩
abbrev IsomorphismKernel := @example_10_1

theorem theorem_10_1 (f : G →* H) (g : G) :
    f 1 = 1 ∧ (∀ n : ℤ, f (g ^ n) = f g ^ n) ∧ orderOf (f g) ∣ orderOf g ∧
    (∃ K : Subgroup G, (K : Set G) = {x | f x = 1}) ∧
    (∀ a b, f a = f b ↔ a • (f.ker : Set G) = b • (f.ker : Set G)) ∧
    {x | f x = f g} = g • (f.ker : Set G) := by
  refine ⟨map_one f, map_zpow f g, orderOf_map_dvd f g, ⟨f.ker, rfl⟩, ?_, ?_⟩
  · intro a b
    rw [leftCoset_eq_iff, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  · ext x
    rw [Set.mem_setOf_eq, mem_leftCoset_iff, SetLike.mem_coe, MonoidHom.mem_ker,
      map_mul, map_inv, inv_mul_eq_one, eq_comm]
abbrev ElementAndFiberLaws := @theorem_10_1

theorem p218_l52 (f : G →* H) (K : Subgroup G) :
    ∃ L : Subgroup H, (L : Set H) = f '' (K : Set G) := ⟨K.map f, rfl⟩
abbrev ImageSubgroup := @p218_l52

theorem p218_l59 (f : G →* H) (K : Subgroup H) :
    ∃ L : Subgroup G, (L : Set G) = f ⁻¹' (K : Set H) := ⟨K.comap f, rfl⟩
abbrev PreimageSubgroup := @p218_l59

theorem p219_l30 (f : G →* H) : f.ker.Normal := inferInstance
abbrev KernelNormal := @p219_l30

theorem theorem_10_3 (f : G →* H) : Nonempty ((G ⧸ f.ker) ≃* f.range) :=
  ⟨QuotientGroup.quotientKerEquivRange f⟩
abbrev FirstIsomorphism := @theorem_10_3

theorem p222_l14 [Finite G] (f : G →* H) : Nat.card f.range ∣ Nat.card G ∧ Nat.card f.range ∣ Nat.card H := by
  exact ⟨by rw [← Subgroup.index_ker f]; exact f.ker.index_dvd_card,
    ⟨f.range.index, f.range.card_mul_index.symm⟩⟩
abbrev ImageOrderDivides := @p222_l14

theorem theorem_10_4 (N : Subgroup G) [N.Normal] :
    ∃ f : G →* G ⧸ N, f.ker = N := ⟨QuotientGroup.mk' N, QuotientGroup.ker_mk' N⟩
abbrev NormalSubgroupAsKernel := @theorem_10_4

theorem exercise_10_9 (x : G × H) : x ∈ (MonoidHom.fst G H).ker ↔ x.1 = 1 := Iff.rfl
abbrev FirstProjectionKernel := @exercise_10_9

end Gallian.ContemporaryAbstractAlgebra.Chapter10
