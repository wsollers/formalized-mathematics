import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter09
open scoped Pointwise
variable {G : Type*} [Group G]

abbrev p193_l17 (H : Subgroup G) := H.Normal
abbrev NormalSubgroup := @p193_l17

theorem theorem_9_1 (H : Subgroup G) :
    (∀ x : G, x • (H : Set G) = MulOpposite.op x • (H : Set G)) ↔
    ∀ a ∈ H, ∀ x : G, x * a * x⁻¹ ∈ H := by
  rw [← normal_iff_eq_cosets H]
  exact ⟨fun h => h.conj_mem, fun h => ⟨h⟩⟩
abbrev CosetsAndConjugation := @theorem_9_1

theorem example_9_1 {A : Type*} [CommGroup A] (S : Subgroup A) : S.Normal := inferInstance
abbrev AbelianSubgroupsNormal := @example_9_1

theorem example_9_2 : (Subgroup.center G).Normal := inferInstance
abbrev NormalCenter := @example_9_2

theorem example_9_3 (n : ℕ) : (alternatingGroup (Fin n)).Normal := by
  unfold alternatingGroup
  infer_instance
abbrev AlternatingNormal := @example_9_3

theorem theorem_9_2 (H : Subgroup G) [H.Normal] (a b : G) :
    Nonempty (Group (G ⧸ H)) ∧ QuotientGroup.mk' H a * QuotientGroup.mk' H b =
      QuotientGroup.mk' H (a * b) := ⟨⟨inferInstance⟩, (map_mul _ a b).symm⟩
abbrev QuotientGroupProduct := @theorem_9_2

theorem theorem_9_3 [IsCyclic (G ⧸ Subgroup.center G)] : IsMulCommutative G :=
  isMulCommutative_of_isCyclic_quotient_center_self G
abbrev CyclicCentralQuotient := @theorem_9_3

theorem theorem_9_5 {A : Type*} [CommGroup A] [Finite A] (q : ℕ) [Fact q.Prime]
    (h : q ∣ Nat.card A) : ∃ a : A, orderOf a = q := exists_prime_orderOf_dvd_card' q h
abbrev AbelianCauchy := @theorem_9_5

theorem p206_l62 {q : ℕ} [Fact q.Prime] (h : Nat.card G = q ^ 2) :
    IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq h
abbrev PrimeSquareGroupsAbelian := @p206_l62

theorem exercise_9_2 (n : ℕ) : (alternatingGroup (Fin n)).Normal := example_9_3 n
abbrev NormalAlternatingSubgroup := @exercise_9_2

theorem exercise_9_7 (H : Subgroup G) (h : H.index = 2) : H.Normal := Subgroup.normal_of_index_eq_two h
abbrev IndexTwoIsNormal := @exercise_9_7

theorem exercise_9_12 {A : Type*} [CommGroup A] (H : Subgroup A) :
    ∀ x y : A ⧸ H, x * y = y * x := fun x y => mul_comm x y
abbrev AbelianQuotient := @exercise_9_12

end Gallian.ContemporaryAbstractAlgebra.Chapter09
