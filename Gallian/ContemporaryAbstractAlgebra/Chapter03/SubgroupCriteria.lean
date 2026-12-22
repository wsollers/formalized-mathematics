import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter03
variable {G : Type*} [Group G]

abbrev p072_l13 (A : Type*) := Cardinal.mk A
abbrev GroupCardinality := @p072_l13

abbrev p072_l19 (a : G) := orderOf a
abbrev ElementOrder := @p072_l19

abbrev p073_l25 (A : Type*) [Group A] := Subgroup A
abbrev SubgroupOf := @p073_l25

theorem theorem_3_1 (S : Set G) (hs : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S) : ∃ H : Subgroup G, (H : Set G) = S :=
  ⟨Subgroup.ofDiv S hs h, rfl⟩
abbrev OneStepSubgroupTest := @theorem_3_1

theorem example_3_4 (A : Type*) [CommGroup A] :
    ∃ H : Subgroup A, (H : Set A) = {x | x ^ 2 = 1} := by
  apply theorem_3_1 {x : A | x ^ 2 = 1} ⟨1, one_pow 2⟩
  intro x hx y hy
  change x ^ 2 = 1 at hx
  change y ^ 2 = 1 at hy
  change (x * y⁻¹) ^ 2 = 1
  rw [mul_pow, inv_pow, hx, hy, inv_one, one_mul]
abbrev InvolutionsWithIdentity := @example_3_4

theorem example_3_5 (A : Type*) [CommGroup A] :
    ∃ H : Subgroup A, (H : Set A) = Set.range (fun x : A => x ^ 2) := by
  apply theorem_3_1 (Set.range (fun x : A => x ^ 2)) ⟨1, 1, one_pow 2⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨x * y⁻¹, by simp only [mul_pow, inv_pow]⟩
abbrev SquaresSubgroup := @example_3_5

theorem theorem_3_2 (S : Set G) (hs : S.Nonempty)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S :=
  theorem_3_1 S hs fun a ha b hb => hm a ha _ (hi b hb)
abbrev TwoStepSubgroupTest := @theorem_3_2

theorem theorem_3_3 (S : Set G) (hs : S.Nonempty) (hf : S.Finite)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : ∃ H : Subgroup G, (H : Set G) = S := by
  letI : Finite S := hf
  have onto (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) : ∃ x ∈ S, a * x = b := by
    let f : S → S := fun x => ⟨a * x.1, hm a ha x.1 x.2⟩
    have hi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h : a * x.1 = a * y.1))
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hi) ⟨b, hb⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  apply theorem_3_2 S hs hm
  intro a ha
  obtain ⟨x, hx, he⟩ := onto a ha a ha
  have h1 : x = 1 := mul_left_cancel (he.trans (mul_one a).symm)
  obtain ⟨y, hy, hy1⟩ := onto a ha 1 (h1 ▸ hx)
  exact (eq_inv_of_mul_eq_one_right hy1) ▸ hy
abbrev FiniteSubgroupTest := @theorem_3_3

abbrev p076_l13 (a : G) := Subgroup.zpowers a
abbrev GeneratedSubgroup := @p076_l13

theorem theorem_3_4 (a : G) : ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ ∃ k : ℤ, a ^ k = x :=
  ⟨Subgroup.zpowers a, fun _ => Subgroup.mem_zpowers_iff⟩
abbrev PowersFormSubgroup := @theorem_3_4

abbrev p076_l20 (A : Type*) [Group A] := IsCyclic A
abbrev CyclicGroup := @p076_l20

theorem p076_l24 [IsCyclic G] : IsMulCommutative G := inferInstance
abbrev CyclicImpliesAbelian := @p076_l24

abbrev p077_l30 (A : Type*) [Group A] := Subgroup.center A
abbrev Center := @p077_l30

theorem theorem_3_5 : ∃ H : Subgroup G, ∀ a : G, a ∈ H ↔ ∀ x, a * x = x * a := by
  refine ⟨Subgroup.center G, fun a => ?_⟩
  rw [Subgroup.mem_center_iff]
  exact forall_congr' fun _ => eq_comm
abbrev CenterSubgroup := @theorem_3_5

abbrev p079_l05 (a : G) := Subgroup.centralizer ({a} : Set G)
abbrev Centralizer := @p079_l05

theorem theorem_3_6 (a : G) : ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x * a = a * x :=
  ⟨Subgroup.centralizer {a}, fun _ => Subgroup.mem_centralizer_singleton_iff⟩
abbrev CentralizerSubgroup := @theorem_3_6

theorem p079_l19 (a : G) : Subgroup.center G ≤ Centralizer a := by
  intro x hx
  exact Subgroup.mem_centralizer_singleton_iff.mpr ((Subgroup.mem_center_iff.mp hx) a).symm
abbrev CenterInEveryCentralizer := @p079_l19

theorem exercise_3_4 (x : G) : orderOf x⁻¹ = orderOf x := orderOf_inv x
abbrev InversePreservesOrder := @exercise_3_4

theorem exercise_3_9 [Finite G] (x : G) : orderOf x ≤ Nat.card G := orderOf_le_card
abbrev OrderBound := @exercise_3_9

theorem exercise_3_19 : Subgroup.center G = ⨅ a : G, Centralizer a := by
  ext x
  simp only [Subgroup.mem_center_iff, Subgroup.mem_iInf, Centralizer, p079_l05,
    Subgroup.mem_centralizer_singleton_iff]
  exact forall_congr' fun _ => eq_comm
abbrev CenterAsIntersection := @exercise_3_19

theorem exercise_3_25 (a : G) : ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x * a = a * x :=
  theorem_3_6 a
abbrev CentralizerTest := @exercise_3_25

end Gallian.ContemporaryAbstractAlgebra.Chapter03
