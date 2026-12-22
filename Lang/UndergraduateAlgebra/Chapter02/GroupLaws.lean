import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter02

variable {G H : Type*} [Group G] [Group H]

theorem p030_l13 (x y : G × H) : x * y = (x.1 * y.1, x.2 * y.2) := rfl
abbrev ProductLaw := @p030_l13

theorem exercise_1_1 {a b c : G} (h : a * b = a * c) : b = c := mul_left_cancel h
abbrev CancelLeft := @exercise_1_1

theorem exercise_1_2 (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    Nat.card (G × H) = Nat.card G * Nat.card H := Nat.card_prod G H
abbrev OrderOfProduct := @exercise_1_2

theorem exercise_1_4_a {x : G} {n : ℕ} (hn : 1 ≤ n) (h : x ^ n = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ x⁻¹ = x ^ m := by
  refine ⟨n + (n - 1), hn.trans (Nat.le_add_right _ _), ?_⟩
  suffices hx : x⁻¹ * x = x ^ (n + (n - 1)) * x from mul_right_cancel hx
  rw [inv_mul_cancel, ← pow_succ, Nat.add_assoc, Nat.sub_add_cancel hn, pow_add, h, one_mul]
abbrev InverseAsPositivePower := @exercise_1_4_a

theorem exercise_1_4_b [Finite G] (x : G) : ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1 :=
  ⟨orderOf x, orderOf_pos x, pow_orderOf_eq_one x⟩
abbrev FinitePeriod := @exercise_1_4_b

theorem exercise_1_6 (h : ∀ x : G, x ^ 2 = 1) (x y : G) : x * y = y * x := by
  have hi (a : G) : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using h a)
  exact (hi (x * y)).symm.trans ((mul_inv_rev x y).trans (by rw [hi, hi]))
abbrev ExponentTwoCommutes := @exercise_1_6

theorem p040_l08 (S : Type*) : Function.Bijective (id : S → S) := Function.bijective_id
abbrev IdentityBijection := @p040_l08

theorem p040_l31 {S T U V : Type*} (f : S → T) (g : T → U) (k : U → V) :
    k ∘ (g ∘ f) = (k ∘ g) ∘ f := rfl
abbrev MappingCompositionAssociative := @p040_l31

theorem exercise_2_1 {S T : Type*} {f : S → T} {g : T → S} (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : Function.Bijective f := ⟨hl.injective, hr.surjective⟩
abbrev InverseGivesBijection := @exercise_2_1

theorem exercise_2_6 {S T : Type*} (f : S → T) (U V : Set T) :
    f ⁻¹' (U ∪ V) = f ⁻¹' U ∪ f ⁻¹' V ∧ f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V := ⟨rfl, rfl⟩
abbrev InverseImageOperations := @exercise_2_6

abbrev p045_l05 (G H : Type*) [Group G] [Group H] := G →* H
abbrev GroupHomomorphism := @p045_l05

theorem p046_l04 (f : G →* H) : f 1 = 1 := map_one f
abbrev HomPreservesUnit := @p046_l04

theorem p046_l09 (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ := map_inv f a
abbrev HomPreservesInverse := @p046_l09

theorem theorem_3_1 (f : G →* H) (h : f.ker = ⊥) :
    (∃ e : G ≃* f.range, ∀ x, (e x : H) = f x) ∧
      (Function.Surjective f → ∃ e : G ≃* H, ∀ x, e x = f x) := by
  have hi := (MonoidHom.ker_eq_bot_iff f).mp h
  have hr : Function.Injective f.rangeRestrict := fun _ _ he => hi (congrArg Subtype.val he)
  exact ⟨⟨MulEquiv.ofBijective f.rangeRestrict ⟨hr, f.rangeRestrict_surjective⟩, fun _ => rfl⟩,
    fun hs => ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩⟩
abbrev TrivialKernel := @theorem_3_1

theorem exercise_3_8 (f : G →* H) (L : Subgroup H) :
    ∃ K : Subgroup G, (K : Set G) = f ⁻¹' (L : Set H) := ⟨L.comap f, rfl⟩
abbrev PreimageSubgroup := @exercise_3_8

theorem exercise_3_10 (e : G ≃* H) (a : G) : orderOf (e a) = orderOf a :=
  orderOf_injective e.toMonoidHom e.injective a
abbrev IsomorphismPreservesPeriod := @exercise_3_10

theorem theorem_4_3 [Finite G] (L K : Subgroup G) (h : K ≤ L) (a : G) :
    Nat.card G = L.index * Nat.card L ∧ Nat.card L ∣ Nat.card G ∧
      orderOf a ∣ Nat.card G ∧ K.index = L.index * K.relIndex L := by
  refine ⟨?_, L.card_subgroup_dvd_card, orderOf_dvd_natCard a, ?_⟩
  · rw [mul_comm, L.card_mul_index]
  · rw [mul_comm, Subgroup.relIndex_mul_index h]
abbrev LagrangeAndIndices := @theorem_4_3

theorem exercise_5_2 (hp : Nat.Prime (Nat.card G)) : IsCyclic G := by
  letI : Fact (Nat.card G).Prime := ⟨hp⟩
  exact isCyclic_of_prime_card (p := Nat.card G) rfl
abbrev PrimeOrderCyclic := @exercise_5_2

end Lang.UndergraduateAlgebra.Chapter02
