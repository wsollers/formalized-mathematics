import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter04
variable {G : Type*} [Group G]

theorem example_4_1 (x : ℤ) : (∃ k : ℤ, k • (1 : ℤ) = x) ∧ ∃ k : ℤ, k • (-1 : ℤ) = x :=
  ⟨⟨x, by simp⟩, ⟨-x, by simp⟩⟩
abbrev IntegerGenerators := @example_4_1

theorem theorem_4_1 (x : G) :
    (¬ IsOfFinOrder x → Function.Injective (fun i : ℤ => x ^ i)) ∧
    (∀ i j : ℤ, x ^ i = x ^ j ↔ (orderOf x : ℤ) ∣ i - j) ∧
    (IsOfFinOrder x → ∀ y ∈ Subgroup.zpowers x, ∃ i : ℕ, i < orderOf x ∧ x ^ i = y) := by
  classical
  refine ⟨injective_zpow_iff_not_isOfFinOrder.mpr, fun _ _ => orderOf_dvd_sub_iff_zpow_eq_zpow.symm, ?_⟩
  intro hx y hy
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (hx.mem_zpowers_iff_mem_range_orderOf.mp hy)
  exact ⟨i, Finset.mem_range.mp hi, he⟩
abbrev PowerEqualityAndFiniteEnumeration := @theorem_4_1

theorem p089_l21 (x : G) (k : ℤ) (h : x ^ k = 1) : (orderOf x : ℤ) ∣ k :=
  orderOf_dvd_iff_zpow_eq_one.mpr h
abbrev OrderDividesExponent := @p089_l21

theorem p089_l18 (x : G) : Nat.card (Subgroup.zpowers x) = orderOf x := by
  rw [Nat.card_zpowers]
abbrev CardinalityOfGeneratedGroup := @p089_l18

theorem p090_l32 (x : G) (k : ℕ) (hk : 0 < k) :
    orderOf (x ^ k) = orderOf x / Nat.gcd (orderOf x) k := orderOf_pow' x hk.ne'
abbrev OrderOfPower := @p090_l32

theorem p091_l09 [Finite G] [IsCyclic G] (x : G) : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
abbrev CyclicOrderDividesCardinality := @p091_l09

theorem p091_l27 (x : G) (k : ℕ) :
    Subgroup.zpowers (x ^ k) = Subgroup.zpowers x ↔ Nat.gcd k (orderOf x) = 1 := by
  rw [← mem_zpowers_pow_iff]
  constructor
  · intro h
    rw [h]
    exact Subgroup.mem_zpowers x
  · intro h
    exact le_antisymm (Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem
      (Subgroup.mem_zpowers x) k)) (Subgroup.zpowers_le.mpr h)
abbrev PowerGeneratesCriterion := @p091_l27

theorem p092_l39 [IsCyclic G] (H : Subgroup G) : IsCyclic H := inferInstance
abbrev CyclicSubgroups := @p092_l39

theorem theorem_4_4 [Fintype G] [IsCyclic G] (d : ℕ) (hd : d ∣ Fintype.card G) :
    (Finset.univ.filter fun a : G => orderOf a = d).card = Nat.totient d :=
  IsCyclic.card_orderOf_eq_totient hd
abbrev CountElementsOfOrder := @theorem_4_4

theorem exercise_4_8_a (a : G) (ha : orderOf a = 15) :
    orderOf (a ^ 3) = 5 ∧ orderOf (a ^ 6) = 5 ∧ orderOf (a ^ 9) = 5 ∧ orderOf (a ^ 12) = 5 := by
  simp only [orderOf_pow' a (n := 3) (by decide), orderOf_pow' a (n := 6) (by decide),
    orderOf_pow' a (n := 9) (by decide), orderOf_pow' a (n := 12) (by decide), ha] <;> decide
abbrev OrderFifteenPowersA := @exercise_4_8_a

theorem exercise_4_8_b (a : G) (ha : orderOf a = 15) :
    orderOf (a ^ 5) = 3 ∧ orderOf (a ^ 10) = 3 := by
  simp only [orderOf_pow' a (n := 5) (by decide), orderOf_pow' a (n := 10) (by decide), ha] <;> decide
abbrev OrderFifteenPowersB := @exercise_4_8_b

theorem exercise_4_8_c (a : G) (ha : orderOf a = 15) :
    orderOf (a ^ 2) = 15 ∧ orderOf (a ^ 4) = 15 ∧ orderOf (a ^ 8) = 15 ∧ orderOf (a ^ 14) = 15 := by
  simp only [orderOf_pow' a (n := 2) (by decide), orderOf_pow' a (n := 4) (by decide),
    orderOf_pow' a (n := 8) (by decide), orderOf_pow' a (n := 14) (by decide), ha] <;> decide
abbrev OrderFifteenPowersC := @exercise_4_8_c

theorem exercise_4_11 (a : G) : Subgroup.zpowers a⁻¹ = Subgroup.zpowers a := by rw [Subgroup.zpowers_inv]
abbrev InverseGeneratesSameSubgroup := @exercise_4_11

theorem exercise_4_22 (h : Nat.card G = 3) : IsCyclic G := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card h
abbrev CyclicOfSizeThree := @exercise_4_22

theorem supplement_4_13 (h : Nat.card G = 5) : IsCyclic G := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact isCyclic_of_prime_card h
abbrev CyclicOfSizeFive := @supplement_4_13

theorem exercise_4_31 [Finite G] : ∃ n : ℕ, 0 < n ∧ ∀ a : G, a ^ n = 1 :=
  ⟨Nat.card G, Nat.card_pos, fun a => orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard a)⟩
abbrev CommonExponent := @exercise_4_31

theorem supplement_4_8 (a b : G) : (∃ x, x * a * x = b) ↔ ∃ c, a * b = c ^ 2 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a * x, by simp only [pow_two, mul_assoc]⟩
  · rintro ⟨c, h⟩
    refine ⟨a⁻¹ * c, ?_⟩
    apply mul_left_cancel (a := a)
    rw [h, pow_two]
    group
abbrev SandwichEquation := @supplement_4_8

end Gallian.ContemporaryAbstractAlgebra.Chapter04
