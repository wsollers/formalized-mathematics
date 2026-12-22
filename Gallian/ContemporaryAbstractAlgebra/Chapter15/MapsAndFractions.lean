import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter15

abbrev p295_l13 (R S : Type*) [NonUnitalRing R] [NonUnitalRing S] := NonUnitalRingHom R S
abbrev RingHomomorphism := @p295_l13

abbrev p295_l19 (R S : Type*) [NonUnitalRing R] [NonUnitalRing S] := R ≃+* S
abbrev RingIsomorphism := @p295_l19

theorem example_15_1 (n : ℕ) (_hn : 0 < n) :
    Function.Surjective (Int.castRingHom (ZMod n)) := ZMod.intCast_surjective
abbrev ReductionOntoResidues := @example_15_1

theorem p298_l23 {R S : Type*} [NonUnitalRing R] [NonUnitalRing S] (f : NonUnitalRingHom R S)
    (r : R) (n : ℕ) : f (n • r) = n • f r := map_nsmul f r n
abbrev MultiplesPreserved := @p298_l23

theorem p298_l28 {R S : Type*} [NonUnitalCommRing R] [NonUnitalRing S]
    (f : NonUnitalRingHom R S) (x y : R) : f x * f y = f y * f x := by
  rw [← map_mul, ← map_mul, mul_comm x y]
abbrev CommutingImages := @p298_l28

theorem p298_l33 {R S : Type*} [NonUnitalRing R] [NonUnitalRing S] (f : R ≃+* S) :
    ∃ g : S ≃+* R, ∀ x, g (f x) = x := ⟨f.symm, f.symm_apply_apply⟩
abbrev InverseRingIsomorphism := @p298_l33

theorem theorem_15_2 {R S : Type*} [NonUnitalRing R] [NonUnitalRing S] (f : NonUnitalRingHom R S) :
    f 0 = 0 ∧ (∀ a b, f a = 0 → f b = 0 → f (a - b) = 0) ∧
    ∀ a, f a = 0 → ∀ r, f (r * a) = 0 ∧ f (a * r) = 0 := by
  refine ⟨map_zero f, fun a b ha hb => ?_, fun a ha r => ?_⟩
  · rw [map_sub, ha, hb, sub_zero]
  · simp [map_mul, ha]
abbrev KernelAbsorbsBothSides := @theorem_15_2

theorem p298_l17 {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    Nonempty ((R ⧸ RingHom.ker f) ≃+* f.range) := ⟨RingHom.quotientKerEquivRange f⟩
abbrev UnitalFirstIsomorphism := @p298_l17

theorem p299_l34 {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
abbrev UnitalQuotientKernel := @p299_l34

theorem theorem_15_5 (R : Type*) [Ring R] : ∃ f : ℤ →+* R, ∀ n : ℤ, f n = n • (1 : R) :=
  ⟨Int.castRingHom R, fun n => by simp⟩
abbrev IntegersToUnitalRing := @theorem_15_5

theorem p300_l06 (m : ℕ) (_hm : 0 < m) : ∃ f : ℤ →+* ZMod m, ∀ n : ℤ, f n = (n : ZMod m) :=
  ⟨Int.castRingHom _, fun _ => rfl⟩
abbrev ResidueHomomorphism := @p300_l06

theorem theorem_15_6 (D : Type*) [CommRing D] [IsDomain D] :
    Function.Injective (algebraMap D (FractionRing D)) := IsFractionRing.injective D _
abbrev FractionFieldEmbedding := @theorem_15_6

theorem exercise_15_5 : 5 * ((4 + 1) % 5) % 10 ≠ (5 * 4 + 5 * 1) % 10 := by decide
abbrev ScalingFailsAddition := @exercise_15_5

theorem exercise_15_6 : 3 * ((1 * 1) % 4) % 12 ≠ ((3 * 1) * (3 * 1)) % 12 := by decide
abbrev ScalingFailsMultiplication := @exercise_15_6

theorem exercise_15_33 : 9 ∣ (7176825942116027211 : ℕ) ∧ ¬ 11 ∣ (7176825942116027211 : ℕ) := by decide
abbrev DivisibilityByNineNotEleven := @exercise_15_33

theorem exercise_15_34 : 99 ∣ (9897654527609805 : ℕ) := by decide
abbrev DivisibilityByNinetyNine := @exercise_15_34

end Gallian.ContemporaryAbstractAlgebra.Chapter15
