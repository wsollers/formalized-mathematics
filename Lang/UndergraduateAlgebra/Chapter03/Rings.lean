import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter03

variable {R S : Type*} [Ring R] [Ring S]

abbrev p098_l06 (D : Type*) [CommRing D] := IsDomain D
abbrev IntegralRing := @p098_l06

theorem p098_l14 (K : Type*) [Field K] : IsDomain ℤ ∧ IsDomain K := ⟨inferInstance, inferInstance⟩
abbrev IntegerAndFieldDomains := @p098_l14

theorem exercise_1_3 {D : Type*} [CommRing D] [IsDomain D] {a b c : D}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := mul_left_cancel₀ ha h
abbrev DomainCancellation := @exercise_1_3

theorem exercise_1_4 {D : Type*} [CommRing D] [IsDomain D] {a : D} (ha : a ≠ 0) :
    Function.Injective (fun x => a * x) := fun _ _ => exercise_1_3 ha
abbrev MultiplyInjectively := @exercise_1_4

theorem exercise_1_5 (D : Type*) [CommRing D] [IsDomain D] [Finite D] : IsField D :=
  Finite.isField_of_domain D
abbrev FiniteDomainIsField := @exercise_1_5

theorem exercise_1_7 {x : R} (hx : IsNilpotent x) : IsUnit (1 + x) ∧ IsUnit (1 - x) :=
  ⟨hx.isUnit_one_add, hx.isUnit_one_sub⟩
abbrev NilpotentPerturbations := @exercise_1_7

theorem exercise_2_1 {K : Type*} [Field K] (I : Ideal K) : I = ⊥ ∨ I = ⊤ := I.eq_bot_or_top
abbrev FieldIdeals := @exercise_2_1

theorem exercise_2_5 (a : R) : ∃ I : Ideal R, ∀ x, x ∈ I ↔ x * a = 0 := by
  let I : Ideal R :=
    { carrier := {x | x * a = 0}
      zero_mem' := zero_mul a
      add_mem' := fun {x y} hx hy => by
        change (x + y) * a = 0
        rw [add_mul, show x * a = 0 from hx, show y * a = 0 from hy, add_zero]
      smul_mem' := fun c x hx => by
        change c * x * a = 0
        rw [mul_assoc, show x * a = 0 from hx, mul_zero] }
  exact ⟨I, fun _ => Iff.rfl⟩
abbrev LeftAnnihilator := @exercise_2_5

theorem exercise_2_7_a {D : Type*} [CommRing D] (I J : Ideal D) : I * J ≤ I ⊓ J := Ideal.mul_le_inf
abbrev ProductInIntersection := @exercise_2_7_a

abbrev p102_l05 (R S : Type*) [Ring R] [Ring S] := R →+* S
abbrev RingHomomorphism := @p102_l05

theorem p102_l13 (f : R →+* S) : (∀ x, x ∈ RingHom.ker f ↔ f x = 0) ∧ (RingHom.ker f).IsTwoSided :=
  ⟨fun _ => RingHom.mem_ker, inferInstance⟩
abbrev KernelTwoSided := @p102_l13

theorem theorem_3_1 (f : R →+* S) : ∃ e : R ⧸ RingHom.ker f ≃+* f.range,
    ∀ x, (e (Ideal.Quotient.mk (RingHom.ker f) x) : S) = f x :=
  ⟨RingHom.quotientKerEquivRange f, fun _ => rfl⟩
abbrev QuotientByKernel := @theorem_3_1

theorem theorem_3_4 {D : Type*} [CommRing D] (I : Ideal D) :
    (I.IsMaximal → I.IsPrime) ∧ (I.IsPrime ↔ IsDomain (D ⧸ I)) ∧
      (I.IsMaximal ↔ IsField (D ⧸ I)) :=
  ⟨fun h => h.isPrime, (Ideal.Quotient.isDomain_iff_prime I).symm,
    Ideal.Quotient.maximal_ideal_iff_isField_quotient I⟩
abbrev PrimeAndMaximalQuotients := @theorem_3_4

theorem exercise_3_1 (f : R →+* S) : ∃ T : Subring S, (T : Set S) = Set.range f := ⟨f.range, rfl⟩
abbrev ImageSubring := @exercise_3_1

theorem exercise_3_6 {K : Type*} [Field K] [Fintype K] (x : K) :
    (x ≠ 0 → x ^ (Fintype.card K - 1) = 1) ∧ x ^ Fintype.card K = x :=
  ⟨FiniteField.pow_card_sub_one_eq_one x, FiniteField.pow_card x⟩
abbrev PowersInFiniteFields := @exercise_3_6

theorem exercise_3_18 {D : Type*} [CommRing D] {I : Ideal D} : I.IsMaximal → I.IsPrime := (theorem_3_4 I).1
abbrev MaximalImpliesPrime := @exercise_3_18

theorem exercise_3_19_a {D : Type*} [CommRing D] (I : Ideal D) : I.IsPrime ↔ IsDomain (D ⧸ I) :=
  (theorem_3_4 I).2.1
abbrev DomainQuotient := @exercise_3_19_a

theorem exercise_3_19_b {D : Type*} [CommRing D] (I : Ideal D) : I.IsMaximal ↔ IsField (D ⧸ I) :=
  (theorem_3_4 I).2.2
abbrev FieldQuotient := @exercise_3_19_b

theorem exercise_3_20 {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) :
    (x + y) ^ p = x ^ p + y ^ p := add_pow_char x y p
abbrev FrobeniusAddition := @exercise_3_20

theorem exercise_3_24 {D : Type*} [CommRing D] (f g : D →+ D)
    (hf : ∀ x y, f (x * y) = f x * y + x * f y)
    (hg : ∀ x y, g (x * y) = g x * y + x * g y) :
    let b := f.comp g - g.comp f
    ∀ x y, b (x * y) = b x * y + x * b y := by
  intro b x y
  change f (g (x * y)) - g (f (x * y)) = (f (g x) - g (f x)) * y + x * (f (g y) - g (f y))
  rw [hg, hf x y, map_add, map_add, hf, hf, hg, hg]
  ring
abbrev CommutatorOfDerivations := @exercise_3_24

theorem exercise_4_1 {D K L : Type*} [CommRing D] [IsDomain D] [Field K] [Field L]
    [Algebra D K] [IsFractionRing D K] (f : D →+* L) (hf : Function.Injective f) :
    ∃! g : K →+* L, ∀ x, g (algebraMap D K x) = f x :=
  ⟨IsFractionRing.lift hf, fun x => IsFractionRing.lift_algebraMap hf x,
    fun _ h => (IsFractionRing.lift_unique hf h).symm⟩
abbrev UniqueFractionFieldExtension := @exercise_4_1

theorem p096_l04 {S : Type*} (f g : S → R) (x : S) :
    (f + g) x = f x + g x ∧ (f * g) x = f x * g x := ⟨rfl, rfl⟩
abbrev FunctionRingOperations := @p096_l04

theorem p097_l13 (x y : R) : -x * y = -(x * y) := neg_mul x y
abbrev NegateFirstFactor := @p097_l13

theorem p097_l16 (x y : R) : -x * -y = x * y := neg_mul_neg x y
abbrev NegateBothFactors := @p097_l16

theorem p098_l19 (x y z : Rˣ) : (x * y) * z = x * (y * z) ∧ 1 * x = x ∧ x * 1 = x ∧
    x⁻¹ * x = 1 ∧ x * x⁻¹ = 1 :=
  ⟨mul_assoc x y z, one_mul x, mul_one x, inv_mul_cancel x, mul_inv_cancel x⟩
abbrev UnitGroupLaws := @p098_l19

theorem p098_l24 {K : Type*} [Field K] (x : K) : IsUnit x ↔ x ≠ 0 := isUnit_iff_ne_zero
abbrev FieldUnits := @p098_l24

theorem p106_l29 (R : Type*) [Ring R] (m n : ℤ) : ((m * n : ℤ) : R) = (m : R) * n := Int.cast_mul m n
abbrev SignedIntegerProducts := @p106_l29

theorem p114_l08 {D : Type*} [CommRing D] {a b c d x y z w : D}
    (h : a * y = x * b) (k : c * w = z * d) : a * c * (y * w) = x * z * (b * d) := by
  rw [mul_mul_mul_comm a c y w, h, k, mul_mul_mul_comm x b z d]
abbrev FractionProductWellDefined := @p114_l08

end Lang.UndergraduateAlgebra.Chapter03
