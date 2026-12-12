import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Bounds

/-! Chapter 1, Definition 1.12 through Proposition 1.18; PDF 14–17. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def definition_1_12 (F : Type*) := Field F
abbrev FieldStructure := @definition_1_12

def field_A1 (F : Type*) [Field F] : F → F → F := (· + ·)
abbrev FieldAdditionOperation := @field_A1

theorem field_A2 {F : Type*} [Field F] (x y : F) : x + y = y + x := add_comm x y
abbrev FieldAdditionCommutative := @field_A2

theorem field_A3 {F : Type*} [Field F] (x y z : F) : (x + y) + z = x + (y + z) := add_assoc x y z
abbrev FieldAdditionAssociative := @field_A3

theorem field_A4 {F : Type*} [Field F] (x : F) : 0 + x = x := zero_add x
abbrev FieldAdditiveIdentity := @field_A4

theorem field_A5 {F : Type*} [Field F] (x : F) : x + (-x) = 0 := add_neg_cancel x
abbrev FieldAdditiveInverse := @field_A5

def field_M1 (F : Type*) [Field F] : F → F → F := (· * ·)
abbrev FieldMultiplicationOperation := @field_M1

theorem field_M2 {F : Type*} [Field F] (x y : F) : x * y = y * x := mul_comm x y
abbrev FieldMultiplicationCommutative := @field_M2

theorem field_M3 {F : Type*} [Field F] (x y z : F) : (x * y) * z = x * (y * z) := mul_assoc x y z
abbrev FieldMultiplicationAssociative := @field_M3

theorem field_M4 {F : Type*} [Field F] : (1 : F) ≠ 0 ∧ ∀ x : F, 1 * x = x :=
  ⟨one_ne_zero, one_mul⟩
abbrev FieldNonzeroMultiplicativeIdentity := @field_M4

theorem field_M5 {F : Type*} [Field F] {x : F} (hx : x ≠ 0) : x * (1 / x) = 1 := by
  simp [hx]
abbrev FieldMultiplicativeInverse := @field_M5

theorem field_D {F : Type*} [Field F] (x y z : F) : x * (y + z) = x * y + x * z := mul_add x y z
abbrev FieldDistributiveLaw := @field_D

theorem remark_1_13a {F : Type*} [Field F] (x y z : F) :
    x - y = x + (-y) ∧ x / y = x * (1 / y) ∧
    x + y + z = (x + y) + z ∧ x * y * z = (x * y) * z ∧
    x ^ 2 = x * x ∧ x ^ 3 = x * x * x ∧
    2 * x = x + x ∧ 3 * x = x + x + x := by
  refine ⟨sub_eq_add_neg x y, ?_, rfl, rfl, pow_two x, ?_, two_mul x, ?_⟩
  · simp [div_eq_mul_inv]
  · ring
  · ring
abbrev FieldArithmeticNotation := @remark_1_13a

@[reducible] def remark_1_13b : Field ℚ := inferInstance
abbrev RationalsFormAField := @remark_1_13b

theorem proposition_1_14a {F : Type*} [AddCommGroup F] {x y z : F}
    (h : x + y = x + z) : y = z := add_left_cancel h
abbrev AdditiveCancellation := @proposition_1_14a

theorem proposition_1_14b {F : Type*} [AddCommGroup F] {x y : F}
    (h : x + y = x) : y = 0 := by
  exact add_left_cancel (h.trans (add_zero x).symm)
abbrev AdditiveIdentityUnique := @proposition_1_14b

theorem proposition_1_14c {F : Type*} [AddCommGroup F] {x y : F}
    (h : x + y = 0) : y = -x := by
  exact add_left_cancel (h.trans (add_neg_cancel x).symm)
abbrev AdditiveInverseUnique := @proposition_1_14c

theorem proposition_1_14d {F : Type*} [AddCommGroup F] (x : F) : -(-x) = x := neg_neg x
abbrev NegationIsInvolutive := @proposition_1_14d

theorem proposition_1_15a {F : Type*} [CommGroupWithZero F] {x y z : F}
    (hx : x ≠ 0) (h : x * y = x * z) : y = z := mul_left_cancel₀ hx h
abbrev NonzeroMultiplicativeCancellation := @proposition_1_15a

theorem proposition_1_15b {F : Type*} [CommGroupWithZero F] {x y : F}
    (hx : x ≠ 0) (h : x * y = x) : y = 1 :=
  mul_left_cancel₀ hx (h.trans (mul_one x).symm)
abbrev MultiplicativeIdentityUnique := @proposition_1_15b

theorem proposition_1_15c {F : Type*} [CommGroupWithZero F] {x y : F}
    (hx : x ≠ 0) (h : x * y = 1) : y = 1 / x := by
  apply mul_left_cancel₀ hx
  simpa [hx] using h
abbrev NonzeroMultiplicativeInverseUnique := @proposition_1_15c

theorem proposition_1_15d {F : Type*} [CommGroupWithZero F] {x : F}
    (_hx : x ≠ 0) : 1 / (1 / x) = x := by simp
abbrev ReciprocalIsInvolutive := @proposition_1_15d

theorem proposition_1_16a {F : Type*} [Field F] (x : F) : 0 * x = 0 := zero_mul x
abbrev MultiplicationByZero := @proposition_1_16a

theorem proposition_1_16b {F : Type*} [Field F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := mul_ne_zero hx hy
abbrev ProductOfNonzeroElementsIsNonzero := @proposition_1_16b

theorem proposition_1_16c {F : Type*} [Field F] (x y : F) :
    (-x) * y = -(x * y) ∧ -(x * y) = x * (-y) := ⟨neg_mul x y, (mul_neg x y).symm⟩
abbrev NegationCommutesWithMultiplication := @proposition_1_16c

theorem proposition_1_16d {F : Type*} [Field F] (x y : F) : (-x) * (-y) = x * y := neg_mul_neg x y
abbrev ProductOfNegatives := @proposition_1_16d

def definition_1_17 (F : Type*) [Field F] [LinearOrder F] : Prop := IsStrictOrderedRing F
abbrev OrderedFieldCompatibility := @definition_1_17

theorem orderedField_i {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) {y z : F} (h : y < z) : x + y < x + z := by
  simpa only [add_comm] using (add_lt_add_left h x)
abbrev OrderedFieldAdditionPreservesStrictOrder := @orderedField_i

theorem orderedField_ii {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y : F} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := mul_pos hx hy
abbrev OrderedFieldPositiveProduct := @orderedField_ii

def definition_1_17_positive {F : Type*} [Zero F] [LT F] (x : F) : Prop := 0 < x
abbrev PositiveElement := @definition_1_17_positive

def definition_1_17_negative {F : Type*} [Zero F] [LT F] (x : F) : Prop := x < 0
abbrev NegativeElement := @definition_1_17_negative

theorem example_1_17 : OrderedFieldCompatibility ℚ := by
  change IsStrictOrderedRing ℚ
  infer_instance
abbrev RationalsFormAnOrderedField := @example_1_17

theorem claim_P016L062 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) : 0 ≤ x ^ 2 := sq_nonneg x
abbrev OrderedFieldSquaresAreNonnegative := @claim_P016L062

theorem proposition_1_18a {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) : (0 < x ↔ -x < 0) ∧ (x < 0 ↔ 0 < -x) := by
  simp
abbrev NegationReversesSign := @proposition_1_18a

theorem proposition_1_18b {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y z : F} (hx : 0 < x) (hyz : y < z) : x * y < x * z := mul_lt_mul_of_pos_left hyz hx
abbrev PositiveMultiplicationPreservesStrictOrder := @proposition_1_18b

theorem proposition_1_18c {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y z : F} (hx : x < 0) (hyz : y < z) : x * z < x * y := mul_lt_mul_of_neg_left hyz hx
abbrev NegativeMultiplicationReversesStrictOrder := @proposition_1_18c

theorem proposition_1_18d {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x : F} (hx : x ≠ 0) : 0 < x ^ 2 ∧ (0 : F) < 1 := ⟨sq_pos_of_ne_zero hx, zero_lt_one⟩
abbrev NonzeroSquaresAndOneArePositive := @proposition_1_18d

theorem proposition_1_18e {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y : F} (hx : 0 < x) (hxy : x < y) : 0 < 1 / y ∧ 1 / y < 1 / x :=
  ⟨one_div_pos.mpr (lt_trans hx hxy), one_div_lt_one_div_of_lt hx hxy⟩
abbrev ReciprocalReversesPositiveStrictOrder := @proposition_1_18e

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
