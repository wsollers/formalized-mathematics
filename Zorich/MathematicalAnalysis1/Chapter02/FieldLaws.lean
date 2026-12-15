import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

-- 56:26-59:17 definition RealModel | Field, linear order and ordered ring instances supply I–III; IV separates two inhabited sets.
def definition_2_1_1 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ X Y : Set K, X.Nonempty → Y.Nonempty → (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) →
    ∃ c, c ∈ upperBounds X ∧ c ∈ lowerBounds Y

-- 57:4-20 property AdditionLaws | I.1–4: two-sided zero, negatives, reassociation and interchange.
theorem addition_2_1 (x y z : ℝ) :
    (x + 0 = x ∧ 0 + x = x) ∧ (x + -x = 0 ∧ -x + x = 0) ∧
    x + (y + z) = (x + y) + z ∧ x + y = y + x :=
  ⟨⟨add_zero _, zero_add _⟩, ⟨add_neg_cancel _, neg_add_cancel _⟩,
    (add_assoc _ _ _).symm, add_comm _ _⟩

-- 57:21-26 definition AdditiveStructures | Group and abelian group for addition; the reals have both structures.
abbrev p057_l21 : AddGroup ℝ × AddCommGroup ℝ := (inferInstance, inferInstance)

-- 57:27-58:15 property MultiplicationLaws | II.1–4: nonzero identity, reciprocal off zero, associativity and commutativity.
theorem multiplication_2_1 (x y z : ℝ) :
    (1 : ℝ) ≠ 0 ∧ (x * 1 = x ∧ 1 * x = x) ∧
    (x ≠ 0 → x * x⁻¹ = 1 ∧ x⁻¹ * x = 1) ∧
    x * (y * z) = x * y * z ∧ x * y = y * x :=
  ⟨one_ne_zero, ⟨mul_one _, one_mul _⟩, fun h => ⟨mul_inv_cancel₀ h, inv_mul_cancel₀ h⟩,
    (mul_assoc _ _ _).symm, mul_comm _ _⟩

-- 58:16-17 claim NonzeroGroup | The multiplicative group of units represents exactly the nonzero elements.
theorem p058_l16 : Nonempty (CommGroup ℝˣ) ∧ ∀ x : ℝ, IsUnit x ↔ x ≠ 0 :=
  ⟨⟨inferInstance⟩, fun _ => isUnit_iff_ne_zero⟩

-- 58:18-23 property BothDistributions | I–II: multiplication distributes from either side.
theorem distribution_2_1 (x y z : ℝ) :
    (x + y) * z = x*z + y*z ∧ z * (x + y) = z*x + z*y :=
  ⟨add_mul _ _ _, mul_add _ _ _⟩

-- 58:24-25 definition RealField | The field structure.
abbrev p058_l24 : Field ℝ := inferInstance

-- 58:26-33 property OrderLaws | III.0–3: reflexivity, antisymmetry, transitivity and totality.
theorem order_2_1 (x y z : ℝ) :
    x ≤ x ∧ (x ≤ y → y ≤ x → x = y) ∧ (x ≤ y → y ≤ z → x ≤ z) ∧ (x ≤ y ∨ y ≤ x) :=
  ⟨le_rfl, le_antisymm, le_trans, le_total _ _⟩

-- 58:34-59:6 definition RealOrders | The partial order and its linear structure.
abbrev p058_l34 : PartialOrder ℝ × LinearOrder ℝ := (inferInstance, inferInstance)

-- 59:7-12 property OrderedOperations | I–III and II–III: translation and nonnegative products.
theorem p059_l07 (x y z : ℝ) :
    (x ≤ y → x+z ≤ y+z) ∧ (0 ≤ x → 0 ≤ y → 0 ≤ x*y) :=
  ⟨fun h => add_le_add_left h z, mul_nonneg⟩

-- 59:13-17 property Separation | IV in the standard model, using the supremum of the lower set.
theorem completeness_2_1 : definition_2_1_1 ℝ := by
  intro X Y hx hy h
  obtain ⟨y, hy⟩ := hy
  have b : BddAbove X := ⟨y, fun _ hx => h _ hx y hy⟩
  exact ⟨sSup X, fun _ hx => le_csSup b hx, fun _ hz => csSup_le hx fun _ hw => h _ hw _ hz⟩

-- 59:36-60:11 definition RealIsomorphism | Arithmetic and order preserving equivalence of two models.
abbrev p059_l36 (K L : Type*) [Field K] [LinearOrder K] [Field L] [LinearOrder L] :=
  K ≃+*o L

variable (x y z w : ℝ)

-- 60:26-29 claim UniqueZero | a.1: a right identity for addition must be zero.
theorem consequence_2_1_a_1 (h : ∀ y, y + x = y) : x = 0 := by simpa using h 0

-- 60:30-36 claim UniqueNegative | a.2: additive inverse uniqueness.
theorem consequence_2_1_a_2 : ∃! y, x + y = 0 :=
  ⟨-x, add_neg_cancel x, fun _ h => by linarith⟩

-- 61:4-35 claim SolveAddition | a.3: subtraction gives exactly the solution.
theorem consequence_2_1_a_3 : (x + z = y ↔ z = y + -x) ∧ y + -x = y - x :=
  ⟨by constructor <;> intro h <;> linarith, (sub_eq_add_neg _ _).symm⟩

-- 61:37-37 claim UniqueOne | b.1: uniqueness of the multiplicative identity.
theorem consequence_2_1_b_1 (h : ∀ y, y * x = y) : x = 1 := by simpa using h 1

-- 61:38-38 claim UniqueReciprocal | b.2: uniqueness of a reciprocal.
theorem consequence_2_1_b_2 (hx : x ≠ 0) : ∃! y, x * y = 1 :=
  ⟨x⁻¹, mul_inv_cancel₀ hx, fun y h => mul_left_cancel₀ hx (h.trans (mul_inv_cancel₀ hx).symm)⟩

-- 61:39-42 claim SolveProduct | b.3: divide by the nonzero coefficient.
theorem consequence_2_1_b_3 (hx : x ≠ 0) : x * z = y ↔ z = y * x⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff hx, mul_comm]

-- 61:46-61 claim AbsorbingZero | c.1: either zero factor annihilates.
theorem consequence_2_1_c_1 : x * 0 = 0 ∧ 0 * x = 0 := ⟨mul_zero _, zero_mul _⟩

-- 61:62-62 claim NonzeroReciprocal | Reciprocation preserves nonvanishing.
theorem p061_l62 : x ≠ 0 → x⁻¹ ≠ 0 := inv_ne_zero

-- 61:63-62:6 claim ZeroProduct | c.2: no zero divisors.
theorem consequence_2_1_c_2 : x*y = 0 → x = 0 ∨ y = 0 := mul_eq_zero.mp

-- 62:7-11 claim NegativeFactor | c.3: multiply by negative one.
theorem consequence_2_1_c_3 : -x = (-1)*x := (neg_one_mul _).symm

-- 62:12-15 claim TwiceNegative | c.4: opposite of the opposite.
theorem consequence_2_1_c_4 : (-1)*(-x) = x := by simp

-- 62:16-34 claim SquareNegation | c.5: the square is unchanged by negation.
theorem consequence_2_1_c_5 : (-x)*(-x) = x*x := neg_mul_neg _ _

-- 62:36-39 definition StrictComparison | Strict comparison is weak comparison without equality; reverse notation.
theorem p062_l36 : (x < y ↔ x ≤ y ∧ x ≠ y) ∧ (x ≤ y ↔ y ≥ x) ∧ (x < y ↔ y > x) :=
  ⟨lt_iff_le_and_ne, Iff.rfl, Iff.rfl⟩

-- 62:40-46 claim ExclusiveTrichotomy | d.1: precisely one of three comparisons.
theorem consequence_2_1_d_1 :
    (x < y ∨ x = y ∨ y < x) ∧ (x < y → x ≠ y ∧ ¬ y < x) ∧ (y < x → x ≠ y) :=
  ⟨lt_trichotomy _ _, fun h => ⟨h.ne, not_lt.mpr h.le⟩, fun h => h.ne'⟩

-- 62:47-63:12 claim MixedTransitivity | d.2: either link may be strict.
theorem consequence_2_1_d_2 :
    (x < y → y ≤ z → x < z) ∧ (x ≤ y → y < z → x < z) :=
  ⟨lt_of_lt_of_le, lt_of_le_of_lt⟩

-- 63:18-36 claim OrderedSums | e.1: strict translation, negating a positive, weak and mixed sums.
theorem consequence_2_1_e_1 :
    (x < y → x+z < y+z) ∧ (0 < x → -x < 0) ∧
    (x ≤ y → z ≤ w → x+z ≤ y+w) ∧ (x ≤ y → z < w → x+z < y+w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

-- 63:37-64:36 claim SignedProducts | e.2: the three sign rules and both senses of strict scaling.
theorem consequence_2_1_e_2 :
    (0 < x → 0 < y → 0 < x*y) ∧ (x < 0 → y < 0 → 0 < x*y) ∧
    (x < 0 → 0 < y → x*y < 0) ∧ (x < y → 0 < z → x*z < y*z) ∧
    (x < y → z < 0 → y*z < x*z) :=
  ⟨mul_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
    mul_lt_mul_of_pos_right, mul_lt_mul_of_neg_right⟩

-- 64:37-39 exercise WeakProducts | Weak versions, allowing equality in either or both premises.
theorem p064_l37 :
    (0 ≤ x → 0 ≤ y → 0 ≤ x*y) ∧ (x ≤ 0 → y ≤ 0 → 0 ≤ x*y) ∧
    (x ≤ 0 → 0 ≤ y → x*y ≤ 0) ∧ (x ≤ y → 0 ≤ z → x*z ≤ y*z) ∧
    (x ≤ y → z ≤ 0 → y*z ≤ x*z) :=
  ⟨mul_nonneg, mul_nonneg_of_nonpos_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_le_mul_of_nonneg_right, mul_le_mul_of_nonpos_right⟩

-- 64:40-48 claim OnePositive | e.3: positivity of unity.
theorem consequence_2_1_e_3 : (0 : ℝ) < 1 := zero_lt_one

-- 64:49-61 claim ReciprocalOrder | e.4: inversion preserves positivity and reverses order there.
theorem consequence_2_1_e_4 (hx : 0 < x) : 0 < x⁻¹ ∧ (x < y → 0 < y⁻¹ ∧ y⁻¹ < x⁻¹) :=
  ⟨inv_pos.mpr hx, fun h => ⟨inv_pos.mpr (hx.trans h), (inv_lt_inv₀ (hx.trans h) hx).mpr h⟩⟩

-- 64:62-65:6 definition Signs | Positive and negative numbers as open rays.
abbrev p064_l62 := (Ioi (0 : ℝ), Iio (0 : ℝ))

abbrev RealModel := @definition_2_1_1
abbrev AdditionLaws := @addition_2_1
abbrev AdditiveStructures := @p057_l21
abbrev MultiplicationLaws := @multiplication_2_1
abbrev NonzeroGroup := @p058_l16
abbrev BothDistributions := @distribution_2_1
abbrev RealField := @p058_l24
abbrev OrderLaws := @order_2_1
abbrev RealOrders := @p058_l34
abbrev OrderedOperations := @p059_l07
abbrev Separation := @completeness_2_1
abbrev RealIsomorphism := @p059_l36
abbrev UniqueZero := @consequence_2_1_a_1
abbrev UniqueNegative := @consequence_2_1_a_2
abbrev SolveAddition := @consequence_2_1_a_3
abbrev UniqueOne := @consequence_2_1_b_1
abbrev UniqueReciprocal := @consequence_2_1_b_2
abbrev SolveProduct := @consequence_2_1_b_3
abbrev AbsorbingZero := @consequence_2_1_c_1
abbrev NonzeroReciprocal := @p061_l62
abbrev ZeroProduct := @consequence_2_1_c_2
abbrev NegativeFactor := @consequence_2_1_c_3
abbrev TwiceNegative := @consequence_2_1_c_4
abbrev SquareNegation := @consequence_2_1_c_5
abbrev StrictComparison := @p062_l36
abbrev ExclusiveTrichotomy := @consequence_2_1_d_1
abbrev MixedTransitivity := @consequence_2_1_d_2
abbrev OrderedSums := @consequence_2_1_e_1
abbrev SignedProducts := @consequence_2_1_e_2
abbrev WeakProducts := @p064_l37
abbrev OnePositive := @consequence_2_1_e_3
abbrev ReciprocalOrder := @consequence_2_1_e_4
abbrev Signs := @p064_l62

end
end Zorich.MathematicalAnalysis1.Chapter02
