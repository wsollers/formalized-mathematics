import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hilbert.FoundationsOfGeometry.Chapter03

theorem law_1 (a b : ℝ) : ∃! c, a + b = c := ⟨_, rfl, fun _ given => given.symm⟩
abbrev UniqueSum := law_1

theorem law_2 (a : ℝ) : a + 0 = a ∧ 0 + a = a := ⟨add_zero a, zero_add a⟩
abbrev TwoSidedZero := law_2

theorem law_3 (a b : ℝ) : (∃! x, a + x = b) ∧ (∃! y, y + a = b) := by
  constructor <;> refine ⟨b - a, by ring, ?_⟩ <;> intro candidate equation <;> linarith
abbrev UniqueDifferences := law_3

theorem law_4 (a b : ℝ) : ∃! c, a * b = c := ⟨_, rfl, fun _ given => given.symm⟩
abbrev UniqueProduct := law_4

theorem law_5 (a : ℝ) : a * 1 = a ∧ 1 * a = a := ⟨mul_one a, one_mul a⟩
abbrev TwoSidedUnit := law_5

theorem law_6 (a b : ℝ) (nonzero : a ≠ 0) :
    (∃! x, a * x = b) ∧ (∃! y, y * a = b) := by
  have left : a * (a⁻¹ * b) = b := mul_inv_cancel_left₀ nonzero b
  have right : a⁻¹ * b * a = b := (mul_comm _ a).trans left
  exact ⟨⟨_, left, fun _ given => mul_left_cancel₀ nonzero (given.trans left.symm)⟩,
    ⟨_, right, fun _ given => mul_right_cancel₀ nonzero (given.trans right.symm)⟩⟩
abbrev UniqueQuotients := law_6

theorem law_7 (a b c : ℝ) : a + (b + c) = a + b + c := (add_assoc a b c).symm
abbrev AdditionAssociates := law_7
theorem law_8 (a b : ℝ) : a + b = b + a := add_comm a b
abbrev AdditionCommutes := law_8
theorem law_9 (a b c : ℝ) : a * (b * c) = a * b * c := (mul_assoc a b c).symm
abbrev MultiplicationAssociates := law_9
theorem law_10 (a b c : ℝ) : a * (b + c) = a * b + a * c := mul_add a b c
abbrev LeftDistributivity := law_10
theorem law_11 (a b c : ℝ) : (a + b) * c = a * c + b * c := add_mul a b c
abbrev RightDistributivity := law_11
theorem law_12 (a b : ℝ) : a * b = b * a := mul_comm a b
abbrev MultiplicationCommutes := law_12
theorem law_13 (a b : ℝ) (distinct : a ≠ b) : a < b ∨ b < a := lt_or_gt_of_ne distinct
abbrev CompareDistinctNumbers := law_13
theorem law_14 {a b c : ℝ} (first : b < a) (second : c < b) : c < a := second.trans first
abbrev StrictOrderTransitive := @law_14
theorem law_15 {a b : ℝ} (strict : b < a) (c : ℝ) :
    b + c < a + c ∧ c + b < c + a := by constructor <;> linarith
abbrev AdditionPreservesOrder := @law_15
theorem law_16 {a b c : ℝ} (strict : b < a) (positive : 0 < c) :
    b * c < a * c ∧ c * b < c * a :=
  ⟨mul_lt_mul_of_pos_right strict positive, mul_lt_mul_of_pos_left strict positive⟩
abbrev PositiveMultiplicationPreservesOrder := @law_16
theorem law_17 {a b : ℝ} (step : 0 < a) (_target : 0 < b) : ∃ n : ℕ, b < n • a :=
  exists_lt_nsmul step b
abbrev RepeatedAdditionPassesTarget := @law_17

variable {K : Type*} [Field K]

-- Joining axis intercepts u and v gives the direction (-u,v).
def parallelDirections (u v s t : K) : Prop := (-u) * t - v * (-s) = 0

theorem theorem_21_coordinates (a b c a' b' c' : K)
    (first : parallelDirections c b' b c') (second : parallelDirections c a' a c') :
    parallelDirections b a' a b' := by
  unfold parallelDirections at *
  calc
    _ = ((-c) * c' - a' * (-a)) - ((-c) * c' - b' * (-b)) := by ring
    _ = 0 := by rw [first, second, sub_zero]
abbrev PascalInAxisCoordinates := @theorem_21_coordinates

def p038_l14 (a b a' b' : K) : Prop := a * b' = b * a'
abbrev Proportional := @p038_l14

theorem p039_l21 (a a' scale : K) :
    p038_l14 a (scale * a) a' (scale * a') := by unfold p038_l14; ring
abbrev CommonSlopeGivesProportion := @p039_l21

theorem theorem_23_coordinates (a b a' b' : K) (nonzero : a ≠ 0) :
    p038_l14 a b a' b' ↔ ∃ scale, a' = scale * a ∧ b' = scale * b := by
  constructor
  · intro proportion
    refine ⟨a' / a, (div_mul_cancel₀ a' nonzero).symm, ?_⟩
    apply mul_left_cancel₀ nonzero
    calc
      a * b' = b * a' := proportion
      _ = b * (a' / a * a) := by rw [div_mul_cancel₀ _ nonzero]
      _ = _ := by ring
  · rintro ⟨scale, rfl, rfl⟩
    unfold p038_l14
    ring
abbrev InterceptsHaveCommonScale := @theorem_23_coordinates

theorem p040_l32 (a b : K) (zeroProduct : a * b = 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.mp zeroProduct
abbrev ZeroProductAlternative := @p040_l32

theorem p041_l10 (a b x y : K) : p038_l14 a b x y ↔ b * x - a * y = 0 := by
  unfold p038_l14
  rw [sub_eq_zero, eq_comm]
abbrev LineThroughOrigin := @p041_l10

theorem p041_l17 (a b c x y : K) : b * (x - c) - a * y = b * x - a * y - b * c := by
  ring
abbrev TranslateLineEquation := @p041_l17

end Hilbert.FoundationsOfGeometry.Chapter03
