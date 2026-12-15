import Bridger.RealAnalysisConstructive.Chapter00.Naturals
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-! Exercise 1. The construction and parts (a)–(f) use natural arithmetic on representatives. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

structure Difference where
  pos : ℕ
  neg : ℕ

def Difference.same (x y : Difference) := x.pos + y.neg = y.pos + x.neg

def Difference.plus (x y : Difference) : Difference := ⟨x.pos + y.pos, x.neg + y.neg⟩

def Difference.times (x y : Difference) : Difference :=
  ⟨x.pos * y.pos + x.neg * y.neg, x.pos * y.neg + y.pos * x.neg⟩

def Difference.opp (x : Difference) : Difference := ⟨x.neg, x.pos⟩

def Difference.ofNat (m : ℕ) : Difference := ⟨m, 0⟩

theorem exercise_0_2_1_relation : Equivalence Difference.same := by
  constructor
  · intro x; rfl
  · intro x y h; exact Eq.symm h
  · intro x y z h g
    unfold Difference.same at *
    omega

abbrev IntegerPairEquivalence := exercise_0_2_1_relation

theorem exercise_0_2_1_a (x y z : Difference) :
    (x.plus y).same (y.plus x) ∧ (x.times y).same (y.times x) ∧
    (x.times (y.plus z)).same ((x.times y).plus (x.times z)) ∧
    ((x.plus y).times z).same ((x.times z).plus (y.times z)) := by
  simp only [Difference.same, Difference.plus, Difference.times]
  exact ⟨by ring, by ring, by ring, by ring⟩

abbrev PairCommutativityAndDistribution := exercise_0_2_1_a

theorem exercise_0_2_1_b (x y z : Difference) (h : x.same y) :
    (x.plus z).same (y.plus z) := by
  simp only [Difference.same, Difference.plus] at *
  omega

abbrev PairAdditionCongruence := exercise_0_2_1_b

theorem exercise_0_2_1_c (x : Difference) :
    (x.plus x.opp).same (Difference.ofNat 0) := by
  simp only [Difference.same, Difference.ofNat, Difference.plus, Difference.opp]
  omega

abbrev PairAdditiveInverse := exercise_0_2_1_c

theorem exercise_0_2_1_d (x y : Difference) :
    (x.opp.times y).same (x.times y.opp) ∧ (x.times y.opp).same (x.times y).opp := by
  simp only [Difference.same, Difference.times, Difference.opp]
  exact ⟨by ring, by ring⟩

abbrev PairProductSigns := exercise_0_2_1_d

theorem exercise_0_2_1_e (x y z : Difference) (h : (x.plus z).same (y.plus z)) :
    x.same y := by
  have cancel := exercise_0_2_1_b _ _ z.opp h
  simp only [Difference.same, Difference.plus, Difference.opp] at cancel ⊢
  clear h
  omega

abbrev PairAdditionCancellation := exercise_0_2_1_e

theorem exercise_0_2_1_f (x : Difference) : x.opp.opp = x := rfl

abbrev PairDoubleNegative := exercise_0_2_1_f

private theorem times_congr (x y z : Difference) (h : x.same y) :
    (x.times z).same (y.times z) := by
  unfold Difference.same at h
  simp only [Difference.same, Difference.times]
  nlinarith only [congrArg (fun t => t * z.pos) h, congrArg (fun t => t * z.neg) h]

theorem exercise_0_2_1_congr (x x' y y' : Difference) (hx : x.same x') (hy : y.same y') :
    (x.plus y).same (x'.plus y') ∧ (x.times y).same (x'.times y') ∧ x.opp.same x'.opp := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Difference.same, Difference.plus] at *
    omega
  · apply exercise_0_2_1_relation.trans (times_congr x x' y hx)
    apply exercise_0_2_1_relation.trans (exercise_0_2_1_a x' y x).2.1
    apply exercise_0_2_1_relation.trans (times_congr y y' x' hy)
    exact (exercise_0_2_1_a y' x' x).2.1
  · simp only [Difference.same, Difference.opp] at *
    omega

abbrev PairOperationsWellDefined := exercise_0_2_1_congr

def Difference.val (x : Difference) : ℤ := (x.pos : ℤ) - x.neg

def Difference.present (z : ℤ) : Difference := ⟨z.toNat, (-z).toNat⟩

theorem exercise_0_2_1_value (x y : Difference) (z : ℤ) :
    (x.same y ↔ x.val = y.val) ∧ (Difference.present z).val = z := by
  simp only [Difference.val, Difference.present, Difference.same]
  omega

abbrev PairDifferenceRepresentation := exercise_0_2_1_value

theorem exercise_0_2_1_operations (x y : Difference) :
    (x.plus y).val = x.val + y.val ∧ (x.times y).val = x.val * y.val ∧
    x.opp.val = -x.val := by
  simp only [Difference.val, Difference.plus, Difference.times, Difference.opp,
    Nat.cast_add, Nat.cast_mul]
  exact ⟨by ring, by ring, by ring⟩

abbrev PairOperationFormulas := exercise_0_2_1_operations

def Difference.less (x y : Difference) := x.pos + y.neg < y.pos + x.neg
def Difference.le (x y : Difference) := x.pos + y.neg ≤ y.pos + x.neg

theorem exercise_0_2_1_order (x y : Difference) :
    (x.less y ↔ x.val < y.val) ∧ (x.le y ↔ x.val ≤ y.val) ∧
    (x.le y ↔ ¬ y.less x) ∧ (x.less y ∨ y.less x ∨ x.same y) := by
  simp only [Difference.less, Difference.le, Difference.val, Difference.same]
  omega

abbrev IntegerPairOrder := exercise_0_2_1_order

theorem exercise_0_2_1_gap (x y : Difference) :
    x.less y ↔ ∃ k : ℕ, k ≠ 0 ∧ (x.plus (.ofNat k)).same y := by
  simp only [Difference.less, Difference.ofNat, Difference.plus, Difference.same]
  constructor
  · intro h
    exact ⟨y.pos + x.neg - (x.pos + y.neg), by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    omega

abbrev IntegerPairGap := exercise_0_2_1_gap

theorem exercise_0_2_1_translation (x y z : Difference) :
    ((x.plus z).less (y.plus z) ↔ x.less y) ∧ ((x.plus z).le (y.plus z) ↔ x.le y) := by
  simp only [Difference.less, Difference.le, Difference.plus]
  omega

abbrev IntegerPairTranslation := exercise_0_2_1_translation

theorem exercise_0_2_1_scale (x y z : Difference) (hz : (Difference.ofNat 0).less z) :
    ((x.times z).less (y.times z) ↔ x.less y) ∧ ((x.times z).le (y.times z) ↔ x.le y) := by
  have h : 0 < z.val := by
    simpa [Difference.val, Difference.ofNat] using
      (exercise_0_2_1_order _ _).1.mp hz
  rw [(exercise_0_2_1_order _ _).1, (exercise_0_2_1_order x y).1,
    (exercise_0_2_1_order _ _).2.1, (exercise_0_2_1_order x y).2.1,
    (exercise_0_2_1_operations x z).2.1, (exercise_0_2_1_operations y z).2.1]
  exact ⟨mul_lt_mul_iff_left₀ h, mul_le_mul_iff_left₀ h⟩

abbrev IntegerPairPositiveScaling := exercise_0_2_1_scale

def Difference.magnitude (x : Difference) : Difference :=
  if x.pos < x.neg then x.opp else x

private theorem magnitude_val (x : Difference) : x.magnitude.val = |x.val| := by
  unfold Difference.magnitude
  split
  · rw [(exercise_0_2_1_operations x x).2.2,
      abs_of_neg (show x.val < 0 by unfold Difference.val; omega)]
  · exact (abs_of_nonneg (show 0 ≤ x.val by unfold Difference.val; omega)).symm

theorem exercise_0_2_1_abs (x y : Difference) :
    x.magnitude.val = |x.val| ∧
    (x.magnitude.times y.magnitude).same (x.times y).magnitude := by
  refine ⟨magnitude_val _, (exercise_0_2_1_value _ _ 0).1.mpr ?_⟩
  rw [(exercise_0_2_1_operations _ _).2.1, magnitude_val, magnitude_val, magnitude_val,
    (exercise_0_2_1_operations _ _).2.1, abs_mul]

abbrev PairAbsoluteProduct := exercise_0_2_1_abs

theorem exercise_0_2_1_embedding (m n : ℕ) :
    (Difference.ofNat m).val = m ∧
    ((Difference.ofNat m).same (Difference.ofNat n) ↔ m = n) := by
  simp [Difference.ofNat, Difference.val, Difference.same]

abbrev PairNaturalEmbedding := exercise_0_2_1_embedding

theorem exercise_0_2_1_one :
    (Difference.ofNat 1).same ⟨2, 1⟩ ∧ (Difference.ofNat 1).same ⟨12, 11⟩ := ⟨rfl, rfl⟩

abbrev PairPresentationsOfOne := exercise_0_2_1_one

theorem exercise_0_2_1_identity (x : Difference) : (Difference.ofNat 1).times x = x := by
  cases x
  simp [Difference.ofNat, Difference.times]

abbrev PairMultiplicativeIdentity := exercise_0_2_1_identity

end Bridger.RealAnalysisConstructive.Chapter00
