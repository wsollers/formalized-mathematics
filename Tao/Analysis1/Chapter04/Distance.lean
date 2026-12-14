import Tao.Analysis1.Chapter04.RationalOrder
import Mathlib.Algebra.Order.Group.Abs

/-! §4.3. The distance here takes values in ℚ, as do all error budgets. -/

namespace Tao.Analysis1.Chapter04

abbrev definition_4_3_1 (x : ℚ) := |x|

abbrev RationalAbsoluteValue := definition_4_3_1

theorem definition_4_3_1_cases (x : ℚ) :
    (0 < x → |x| = x) ∧ (x < 0 → |x| = -x) ∧ (x = 0 → |x| = 0) :=
  ⟨abs_of_pos, abs_of_neg, abs_eq_zero.mpr⟩

abbrev AbsoluteValueBySign := definition_4_3_1_cases

def definition_4_3_2 (x y : ℚ) := |x-y|

abbrev RationalDistance := definition_4_3_2

theorem p104_l16 : RationalDistance 3 5 = 2 := by
  change |(3 : ℚ) - 5| = 2
  rw [abs_of_neg (by norm_num : (3 : ℚ) - 5 < 0)]
  norm_num

abbrev ThreeToFive := p104_l16

theorem proposition_4_3_3_a (x : ℚ) : 0 ≤ |x| ∧ (|x| = 0 ↔ x = 0) :=
  ⟨abs_nonneg x, abs_eq_zero⟩

abbrev AbsoluteValueDefinite := proposition_4_3_3_a

theorem proposition_4_3_3_b (x y : ℚ) : |x+y| ≤ |x| + |y| := abs_add_le x y

abbrev AbsoluteValueTriangle := proposition_4_3_3_b

theorem proposition_4_3_3_c (x y : ℚ) :
    ((-y ≤ x ∧ x ≤ y) ↔ |x| ≤ y) ∧ (-|x| ≤ x ∧ x ≤ |x|) :=
  ⟨abs_le.symm, abs_le.mp le_rfl⟩

abbrev AbsoluteValueBounds := proposition_4_3_3_c

theorem proposition_4_3_3_d (x y : ℚ) : |x*y| = |x| * |y| ∧ |-x| = |x| := by
  refine ⟨abs_mul x y, ?_⟩
  calc
    |-x| = |(-1)*x| := by rw [neg_one_mul]
    _ = |x| := by rw [abs_mul, abs_of_neg (by norm_num : (-1 : ℚ) < 0), neg_neg, one_mul]

abbrev AbsoluteValueProduct := proposition_4_3_3_d

theorem proposition_4_3_3_e (x y : ℚ) :
    0 ≤ RationalDistance x y ∧ (RationalDistance x y = 0 ↔ x = y) :=
  ⟨(AbsoluteValueDefinite (x-y)).1, (AbsoluteValueDefinite (x-y)).2.trans sub_eq_zero⟩

abbrev RationalDistanceDefinite := proposition_4_3_3_e

theorem proposition_4_3_3_f (x y : ℚ) : RationalDistance x y = RationalDistance y x := by
  change |x-y| = |y-x|
  rw [← neg_sub y x, (AbsoluteValueProduct (y-x) 1).2]

abbrev RationalDistanceSymmetric := proposition_4_3_3_f

theorem proposition_4_3_3_g (x y z : ℚ) :
    RationalDistance x z ≤ RationalDistance x y + RationalDistance y z := by
  change |x-z| ≤ |x-y| + |y-z|
  rw [show x-z = x-y+(y-z) by ring]
  exact AbsoluteValueTriangle _ _

abbrev RationalDistanceTriangle := proposition_4_3_3_g

theorem exercise_4_3_1 (x y z : ℚ) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0)) ∧ |x+y| ≤ |x| + |y| ∧
    (((-y ≤ x ∧ x ≤ y) ↔ |x| ≤ y) ∧ (-|x| ≤ x ∧ x ≤ |x|)) ∧
    (|x*y| = |x| * |y| ∧ |-x| = |x|) ∧
    (0 ≤ RationalDistance x y ∧ (RationalDistance x y = 0 ↔ x = y)) ∧
    RationalDistance x y = RationalDistance y x ∧
    RationalDistance x z ≤ RationalDistance x y + RationalDistance y z :=
  ⟨AbsoluteValueDefinite x, AbsoluteValueTriangle x y, AbsoluteValueBounds x y,
    AbsoluteValueProduct x y, RationalDistanceDefinite x y, RationalDistanceSymmetric x y,
    RationalDistanceTriangle x y z⟩

abbrev AbsoluteValueAndDistanceLaws := exercise_4_3_1

def definition_4_3_4 (ε x y : ℚ) := 0 < ε ∧ RationalDistance x y ≤ ε

abbrev Close := definition_4_3_4

theorem example_4_3_6_decimals :
    RationalDistance (99/100) (101/100) = 2/100 ∧
    Close (1/10) (99/100) (101/100) ∧ ¬ Close (1/100) (99/100) (101/100) := by
  have h : RationalDistance (99/100) (101/100) = 2/100 := by
    change |(99 : ℚ)/100 - 101/100| = 2/100
    rw [abs_of_neg (by norm_num : (99 : ℚ)/100 - 101/100 < 0)]
    norm_num
  norm_num [Close, definition_4_3_4, h]

abbrev DecimalTolerances := example_4_3_6_decimals

theorem example_4_3_6_two (ε : ℚ) (h : 0 < ε) : Close ε 2 2 :=
  ⟨h, ((RationalDistanceDefinite 2 2).2.mpr rfl).le.trans h.le⟩

abbrev TwoCloseToItself := example_4_3_6_two

theorem p105_l11 (x y ε : ℚ) :
    (RationalDistance x y ≤ 0 ↔ x = y) ∧ (ε < 0 → ¬ RationalDistance x y ≤ ε) := by
  obtain ⟨h, e⟩ := RationalDistanceDefinite x y
  exact ⟨⟨fun k => e.mp (le_antisymm k h), fun k => (e.mpr k).le⟩, fun k p => k.not_ge (h.trans p)⟩

abbrev NonpositiveDistanceBudgets := p105_l11

theorem proposition_4_3_7_a (x y : ℚ) : x = y ↔ ∀ ε : ℚ, 0 < ε → Close ε x y := by
  obtain ⟨h, e⟩ := RationalDistanceDefinite x y
  constructor
  · exact fun k _ he => ⟨he, (e.mpr k).le.trans he.le⟩
  · intro k
    by_contra ne
    have hp := lt_of_le_of_ne h (Ne.symm (mt e.mp ne))
    have := (k _ (half_pos hp)).2
    exact (half_lt_self hp).not_ge this

abbrev EqualityByAllTolerances := proposition_4_3_7_a

theorem proposition_4_3_7_b (ε x y : ℚ) (h : Close ε x y) : Close ε y x :=
  ⟨h.1, (RationalDistanceSymmetric y x).le.trans h.2⟩

abbrev CloseSymmetric := proposition_4_3_7_b

theorem proposition_4_3_7_c (ε δ x y z : ℚ) (h : Close ε x y) (k : Close δ y z) :
    Close (ε+δ) x z :=
  ⟨add_pos h.1 k.1, (RationalDistanceTriangle x y z).trans (add_le_add h.2 k.2)⟩

abbrev ChainTolerances := proposition_4_3_7_c

theorem proposition_4_3_7_d (ε δ x y z w : ℚ) (h : Close ε x y) (k : Close δ z w) :
    Close (ε+δ) (x+z) (y+w) ∧ Close (ε+δ) (x-z) (y-w) := by
  refine ⟨⟨add_pos h.1 k.1, ?_⟩, ⟨add_pos h.1 k.1, ?_⟩⟩
  · change |x+z-(y+w)| ≤ ε+δ
    rw [show x+z-(y+w) = x-y+(z-w) by ring]
    exact (AbsoluteValueTriangle _ _).trans (add_le_add h.2 k.2)
  · change |x-z-(y-w)| ≤ ε+δ
    rw [show x-z-(y-w) = x-y+(w-z) by ring]
    exact (AbsoluteValueTriangle _ _).trans (add_le_add h.2 (CloseSymmetric _ _ _ k).2)

abbrev SumAndDifferenceTolerances := proposition_4_3_7_d

theorem proposition_4_3_7_e (ε ε' x y : ℚ) (h : Close ε x y) (he : ε < ε') :
    Close ε' x y := ⟨h.1.trans he, h.2.trans he.le⟩

abbrev EnlargeTolerance := proposition_4_3_7_e

theorem proposition_4_3_7_f (ε x y z w : ℚ) (h : Close ε y x) (k : Close ε z x)
    (hw : (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) : Close ε w x := by
  obtain ⟨yl,yu⟩ := (AbsoluteValueBounds (y-x) ε).1.mpr h.2
  obtain ⟨zl,zu⟩ := (AbsoluteValueBounds (z-x) ε).1.mpr k.2
  refine ⟨h.1, (AbsoluteValueBounds (w-x) ε).1.mp ?_⟩
  rcases hw with ⟨l,u⟩ | ⟨l,u⟩ <;> constructor <;> linarith

abbrev IntermediatePointClose := proposition_4_3_7_f

theorem proposition_4_3_7_g (ε x y z : ℚ) (h : Close ε x y) (hz : z ≠ 0) :
    Close (ε * |z|) (x*z) (y*z) := by
  refine ⟨mul_pos h.1 (abs_pos.mpr hz), ?_⟩
  change |x*z-y*z| ≤ ε * |z|
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)

abbrev ScaleTolerance := proposition_4_3_7_g

theorem p106_l04 (x y z w : ℚ) :
    y*w - x*z = (y-x)*z + (w-z)*x + (y-x)*(w-z) := by ring

abbrev ProductErrorExpansion := p106_l04

theorem proposition_4_3_7_h (ε δ x y z w : ℚ) (h : Close ε x y) (k : Close δ z w) :
    Close (ε * |z| + δ * |x| + ε*δ) (x*z) (y*w) := by
  have ha : |y-x| ≤ ε := (CloseSymmetric _ _ _ h).2
  have hb : |w-z| ≤ δ := (CloseSymmetric _ _ _ k).2
  refine ⟨add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h.1.le (abs_nonneg _))
    (mul_nonneg k.1.le (abs_nonneg _))) (mul_pos h.1 k.1), ?_⟩
  rw [RationalDistanceSymmetric]
  change |y*w-x*z| ≤ _
  rw [ProductErrorExpansion]
  refine (AbsoluteValueTriangle _ _).trans (add_le_add
    ((AbsoluteValueTriangle _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) h.1.le

abbrev ProductTolerance := proposition_4_3_7_h

theorem exercise_4_3_2 (ε δ ε' x y z w : ℚ) :
    (x = y ↔ ∀ t : ℚ, 0 < t → Close t x y) ∧
    (Close ε x y → Close ε y x) ∧
    (Close ε x y → Close δ y z → Close (ε+δ) x z) ∧
    (Close ε x y → Close δ z w → Close (ε+δ) (x+z) (y+w) ∧ Close (ε+δ) (x-z) (y-w)) ∧
    (Close ε x y → ε < ε' → Close ε' x y) ∧
    (Close ε y x → Close ε z x → (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y) → Close ε w x) ∧
    (Close ε x y → z ≠ 0 → Close (ε * |z|) (x*z) (y*z)) :=
  ⟨EqualityByAllTolerances x y, CloseSymmetric ε x y, ChainTolerances ε δ x y z,
    SumAndDifferenceTolerances ε δ x y z w, EnlargeTolerance ε ε' x y,
    IntermediatePointClose ε x y z w, ScaleTolerance ε x y z⟩

abbrev RemainingToleranceLaws := exercise_4_3_2

theorem remark_4_3_8 : Equivalence (fun x y : ℚ => ∀ ε : ℚ, 0 < ε → Close ε x y) := by
  refine ⟨fun x => (EqualityByAllTolerances x x).mp rfl, ?_, ?_⟩
  · exact fun {_ _} h ε he => CloseSymmetric _ _ _ (h ε he)
  · intro x y z h k ε he
    have ht := ChainTolerances _ _ _ _ _ (h _ (half_pos he)) (k _ (half_pos he))
    rwa [add_halves] at ht

abbrev AllTolerancesEquivalence := remark_4_3_8

end Tao.Analysis1.Chapter04
