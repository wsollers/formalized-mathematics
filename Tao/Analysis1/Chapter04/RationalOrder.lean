import Tao.Analysis1.Chapter04.Fractions

/-! §4.2. Identify the positive fractions by witnesses, then transport comparison. -/

namespace Tao.Analysis1.Chapter04

theorem p098_l31 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ P : K → Prop, P 0 ∧ (∀ x, P x → P (x+1) ∧ P (x-1)) ∧ ¬ P (1/2) := by
  refine ⟨fun x => ∃ n : ℤ, x = (n : K), ⟨0, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨⟨n+1, by simp⟩, ⟨n-1, by simp⟩⟩
  · rintro ⟨n, h⟩
    have hl : (0 : K) < n := by rw [← h]; norm_num
    have hn : 0 < n := Int.cast_pos.mp hl
    have hu : (n : K) < 1 := by rw [← h]; norm_num
    exact hu.not_ge (Int.cast_one_le_of_pos hn)

abbrev UnitStepsMissHalf := p098_l31

def definition_4_2_6_pos (x : ℚ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = (a : ℚ) / b

abbrev PositiveRatio := definition_4_2_6_pos

def definition_4_2_6_neg (x : ℚ) : Prop := ∃ y, PositiveRatio y ∧ x = -y

abbrev NegativeRatio := definition_4_2_6_neg

theorem definition_4_2_6_neg_form (x : ℚ) :
    NegativeRatio x ↔ ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = (↑(-a) : ℚ) / b := by
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, by rw [Int.cast_neg, neg_div]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a : ℚ) / b, ⟨a, b, ha, hb, rfl⟩, by rw [Int.cast_neg, neg_div]⟩

abbrev NegativeBySignedNumerator := definition_4_2_6_neg_form

theorem definition_4_2_6_pos_iff (x : ℚ) : PositiveRatio x ↔ 0 < x := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact div_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hb)
  · intro h
    refine ⟨x.num, x.den, Rat.num_pos.mpr h, Int.natCast_pos.mpr x.pos, ?_⟩
    simpa only [Int.cast_natCast] using (Rat.num_div_den x).symm

abbrev PositiveRatioIff := definition_4_2_6_pos_iff

theorem definition_4_2_6_neg_iff (x : ℚ) : NegativeRatio x ↔ x < 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact neg_lt_zero.mpr ((PositiveRatioIff y).mp hy)
  · exact fun h => ⟨-x, (PositiveRatioIff _).mpr (neg_pos.mpr h), (neg_neg x).symm⟩

abbrev NegativeRatioIff := definition_4_2_6_neg_iff

theorem p102_l24 (a : ℤ) : (PositiveRatio a ↔ 0 < a) ∧ (NegativeRatio a ↔ a < 0) := by
  rw [PositiveRatioIff, NegativeRatioIff, Int.cast_pos, Int.cast_lt_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev IntegerSignsPreserved := p102_l24

theorem exercise_4_2_4 (x : ℚ) :
    (x = 0 ∨ PositiveRatio x ∨ NegativeRatio x) ∧
      ¬(x = 0 ∧ PositiveRatio x) ∧ ¬(x = 0 ∧ NegativeRatio x) ∧
      ¬(PositiveRatio x ∧ NegativeRatio x) := by
  simp only [PositiveRatioIff, NegativeRatioIff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy x 0 with h | h | h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
  · exact fun h => h.2.ne h.1.symm
  · exact fun h => h.2.ne h.1
  · exact fun h => h.1.not_gt h.2

abbrev RationalSignExhaustionAndExclusion := exercise_4_2_4

theorem lemma_4_2_7 (x : ℚ) :
    ExactlyOneOfThree (x = 0) (PositiveRatio x) (NegativeRatio x) :=
  exercise_4_2_4 x

abbrev RationalSignTrichotomy := lemma_4_2_7

def definition_4_2_8_gt (x y : ℚ) := PositiveRatio (x-y)

abbrev RatioGt := definition_4_2_8_gt

def definition_4_2_8_lt (x y : ℚ) := NegativeRatio (x-y)

abbrev RatioLt := definition_4_2_8_lt

def definition_4_2_8_ge (x y : ℚ) := RatioGt x y ∨ x = y

abbrev RatioGe := definition_4_2_8_ge

def definition_4_2_8_le (x y : ℚ) := RatioLt x y ∨ x = y

abbrev RatioLe := definition_4_2_8_le

theorem definition_4_2_8_iff (x y : ℚ) :
    (RatioGt x y ↔ y < x) ∧ (RatioLt x y ↔ x < y) ∧
    (RatioGe x y ↔ y ≤ x) ∧ (RatioLe x y ↔ x ≤ y) := by
  have gt : RatioGt x y ↔ y < x := (PositiveRatioIff _).trans sub_pos
  have lt : RatioLt x y ↔ x < y := (NegativeRatioIff _).trans sub_neg
  refine ⟨gt, lt, ?_, ?_⟩
  · change RatioGt x y ∨ x = y ↔ y ≤ x
    rw [gt, eq_comm, le_iff_lt_or_eq]
  · change RatioLt x y ∨ x = y ↔ x ≤ y
    rw [lt, le_iff_lt_or_eq]

abbrev RationalOrderBridge := definition_4_2_8_iff

theorem proposition_4_2_9_a (x y : ℚ) : ExactlyOneOfThree (x = y) (x < y) (x > y) := by
  have h := RationalSignTrichotomy (y-x)
  rw [PositiveRatioIff, NegativeRatioIff, sub_eq_zero, sub_pos, sub_neg] at h
  rw [eq_comm]
  exact h

abbrev RationalComparisonTrichotomy := proposition_4_2_9_a

theorem proposition_4_2_9_b (x y : ℚ) : RatioLt x y ↔ RatioGt y x :=
  (RationalOrderBridge x y).2.1.trans (RationalOrderBridge y x).1.symm

abbrev StrictComparisonsConverse := proposition_4_2_9_b

theorem proposition_4_2_9_c (x y z : ℚ) (h : x < y) (k : y < z) : x < z := lt_trans h k

abbrev RationalOrderTransitive := proposition_4_2_9_c

theorem proposition_4_2_9_d (x y z : ℚ) (h : x < y) : x+z < y+z := by linarith

abbrev RationalOrderTranslation := proposition_4_2_9_d

theorem proposition_4_2_9_e (x y z : ℚ) (h : x < y) (hz : 0 < z) : x*z < y*z :=
  mul_lt_mul_of_pos_right h hz

abbrev RationalOrderScaling := proposition_4_2_9_e

theorem exercise_4_2_5 (x y z : ℚ) :
    ExactlyOneOfThree (x = y) (x < y) (x > y) ∧ (RatioLt x y ↔ RatioGt y x) ∧
    (x < y → y < z → x < z) ∧ (x < y → x+z < y+z) ∧
    (x < y → 0 < z → x*z < y*z) :=
  ⟨RationalComparisonTrichotomy x y, StrictComparisonsConverse x y,
    RationalOrderTransitive x y z, RationalOrderTranslation x y z, RationalOrderScaling x y z⟩

abbrev RationalOrderLaws := exercise_4_2_5

abbrev remark_4_2_10 : IsStrictOrderedRing ℚ := inferInstance

abbrev RationalFieldOrder := remark_4_2_10

theorem exercise_4_2_6 (x y z : ℚ) (h : x < y) (hz : z < 0) : x*z > y*z :=
  mul_lt_mul_of_neg_right h hz

abbrev NegativeScalingReverses := exercise_4_2_6

theorem remark_4_2_10_scaling (x y z : ℚ) (h : x < y) : x*z < y*z ↔ 0 < z := by
  refine ⟨fun k => ?_, RationalOrderScaling x y z h⟩
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact (k.not_gt (NegativeScalingReverses x y z h hz)).elim
  · simp at k
  · exact hz

abbrev ScalingRequiresPositivity := remark_4_2_10_scaling

end Tao.Analysis1.Chapter04
