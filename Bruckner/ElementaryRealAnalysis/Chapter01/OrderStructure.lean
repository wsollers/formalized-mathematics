import Mathlib.Analysis.Real.Sqrt

/-!
# 1.4 Order structure

PDF 32 (printed 10), with Note 3 on PDF 49–50 (printed 27–28).
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

theorem p032_l06 (x y : ℝ) : x ≤ y ↔ x < y ∨ x = y := by
  exact le_iff_lt_or_eq

abbrev RealWeakOrderCases := p032_l06

/-- The compatibility condition on a field already equipped with a linear order. -/
abbrev p032_l11 (K : Type*) [Field K] [LinearOrder K] : Prop := IsStrictOrderedRing K

abbrev OrderedFieldCondition := @p032_l11

theorem p032_l14 : p032_l11 ℝ := by
  exact Real.instIsStrictOrderedRing

abbrev RealFieldOrderCompatibility := p032_l14

theorem p032_l15 (a b : ℝ) : a < b ∨ ¬ a < b := by
  exact Classical.em _

abbrev RealComparisonExcludedMiddle := p032_l15

/-- O1. Each alternative excludes the other two. -/
theorem axiom_o1 (a b : ℝ) :
    (a = b ∧ ¬ a < b ∧ ¬ b < a) ∨
    (a < b ∧ a ≠ b ∧ ¬ b < a) ∨
    (b < a ∧ a ≠ b ∧ ¬ a < b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inr (Or.inl ⟨h, h.ne, lt_asymm h⟩)
  · exact Or.inl ⟨rfl, lt_irrefl _, lt_irrefl _⟩
  · exact Or.inr (Or.inr ⟨h, h.ne', lt_asymm h⟩)

abbrev RealOrderTrichotomy := axiom_o1

theorem axiom_o2 (a b c : ℝ) (hab : a < b) (hbc : b < c) : a < c := by
  exact lt_trans hab hbc

abbrev RealStrictOrderTransitivity := axiom_o2

theorem axiom_o3 (a b c : ℝ) (hab : a < b) : a + c < b + c := by
  exact (add_lt_add_iff_right c).mpr hab

abbrev RealStrictOrderTranslation := axiom_o3

theorem axiom_o4 (a b c : ℝ) (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  exact mul_lt_mul_of_pos_right hab hc

abbrev RealStrictOrderPositiveScaling := axiom_o4

theorem p032_l08 (z : ℝ) (hz : 0 < z) : StrictMono (fun x : ℝ => x * z) := by
  exact strictMono_mul_right_of_pos hz

abbrev PositiveRightProductStrictMono := p032_l08

theorem exercise_1_4_1 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    a * d + b * c < a * c + b * d := by
  have h := axiom_o4 a b (d - c) hab (sub_pos.mpr hcd)
  rw [mul_sub, mul_sub, sub_lt_sub_iff, add_comm (b * d)] at h
  exact h

abbrev OrderedPairProductComparison := exercise_1_4_1

/-- The book's first natural number corresponds to `n = 0`. -/
theorem exercise_1_4_2 (n : ℕ) : (n + 1) ^ 2 ≥ n + 1 := by
  rw [sq]
  exact Nat.le_mul_self (n + 1)

abbrev PositiveNaturalLeSquare := exercise_1_4_2

/-- Note 3: the square of the difference detects unequal inputs. -/
theorem note_1_4_3_a (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.sqrt a ≠ Real.sqrt b ∧ 0 < (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have h : Real.sqrt a ≠ Real.sqrt b := fun he => hne ((Real.sqrt_inj ha.le hb.le).mp he)
  exact ⟨h, sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩

abbrev DistinctPositiveRootDifferenceSquare := note_1_4_3_a

theorem note_1_4_3_b (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.sqrt (a * b) < (a + b) / 2 := by
  have h := (note_1_4_3_a a b ha hb hne).2
  rw [sub_sq', Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_assoc,
    ← Real.sqrt_mul ha.le b] at h
  exact (lt_div_iff₀' zero_lt_two).mpr (sub_pos.mp h)

abbrev StrictGeometricArithmeticMean := note_1_4_3_b

theorem note_1_4_3_c (a : ℝ) (ha : 0 < a) :
    Real.sqrt (a * a) = (a + a) / 2 := by
  rw [Real.sqrt_mul_self ha.le, add_self_div_two]

abbrev EqualInputsGeometricArithmeticMean := note_1_4_3_c

theorem exercise_1_4_3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  by_cases he : a = b
  · subst b
    exact (note_1_4_3_c a ha).le
  · exact (note_1_4_3_b a b ha hb he).le

abbrev GeometricMeanLeArithmeticMean := exercise_1_4_3

end Bruckner.ElementaryRealAnalysis.Chapter01
