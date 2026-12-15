import Tao.Analysis1.Chapter04.Differences
import Tao.Analysis1.Chapter02.Order

/-! §4.1. Work in the identified copy of the difference quotient. -/

namespace Tao.Analysis1.Chapter04

theorem p095_l15_iff (x : ℤ) :
    (0 < x ↔ ∃ n : ℕ, 0 < n ∧ x = n) ∧ (x < 0 ↔ ∃ n : ℕ, 0 < n ∧ x = -(n : ℤ)) := by
  exact ⟨⟨fun h => ⟨x.toNat, by omega, by omega⟩, by rintro ⟨n, hn, e⟩; omega⟩,
    ⟨fun h => ⟨(-x).toNat, by omega, by omega⟩, by rintro ⟨n, hn, e⟩; omega⟩⟩

abbrev IntegerSignsByNaturals := p095_l15_iff

theorem p095_l22_counterexample :
    (-1 : ℤ) < 0 ∧ (0 : ℤ) < 1 ∧ ¬ (0 : ℤ) < -1 * 1 := by decide

abbrev NegativeTimesPositiveCounterexample := p095_l22_counterexample

theorem p095_l22_corrected (x y : ℤ) (hx : x < 0) (hy : 0 < y) : x * y < 0 :=
  mul_neg_of_neg_of_pos hx hy

abbrev NegativeTimesPositive := p095_l22_corrected

theorem p095_l23 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (-(m : ℤ) + n < 0 ↔ n < m) ∧ (-(m : ℤ) + n = 0 ↔ m = n) ∧
    (0 < -(m : ℤ) + n ↔ m < n) := by omega

abbrev MixedSignAddition := p095_l23

theorem exercise_4_1_5 (a b : ℤ) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have k : a.natAbs * b.natAbs = 0 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  simpa only [Int.natAbs_eq_zero] using (Chapter02.lemma_2_3_3 a.natAbs b.natAbs).1.mp k

abbrev ZeroProductByMagnitude := exercise_4_1_5

theorem proposition_4_1_8 (a b : ℤ) (h : a * b = 0) : a = 0 ∨ b = 0 :=
  exercise_4_1_5 a b h

abbrev IntegerZeroProduct := proposition_4_1_8

theorem exercise_4_1_6 (a b c : ℤ) (he : a*c = b*c) (hc : c ≠ 0) : a = b := by
  have h : (a-b)*c = 0 := by rw [sub_mul, he, sub_self]
  exact sub_eq_zero.mp ((IntegerZeroProduct _ _ h).resolve_right hc)

abbrev CancelViaDifference := exercise_4_1_6

theorem exercise_4_1_6_alt (a b c : ℤ) (he : a*c = b*c) (hc : c ≠ 0) : a = b := by
  have aux (n : ℕ) (hn : 0 < n) (h : a*n = b*n) : a = b := by
    have k : (a-b)*(n : ℤ) = 0 := by rw [sub_mul, h, sub_self]
    have e : (a-b).natAbs * n = 0 * n := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs k
    have z := Chapter02.corollary_2_3_7 _ _ _ e hn.ne'
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp z)
  obtain ⟨d, rfl⟩ := DifferencesPresentIntegers.2 c
  rcases (DifferenceSignTrichotomy d).1 with rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · exact (hc (by rw [EvaluateNaturalDifference, Nat.cast_zero])).elim
  · rw [EvaluateNaturalDifference] at he
    exact aux n hn he
  · rw [(DifferenceOperationBridge _ (FromNatural 0)).2.2.1, EvaluateNaturalDifference] at he
    exact aux n hn (by simpa using he)

abbrev CancelViaNaturalFactor := exercise_4_1_6_alt

theorem corollary_4_1_9 (a b c : ℤ) (he : a*c = b*c) (hc : c ≠ 0) : a = b :=
  exercise_4_1_6 a b c he hc

abbrev IntegerCancellation := corollary_4_1_9

def definition_4_1_10_le (m n : ℤ) := ∃ a : ℕ, n = m + a

abbrev IntGapLe := definition_4_1_10_le

def definition_4_1_10_lt (m n : ℤ) := IntGapLe m n ∧ n ≠ m

abbrev IntGapLt := definition_4_1_10_lt

theorem definition_4_1_10_le_iff (m n : ℤ) : IntGapLe m n ↔ m ≤ n := by
  constructor
  · rintro ⟨a, h⟩; omega
  · exact fun h => ⟨(n-m).toNat, by omega⟩

abbrev IntegerWeakOrderBridge := definition_4_1_10_le_iff

theorem definition_4_1_10_lt_iff (m n : ℤ) : IntGapLt m n ↔ m < n := by
  unfold IntGapLt definition_4_1_10_lt
  rw [IntegerWeakOrderBridge]
  omega

abbrev IntegerStrictOrderBridge := definition_4_1_10_lt_iff

theorem p093_l04 (a b c d : ℕ × ℕ) (h : SameDifference a c) (k : SameDifference b d) :
    (IntGapLe (differenceValue (Diff a.1 a.2)) (differenceValue (Diff b.1 b.2)) ↔
      IntGapLe (differenceValue (Diff c.1 c.2)) (differenceValue (Diff d.1 d.2))) ∧
    (IntGapLt (differenceValue (Diff a.1 a.2)) (differenceValue (Diff b.1 b.2)) ↔
      IntGapLt (differenceValue (Diff c.1 c.2)) (differenceValue (Diff d.1 d.2))) := by
  rw [(CrossAddCriterion a.1 a.2 c.1 c.2).mpr h, (CrossAddCriterion b.1 b.2 d.1 d.2).mpr k]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev DifferenceOrderSubstitution := p093_l04

theorem p097_l21 : IntGapLt (-3) 5 := ⟨⟨8, by decide⟩, by decide⟩

abbrev FiveExceedsMinusThree := p097_l21

theorem p097_l22 (m n : ℕ) :
    (IntGapLe m n ↔ Chapter02.GapLe m n) ∧ (IntGapLt m n ↔ Chapter02.GapLt m n) := by
  rw [IntegerWeakOrderBridge, IntegerStrictOrderBridge, Chapter02.GapLeIsNatLe,
    Chapter02.GapLtIsNatLt]
  omega

abbrev IntegerOrderExtendsNatural := p097_l22

theorem lemma_4_1_11_a (a b : ℤ) : b < a ↔ ∃ n : ℕ, 0 < n ∧ a - b = n :=
  (sub_pos.symm).trans (IntegerSignsByNaturals (a-b)).1

abbrev IntegerPositiveGap := lemma_4_1_11_a

theorem lemma_4_1_11_b (a b c : ℤ) (h : a > b) : a + c > b + c := by
  obtain ⟨n, hn, e⟩ := (IntegerPositiveGap a b).mp h
  exact (IntegerPositiveGap _ _).mpr ⟨n, hn, by omega⟩

abbrev IntegerOrderTranslation := lemma_4_1_11_b

theorem lemma_4_1_11_c (a b c : ℤ) (h : a > b) (hc : 0 < c) : a*c > b*c := by
  obtain ⟨n, hn, e⟩ := (IntegerPositiveGap a b).mp h
  obtain ⟨m, hm, rfl⟩ := (IntegerSignsByNaturals c).1.mp hc
  exact (IntegerPositiveGap _ _).mpr ⟨n*m, Nat.mul_pos hn hm, by rw [← sub_mul, e, Nat.cast_mul]⟩

abbrev IntegerOrderScaling := lemma_4_1_11_c

theorem lemma_4_1_11_d (a b : ℤ) (h : a > b) : -a < -b := by
  obtain ⟨n, hn, e⟩ := (IntegerPositiveGap a b).mp h
  exact (IntegerPositiveGap _ _).mpr ⟨n, hn, by omega⟩

abbrev IntegerNegationReverses := lemma_4_1_11_d

theorem lemma_4_1_11_e (a b c : ℤ) (h : a > b) (k : b > c) : a > c := by
  obtain ⟨n, hn, e⟩ := (IntegerPositiveGap a b).mp h
  obtain ⟨m, hm, f⟩ := (IntegerPositiveGap b c).mp k
  exact (IntegerPositiveGap _ _).mpr ⟨n+m, by omega, by omega⟩

abbrev IntegerOrderTransitive := lemma_4_1_11_e

theorem lemma_4_1_11_f (a b : ℤ) : ExactlyOneOfThree (a > b) (a < b) (a = b) := by
  unfold ExactlyOneOfThree
  refine ⟨?_, by omega, by omega, by omega⟩
  rcases lt_trichotomy 0 (a-b) with h | h | h
  · exact .inl ((IntegerPositiveGap a b).mpr ((IntegerSignsByNaturals _).1.mp h))
  · exact .inr (.inr (by omega))
  · exact .inr (.inl ((IntegerPositiveGap b a).mpr
      ((IntegerSignsByNaturals _).1.mp (by omega))))

abbrev IntegerOrderTrichotomy := lemma_4_1_11_f

theorem exercise_4_1_7 (a b c : ℤ) :
    (b < a ↔ ∃ n : ℕ, 0 < n ∧ a-b = n) ∧ (b < a → b+c < a+c) ∧
    (b < a → 0 < c → b*c < a*c) ∧ (b < a → -a < -b) ∧
    (b < a → c < b → c < a) ∧ ExactlyOneOfThree (a > b) (a < b) (a = b) :=
  ⟨IntegerPositiveGap a b, IntegerOrderTranslation a b c, IntegerOrderScaling a b c,
    IntegerNegationReverses a b, IntegerOrderTransitive a b c, IntegerOrderTrichotomy a b⟩

abbrev IntegerOrderLaws := exercise_4_1_7

theorem exercise_4_1_8 : ∃ P : ℤ → Prop, P 0 ∧ (∀ n, P n → P (n+1)) ∧ ¬ ∀ n, P n :=
  ⟨fun n => 0 ≤ n, le_rfl, fun n h => by omega, fun h => by have := h (-1); omega⟩

abbrev IntegerInductionFails := exercise_4_1_8

end Tao.Analysis1.Chapter04
