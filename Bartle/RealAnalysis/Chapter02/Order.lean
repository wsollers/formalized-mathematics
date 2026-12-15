import Bartle.RealAnalysis.Chapter02.Field
import Mathlib.Analysis.MeanInequalities

/-! §2.1. The positive cone, inequalities and means. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem property_2_1_5 : (Ioi (0 : ℝ)).Nonempty := ⟨1, show (0 : ℝ) < 1 from one_pos⟩

theorem property_2_1_5_i (a b : ℝ) : 0 < a → 0 < b → 0 < a+b := add_pos

theorem property_2_1_5_ii (a b : ℝ) : 0 < a → 0 < b → 0 < a*b := mul_pos

theorem property_2_1_5_iii (a : ℝ) :
    (0 < a ∨ a = 0 ∨ 0 < -a) ∧ ¬(0 < a ∧ a = 0) ∧
    ¬(0 < a ∧ 0 < -a) ∧ ¬(a = 0 ∧ 0 < -a) := by
  rcases lt_trichotomy a 0 with h|h|h <;> simp [h, neg_pos] <;> grind

theorem p037_l51 (x : ℝ) :
    (x ∈ Ioi (0 : ℝ) ∪ {0} ↔ 0 ≤ x) ∧ (-x ∈ Ioi (0 : ℝ) ↔ x < 0) ∧
    (-x ∈ Ioi (0 : ℝ) ∪ {0} ↔ x ≤ 0) := by
  simp only [mem_union, mem_Ioi, mem_singleton_iff, neg_pos, neg_eq_zero]
  grind

theorem definition_2_1_6_a (a b : ℝ) : a-b ∈ Ioi (0 : ℝ) ↔ b < a := mem_Ioi.trans sub_pos

theorem definition_2_1_6_b (a b : ℝ) : a-b ∈ Ioi (0 : ℝ) ∪ {0} ↔ b ≤ a :=
  (p037_l51 _).1.trans sub_nonneg

theorem p038_l03 (a b : ℝ) :
    (a < b ∨ a = b ∨ b < a) ∧ (a < b → a ≠ b ∧ ¬ b < a) ∧
    (b < a → a ≠ b) ∧ (a ≤ b → b ≤ a → a = b) :=
  ⟨lt_trichotomy _ _, fun h => ⟨h.ne,h.not_gt⟩, fun h => h.ne', le_antisymm⟩

theorem p038_l09 (a b c : ℝ) : (b ∈ Ioo a c ↔ a < b ∧ b < c) ∧
    (b ∈ Ico a c ↔ a ≤ b ∧ b < c) ∧ (b ∈ Icc a c ↔ a ≤ b ∧ b ≤ c) ∧
    (b ∈ Ioc a c ↔ a < b ∧ b ≤ c) := ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem theorem_2_1_7_a (a b c : ℝ) (h : b < a) (k : c < b) : c < a := k.trans h

theorem theorem_2_1_7_b (a b c : ℝ) (h : b < a) : b+c < a+c := by linarith

theorem theorem_2_1_7_c (a b c : ℝ) (h : b < a) :
    (0 < c → c*b < c*a) ∧ (c < 0 → c*a < c*b) :=
  ⟨mul_lt_mul_of_pos_left h, mul_lt_mul_of_neg_left h⟩

theorem theorem_2_1_8_a (a : ℝ) (ha : a ≠ 0) : 0 < a^2 := sq_pos_of_ne_zero ha

theorem theorem_2_1_8_b : (0 : ℝ) < 1 := one_pos

theorem theorem_2_1_8_c (n : ℕ) (hn : 0 < n) : (0 : ℝ) < n := by exact_mod_cast hn

theorem p038_l54 (a : ℝ) (h : 0 < a) :
    0 < (1/2 : ℝ) ∧ a/2 ∈ Ioo 0 a ∧ ¬ IsLeast (Ioi 0) a :=
  ⟨by norm_num, ⟨by linarith,by linarith⟩, fun hl =>
    (half_lt_self h).not_ge (hl.2 (half_pos h))⟩

theorem theorem_2_1_9 (a : ℝ) (h : 0 ≤ a) (k : ∀ ε > 0, a < ε) : a = 0 :=
  h.eq_or_lt.elim Eq.symm (fun ha => (lt_irrefl a (k a ha)).elim)

theorem remark_2_1_9 (a : ℝ) (h : 0 ≤ a) (k : ∀ ε > 0, a ≤ ε) : a = 0 :=
  theorem_2_1_9 a h fun ε he => (k _ (half_pos he)).trans_lt (half_lt_self he)

theorem p039_l18 : ∃ a b : ℝ, 0 < a*b ∧ a < 0 ∧ b < 0 := ⟨-1,-1,by norm_num⟩

theorem theorem_2_1_10 (a b : ℝ) : 0 < a*b ↔ 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 :=
  mul_pos_iff

theorem p039_l27 (a b : ℝ) (h : 0 < a*b) : a ≠ 0 ∧ b ≠ 0 ∧
    (1/a)*(a*b) = b ∧ (0 < 1/a ↔ 0 < a) ∧ (1/a < 0 ↔ a < 0) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h.ne'
  simp [ha,hb,← mul_assoc]

theorem corollary_2_1_11 (a b : ℝ) : a*b < 0 ↔ a < 0 ∧ 0 < b ∨ 0 < a ∧ b < 0 :=
  mul_neg_iff.trans or_comm

theorem example_2_1_12_a (x : ℝ) : 2*x+3 ≤ 6 ↔ x ≤ 3/2 := by constructor <;> intro <;> linarith

theorem example_2_1_12_b (x : ℝ) : 2 < x^2+x ↔ 1 < x ∨ x < -2 := by
  rw [← sub_pos, show x^2+x-2 = (x-1)*(x+2) by ring, theorem_2_1_10]
  grind

theorem example_2_1_12_c (x : ℝ) :
    x+2 ≠ 0 ∧ (2*x+1)/(x+2) < 1 ↔ -2 < x ∧ x < 1 := by
  rcases lt_trichotomy (x+2) 0 with h|h|h
  · rw [div_lt_iff_of_neg h]; grind
  · grind
  · rw [div_lt_iff₀ h]; grind

theorem example_2_1_13_a (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a < b ↔ a^2 < b^2) ∧ (a < b ↔ Real.sqrt a < Real.sqrt b) :=
  ⟨(sq_lt_sq₀ ha hb).symm,(Real.sqrt_lt_sqrt_iff ha).symm⟩

theorem example_2_1_13_a_weak (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ≤ b ↔ a^2 ≤ b^2) ∧ (a ≤ b ↔ Real.sqrt a ≤ Real.sqrt b) :=
  ⟨(sq_le_sq₀ ha hb).symm,(Real.sqrt_le_sqrt_iff hb).symm⟩

def p040_l52 (a b : ℝ) := ((a+b)/2, Real.sqrt (a*b))

theorem example_2_1_13_b (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a*b) ≤ (a+b)/2 ∧ (Real.sqrt (a*b) = (a+b)/2 ↔ a = b) := by
  have h := Real.sq_sqrt (mul_pos ha hb).le
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a-b)]⟩, ?_⟩
  constructor
  · intro e
    rw [e] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (show (a-b)^2 = 0 by nlinarith))
  · rintro rfl
    rw [← sq, Real.sqrt_sq ha.le]
    ring

theorem remark_2_1_13 (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, a i) ^ (1/(n : ℝ)) ≤ (∑ i, a i)/n ∧
    ((∏ i, a i) ^ (1/(n : ℝ)) = (∑ i, a i)/n ↔ ∀ i j, a i = a j) := by
  let w := fun _ : Fin n => 1/(n : ℝ)
  have hw (i : Fin n) (_ : i ∈ Finset.univ) : 0 < w i := by unfold w; positivity
  have hs : ∑ i, w i = 1 := by
    have h : (n : ℝ) ≠ 0 := by positivity
    simp [w, h]
  have hp (s : Finset (Fin n)) : (∏ i ∈ s, a i) ^ (1/(n : ℝ)) = ∏ i ∈ s, a i ^ w i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (ha i).le (Finset.prod_nonneg fun j _ => (ha j).le), ih]
  have he : (∑ i, w i * a i) = (∑ i, a i)/n := by
    unfold w
    rw [← Finset.mul_sum]
    ring
  rw [hp, ← he]
  exact ⟨Real.geom_mean_le_arith_mean_weighted _ w a (fun i hi => (hw i hi).le) hs
    (fun i _ => (ha i).le), by
      simpa using Real.geom_mean_eq_arith_mean_weighted_iff_of_pos _ w a hw hs
        (fun i _ => (ha i).le)⟩

theorem example_2_1_13_c (x : ℝ) (hx : -1 < x) (n : ℕ) :
    1+n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg x)])
      (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x))

abbrev PositiveCone := @property_2_1_5
abbrev PositiveSum := @property_2_1_5_i
abbrev PositiveProduct := @property_2_1_5_ii
abbrev SignPartition := @property_2_1_5_iii
abbrev SignConventions := @p037_l51
abbrev StrictDifference := @definition_2_1_6_a
abbrev WeakDifference := @definition_2_1_6_b
abbrev ComparisonPartition := @p038_l03
abbrev DoubleInequality := @p038_l09
abbrev StrictTransitivity := @theorem_2_1_7_a
abbrev TranslationOrder := @theorem_2_1_7_b
abbrev ScalarOrder := @theorem_2_1_7_c
abbrev NonzeroSquare := @theorem_2_1_8_a
abbrev PositiveOne := @theorem_2_1_8_b
abbrev NaturalPositivity := @theorem_2_1_8_c
abbrev NoLeastPositive := @p038_l54
abbrev InfinitesimalZero := @theorem_2_1_9
abbrev ClosedTolerance := @remark_2_1_9
abbrev NegativeFactors := @p039_l18
abbrev ProductSameSign := @theorem_2_1_10
abbrev RecoverFactor := @p039_l27
abbrev ProductOppositeSigns := @corollary_2_1_11
abbrev LinearSublevel := @example_2_1_12_a
abbrev QuadraticSuperlevel := @example_2_1_12_b
abbrev RationalSublevel := @example_2_1_12_c
abbrev StrictSquareAndRoot := @example_2_1_13_a
abbrev WeakSquareAndRoot := @example_2_1_13_a_weak
abbrev TwoMeans := @p040_l52
abbrev TwoTermMean := @example_2_1_13_b
abbrev FiniteMean := @remark_2_1_13
abbrev BernoulliBound := @example_2_1_13_c

end

end Bartle.RealAnalysis.Chapter02
