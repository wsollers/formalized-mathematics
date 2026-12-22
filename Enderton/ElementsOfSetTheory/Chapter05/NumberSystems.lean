import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter05

def p101_l43 (a b : ℕ × ℕ) := a.1 + b.2 = b.1 + a.2
abbrev EqualDifference := @p101_l43

def difference (a : ℕ × ℕ) : ℤ := (a.1 : ℤ) - a.2

theorem agree (a b : ℕ × ℕ) : p101_l43 a b ↔ difference a = difference b := by
  unfold p101_l43 difference
  omega

theorem theorem_5ZA : Equivalence p101_l43 := by
  exact ⟨fun x => (agree x x).mpr rfl, fun {a b} h => (agree b a).mpr ((agree a b).mp h).symm,
    fun {a b c} h k => (agree a c).mpr (((agree a b).mp h).trans ((agree b c).mp k))⟩
abbrev IntegerEquivalence := @theorem_5ZA

abbrev p102_l06 := Quotient (⟨p101_l43, theorem_5ZA⟩ : Setoid (ℕ × ℕ))
abbrev IntegerClasses := @p102_l06

theorem lemma_5ZB {a b c d : ℕ × ℕ} (h : p101_l43 a b) (k : p101_l43 c d) :
    p101_l43 (a.1+c.1, a.2+c.2) (b.1+d.1, b.2+d.2) := by
  unfold p101_l43 at *
  dsimp
  omega
abbrev AdditionRespectsNames := @lemma_5ZB

theorem theorem_5ZC (a b c : ℤ) : a+b = b+a ∧ a+b+c = a+(b+c) := ⟨add_comm .., add_assoc ..⟩
abbrev IntegerAdditiveLaws := @theorem_5ZC

theorem theorem_5ZD (a : ℤ) : a+0 = a ∧ ∃ b, a+b = 0 := ⟨add_zero _, -a, add_neg_cancel _⟩
abbrev IntegerIdentityAndInverses := @theorem_5ZD

theorem theorem_5ZF (a b c : ℤ) : a*b = b*a ∧ a*b*c = a*(b*c) ∧ a*(b+c) = a*b+a*c :=
  ⟨mul_comm .., mul_assoc .., mul_add ..⟩
abbrev IntegerMultiplicativeLaws := @theorem_5ZF

theorem theorem_5ZG (a b : ℤ) : a*1 = a ∧ (0:ℤ) ≠ 1 ∧ (a*b = 0 → a = 0 ∨ b = 0) :=
  ⟨mul_one _, zero_ne_one, mul_eq_zero.mp⟩
abbrev IntegerDomain := @theorem_5ZG

theorem theorem_5ZJ (a b c : ℤ) : (a < b ↔ a+c < b+c) ∧ (0 < c → (a < b ↔ a*c < b*c)) :=
  ⟨by omega, fun h => (mul_lt_mul_iff_left₀ h).symm⟩
abbrev IntegerOrderOperations := @theorem_5ZJ

theorem corollary_5ZK (a b c : ℤ) : (a+c = b+c → a = b) ∧ (a*c = b*c → c ≠ 0 → a = b) :=
  ⟨add_right_cancel, fun e h => mul_right_cancel₀ h e⟩
abbrev IntegerCancellation := @corollary_5ZK

theorem theorem_5ZL : Function.Injective (fun n : ℕ => (n : ℤ)) ∧ ∀ m n : ℕ,
    ((m+n : ℕ) : ℤ) = (m : ℤ)+n ∧ ((m*n : ℕ) : ℤ) = (m : ℤ)*n ∧ (m < n ↔ (m : ℤ) < n) :=
  ⟨Nat.cast_injective, fun _ _ => ⟨Nat.cast_add .., Nat.cast_mul .., Nat.cast_lt.symm⟩⟩
abbrev NaturalIntegerEmbedding := @theorem_5ZL

theorem exercise_5_1 : ¬ ∃ F : ℤ → ℤ, ∀ m n : ℕ, F (difference (m,n)) = difference (m+n,n) := by
  rintro ⟨F, h⟩
  have a := h 0 0
  have b := h 1 1
  norm_num [difference] at a b
  exact zero_ne_one (a.symm.trans b)
abbrev AmbiguousFirstRule := @exercise_5_1

theorem exercise_5_2 : ∃ G : ℤ → ℤ, ∀ m n : ℕ, G (difference (m,n)) = difference (m,m) :=
  ⟨fun _ => 0, fun m _ => (sub_self (m : ℤ)).symm⟩
abbrev ConstantZeroRule := @exercise_5_2

theorem exercise_5_3 : ∃ H : ℤ → ℤ, ∀ m n : ℕ, H (difference (m,n)) = difference (n,m) :=
  ⟨Neg.neg, fun m n => neg_sub (m : ℤ) n⟩
abbrev SwapNegates := @exercise_5_3

theorem exercise_5_4 (a b c : ℤ) : a+b+c = a+(b+c) := (theorem_5ZC a b c).2
abbrev AssociativeIntegerAddition := @exercise_5_4

theorem exercise_5_5 (m n p q : ℕ) : difference (m,n) - difference (p,q) = difference (m+q,n+p) := by
  simp only [difference, Nat.cast_add]; ring
abbrev DifferenceFormula := @exercise_5_5

theorem exercise_5_6 (a : ℤ) : a * 0 = 0 := mul_zero _
abbrev IntegerTimesZero := @exercise_5_6

theorem exercise_5_7 (a b : ℤ) : a * (-b) = (-a)*b ∧ (-a)*b = -(a*b) :=
  ⟨(mul_neg ..).trans (neg_mul ..).symm, neg_mul ..⟩
abbrev NegativeProduct := @exercise_5_7

theorem exercise_5_8 (m n : ℕ) : ((m+n : ℕ) : ℤ) = (m : ℤ)+n ∧ ((m*n : ℕ) : ℤ) = (m : ℤ)*n ∧
    (m < n ↔ (m : ℤ) < n) := theorem_5ZL.2 m n
abbrev EmbeddingLaws := @exercise_5_8

theorem exercise_5_9 (m n : ℕ) : difference (m,n) = (m : ℤ) - n := rfl
abbrev PairAsSubtraction := @exercise_5_9

abbrev p112_l12 := ℤ × {d : ℤ // d ≠ 0}
abbrev Fraction := @p112_l12

def p112_l17 (a b : p112_l12) := a.1 * b.2.val = b.1 * a.2.val
abbrev EqualFraction := @p112_l17

theorem theorem_5QA : Equivalence p112_l17 := by
  refine ⟨fun _ => rfl, fun h => Eq.symm h, ?_⟩
  intro a b c h k
  unfold p112_l17 at *
  apply mul_right_cancel₀ b.2.property
  calc
    _ = (a.1 * b.2.val) * c.2.val := by ring
    _ = (b.1 * c.2.val) * a.2.val := by rw [h]; ring
    _ = _ := by rw [k]; ring
abbrev FractionEquivalence := @theorem_5QA

theorem theorem_5QC (p q r : ℚ) : p+q+r = p+(q+r) ∧ q+r = r+q ∧ r+0 = r ∧ ∃ s, r+s = 0 :=
  ⟨add_assoc .., add_comm .., add_zero _, -r, add_neg_cancel _⟩
abbrev RationalAdditiveLaws := @theorem_5QC

theorem theorem_5QE (p q r : ℚ) : p*q*r = p*(q*r) ∧ q*r = r*q ∧ p*(q+r) = p*q+p*r :=
  ⟨mul_assoc .., mul_comm .., mul_add ..⟩
abbrev RationalMultiplicativeLaws := @theorem_5QE

theorem theorem_5QF {r : ℚ} (h : r ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ r*q = 1 := ⟨r⁻¹, inv_ne_zero h, mul_inv_cancel₀ h⟩
abbrev RationalInverses := @theorem_5QF

theorem corollary_5QG {p q : ℚ} (h : p ≠ 0) (k : q ≠ 0) : p*q ≠ 0 := mul_ne_zero h k
abbrev NonzeroRationalProduct := @corollary_5QG

theorem theorem_5QK (p q r : ℚ) : (p+r = q+r → p = q) ∧ (p*r = q*r → r ≠ 0 → p = q) :=
  ⟨add_right_cancel, fun e h => mul_right_cancel₀ h e⟩
abbrev RationalCancellation := @theorem_5QK

theorem exercise_5_10 (r : ℚ) : r * 0 = 0 := mul_zero _
abbrev RationalTimesZero := @exercise_5_10

theorem exercise_5_12 (r : ℚ) : r < 0 ↔ 0 < -r := neg_pos.symm
abbrev NegativeRational := @exercise_5_12

theorem exercise_5_14 {p q : ℚ} (h : p < q) : ∃ r, p < r ∧ r < q := exists_between h
abbrev RationalDensity := @exercise_5_14

def p123_l11 (x : Set ℚ) := x.Nonempty ∧ x ≠ Set.univ ∧ (∀ q ∈ x, ∀ r < q, r ∈ x) ∧ ∀ q ∈ x, ∃ r ∈ x, q < r
abbrev DedekindCut := @p123_l11

theorem exercise_5_15 {A : Set (Set ℚ)} (h : ∀ x ∈ A, p123_l11 x) :
    (∀ q ∈ ⋃₀ A, ∀ r < q, r ∈ ⋃₀ A) ∧ ∀ q ∈ ⋃₀ A, ∃ r ∈ ⋃₀ A, q < r := by
  constructor
  · rintro q ⟨x,hx,hq⟩ r hr
    exact ⟨x,hx,(h x hx).2.2.1 q hq r hr⟩
  · rintro q ⟨x,hx,hq⟩
    obtain ⟨r,t,lt⟩ := (h x hx).2.2.2 q hq
    exact ⟨r, ⟨x,hx,t⟩, lt⟩
abbrev UnionHasCutShape := @exercise_5_15

theorem theorem_5RB {A : Set (Set ℚ)} (h : ∀ x ∈ A, p123_l11 x) (ne : A.Nonempty)
    (bound : ∃ b, p123_l11 b ∧ ∀ x ∈ A, x ⊆ b) : p123_l11 (⋃₀ A) ∧ IsLUB A (⋃₀ A) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨q,hq⟩ := (h x hx).1
  obtain ⟨b,hb,ub⟩ := bound
  refine ⟨⟨⟨q, x, hx, hq⟩, ?_, exercise_5_15 h⟩, fun _ t => Set.subset_sUnion_of_mem t, ?_⟩
  · intro e
    have sub := Set.sUnion_subset ub
    rw [e] at sub
    exact hb.2.1 (Set.Subset.antisymm (Set.subset_univ _) sub)
  · exact fun _ t => Set.sUnion_subset fun _ k => t k
abbrev SupremumOfCuts := @theorem_5RB

theorem exercise_5_20 (x : ℝ) : 0 ≤ |x| := abs_nonneg _
abbrev AbsoluteValueNonnegative := @exercise_5_20

theorem exercise_5_21 {x y : ℝ} (h : x < y) : ∃ r : ℚ, x < r ∧ (r : ℝ) < y := exists_rat_btwn h
abbrev RationalBetweenReals := @exercise_5_21

end Enderton.ElementsOfSetTheory.Chapter05
