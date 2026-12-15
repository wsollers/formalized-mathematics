import Tao.Analysis1.Chapter04.Interspersing
import Tao.Analysis1.Chapter04.Powers
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Monotone.Basic

/-! §4.4. Infinite descent for natural numbers and the missing rational square.
The descent does not presuppose that a fraction is in lowest terms. -/

namespace Tao.Analysis1.Chapter04

def exercise_4_4_2_def {α : Type*} [LT α] (a : ℕ → α) := ∀ n, a (n+1) < a n

abbrev InfiniteDescent := @exercise_4_4_2_def

theorem exercise_4_4_2_iff {α : Type*} [Preorder α] (a : ℕ → α) :
    InfiniteDescent a ↔ StrictAnti a :=
  ⟨strictAnti_nat_of_succ_lt, fun h n => h (Nat.lt_succ_self n)⟩

abbrev DescentIffStrictAnti := @exercise_4_4_2_iff

theorem exercise_4_4_2_a_hint (a : ℕ → ℕ) (h : InfiniteDescent a) (k : ℕ) :
    ∀ n, k ≤ a n := by
  induction k with
  | zero => exact fun n => Nat.zero_le _
  | succ k ih => exact fun n => Nat.succ_le_of_lt ((ih (n+1)).trans_lt (h n))

abbrev AllNaturalLowerBounds := exercise_4_4_2_a_hint

theorem exercise_4_4_2_a : ¬ ∃ a : ℕ → ℕ, InfiniteDescent a := by
  rintro ⟨a, h⟩
  exact (Nat.lt_succ_self (a 0)).not_ge (AllNaturalLowerBounds a h (a 0+1) 0)

abbrev NoNaturalDescent := exercise_4_4_2_a

theorem exercise_4_4_2_b_int : ∃ a : ℕ → ℤ, InfiniteDescent a := by
  refine ⟨fun n => -((n : ℤ)+1), ?_⟩
  intro n
  change -((↑(n+1) : ℤ)+1) < -((n : ℤ)+1)
  omega

abbrev DescendingIntegers := exercise_4_4_2_b_int

theorem exercise_4_4_2_b_rat : ∃ a : ℕ → ℚ, (∀ n, 0 < a n) ∧ InfiniteDescent a := by
  have hp (n : ℕ) : (0 : ℚ) < n+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  refine ⟨fun n => 1 / ((n : ℚ)+1), fun n => one_div_pos.mpr (hp n), ?_⟩
  intro n
  exact one_div_lt_one_div_of_lt (hp n) (by push_cast; linarith)

abbrev DescendingPositiveRationals := exercise_4_4_2_b_rat

theorem p108_l35_even (p : ℕ) : Even p ↔ ∃ k : ℕ, p = 2*k := even_iff_exists_two_mul

abbrev EvenByDoubling := p108_l35_even

theorem p108_l36_odd (p : ℕ) : Odd p ↔ ∃ k : ℕ, p = 2*k+1 := odd_iff_exists_bit1

abbrev OddByDoubling := p108_l36_odd

theorem exercise_4_4_3_parity (p : ℕ) : (Even p ∨ Odd p) ∧ ¬(Even p ∧ Odd p) :=
  ⟨Nat.even_or_odd p, fun h => (Nat.not_even_iff_odd.mpr h.2) h.1⟩

abbrev ParityDichotomy := exercise_4_4_3_parity

theorem exercise_4_4_3_odd (p : ℕ) (h : Odd p) : Odd (p^2) := by
  obtain ⟨k, rfl⟩ := (OddByDoubling p).mp h
  exact (OddByDoubling _).mpr ⟨2*k^2+2*k, by ring⟩

abbrev OddSquare := exercise_4_4_3_odd

theorem exercise_4_4_3_smaller (p q : ℕ) (hq : 0 < q) (e : p^2 = 2*q^2) : q < p := by
  have h : q^2 < p^2 := by
    rw [e]
    have : 0 < q^2 := pow_pos hq _
    omega
  exact (sq_lt_sq₀ (Nat.zero_le q) (Nat.zero_le p)).mp h

abbrev SmallerDenominator := exercise_4_4_3_smaller

theorem exercise_4_4_3 (p q : ℕ) :
    ((Even p ∨ Odd p) ∧ ¬(Even p ∧ Odd p)) ∧ (Odd p → Odd (p^2)) ∧
    (0 < q → p^2 = 2*q^2 → q < p) :=
  ⟨ParityDichotomy p, OddSquare p, SmallerDenominator p q⟩

abbrev SquareDescentDetails := exercise_4_4_3

theorem p108_l32 (x : ℚ) (h : x^2 = 2) : x ≠ 0 ∧ 0 < |x| ∧ |x|^2 = 2 := by
  have nz : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
  exact ⟨nz, abs_pos.mpr nz, by rw [← NaturalPowerAbsolute, h, abs_of_pos (by norm_num : (0 : ℚ) < 2)]⟩

abbrev PositiveSquareRepresentative := p108_l32

theorem p108_l34 (x : ℚ) (h : x^2 = 2) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ |x| = (p : ℚ)/q ∧ p^2 = 2*q^2 := by
  obtain ⟨_, hx, e⟩ := PositiveSquareRepresentative x h
  obtain ⟨a, b, ha, hb, hab⟩ := (PositiveRatioIff _).mpr hx
  obtain ⟨p, hp, rfl⟩ := (IntegerSignsByNaturals a).1.mp ha
  obtain ⟨q, hq, rfl⟩ := (IntegerSignsByNaturals b).1.mp hb
  simp only [Int.cast_natCast] at hab
  refine ⟨p, q, hp, hq, hab, ?_⟩
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [hab, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at e
  exact_mod_cast e

abbrev ClearSquareDenominator := p108_l34

theorem p109_l04 (p q : ℕ) (hp : 0 < p) (e : p^2 = 2*q^2) :
    p = 2*(p/2) ∧ 0 < p/2 ∧ q^2 = 2*(p/2)^2 := by
  have he : Even p := by
    rcases (ParityDichotomy p).1 with h | h
    · exact h
    · exact ((ParityDichotomy (p^2)).2
        ⟨(EvenByDoubling _).mpr ⟨q^2, e⟩, OddSquare p h⟩).elim
  obtain ⟨k, hk⟩ := (EvenByDoubling p).mp he
  have hk' : p/2 = k := by omega
  rw [hk']
  rw [hk, mul_pow, show (2 : ℕ)^2 = 4 by decide] at e
  exact ⟨hk, by omega, by omega⟩

abbrev HalveSquareNumerator := p109_l04

theorem p109_l07 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (e : p^2 = 2*q^2) :
    q < p ∧ 0 < q ∧ 0 < p/2 ∧ q^2 = 2*(p/2)^2 :=
  ⟨SmallerDenominator p q hq e, hq, (HalveSquareNumerator p q hp e).2⟩

abbrev SmallerSquareSolution := p109_l07

private def descendPair (p q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (p,q)
  | n+1 => let v := descendPair p q n; (v.2, v.1/2)

theorem p109_l12 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (e : p^2 = 2*q^2) :
    ∃ a b : ℕ → ℕ, a 0 = p ∧ b 0 = q ∧ InfiniteDescent a ∧
      ∀ n, 0 < a n ∧ 0 < b n ∧ (a n)^2 = 2*(b n)^2 ∧ a (n+1) = b n ∧ b (n+1) = a n/2 := by
  let a (n : ℕ) := (descendPair p q n).1
  let b (n : ℕ) := (descendPair p q n).2
  have inv (n : ℕ) : 0 < a n ∧ 0 < b n ∧ (a n)^2 = 2*(b n)^2 := by
    induction n with
    | zero => exact ⟨hp, hq, e⟩
    | succ n ih => exact (SmallerSquareSolution _ _ ih.1 ih.2.1 ih.2.2).2
  exact ⟨a, b, rfl, rfl, fun n => SmallerDenominator _ _ (inv n).2.1 (inv n).2.2,
    fun n => ⟨(inv n).1, (inv n).2.1, (inv n).2.2, rfl, rfl⟩⟩

abbrev IterateSquareDescent := p109_l12

theorem proposition_4_4_4 : ¬ ∃ x : ℚ, x^2 = 2 := by
  rintro ⟨x, h⟩
  obtain ⟨p, q, hp, hq, _, e⟩ := ClearSquareDenominator x h
  obtain ⟨a, _, _, _, hdesc, _⟩ := IterateSquareDescent p q hp hq e
  exact NoNaturalDescent ⟨a, hdesc⟩

abbrev NoRationalSquareRootTwo := proposition_4_4_4

end Tao.Analysis1.Chapter04
