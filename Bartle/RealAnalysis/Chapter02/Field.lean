import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! §2.1. Scalar laws and the reduced-fraction argument. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem p034_l21 : Nonempty (Field ℝ) ∧ IsStrictOrderedRing ℝ ∧
    ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ u, IsLUB S u :=
  ⟨⟨inferInstance⟩, inferInstance, fun _ h b => ⟨_, isLUB_csSup h b⟩⟩

abbrev p035_l03 (α : Type*) := α → α → α

theorem p034_l56 : ∃ add mul : p035_l03 ℝ, ∀ a b, add a b = a+b ∧ mul a b = a*b :=
  ⟨(· + ·),(· * ·),fun _ _ => ⟨rfl,rfl⟩⟩

theorem property_2_1_1_a1 (a b : ℝ) : a+b = b+a := add_comm a b

theorem property_2_1_1_a2 (a b c : ℝ) : a+b+c = a+(b+c) := add_assoc a b c

theorem property_2_1_1_a3 (a : ℝ) : 0+a = a ∧ a+0 = a := ⟨zero_add a, add_zero a⟩

theorem property_2_1_1_a4 (a : ℝ) : a + -a = 0 ∧ -a+a = 0 := by simp

theorem property_2_1_1_m1 (a b : ℝ) : a*b = b*a := mul_comm a b

theorem property_2_1_1_m2 (a b c : ℝ) : a*b*c = a*(b*c) := mul_assoc a b c

theorem property_2_1_1_m3 (a : ℝ) : (1 : ℝ) ≠ 0 ∧ 1*a = a ∧ a*1 = a :=
  ⟨one_ne_zero, one_mul a, mul_one a⟩

theorem property_2_1_1_m4 (a : ℝ) (h : a ≠ 0) : a*(1/a) = 1 ∧ (1/a)*a = 1 := by
  simp [h]

theorem property_2_1_1_d (a b c : ℝ) : a*(b+c) = a*b+a*c ∧ (b+c)*a = b*a+c*a :=
  ⟨mul_add a b c, add_mul b c a⟩

theorem theorem_2_1_2_a (z a : ℝ) (h : z+a = a) : z = 0 :=
  add_right_cancel (h.trans (zero_add a).symm)

theorem theorem_2_1_2_b (u b : ℝ) (hb : b ≠ 0) (h : u*b = b) : u = 1 :=
  mul_right_cancel₀ hb (h.trans (one_mul b).symm)

theorem theorem_2_1_2_c (a : ℝ) : a*0 = 0 := by
  apply theorem_2_1_2_a _ (a*1)
  rw [← mul_add, zero_add]

theorem theorem_2_1_3_a (a b : ℝ) (ha : a ≠ 0) (h : a*b = 1) : b = 1/a :=
  mul_left_cancel₀ ha (h.trans (property_2_1_1_m4 a ha).1.symm)

theorem theorem_2_1_3_b (a b : ℝ) (h : a*b = 0) : a = 0 ∨ b = 0 := mul_eq_zero.mp h

theorem p036_l24 (a b : ℝ) : a-b = a + -b ∧ (b ≠ 0 → a/b = a*(1/b)) :=
  ⟨sub_eq_add_neg _ _, fun _ => by rw [one_div, div_eq_mul_inv]⟩

theorem p036_l29 (a : ℝ) (n : ℕ) : a^1 = a ∧ a^2 = a*a ∧ a^3 = a^2*a ∧
    a^(n+1) = a^n*a ∧ (a ≠ 0 → a^0 = 1 ∧ a^(-(n : ℤ)) = (1/a)^n) :=
  ⟨pow_one _, sq _, pow_succ a 2, pow_succ _ _, fun _ => by simp [inv_pow]⟩

theorem p036_l40 (n : ℕ) : n • (1 : ℝ) = n ∧ ((0 : ℤ) : ℝ) = 0 ∧
    n • (-1 : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) := by simp

theorem p036_l45 (x : ℝ) : x ∈ range ((↑) : ℚ → ℝ) ↔
    ∃ b a : ℤ, a ≠ 0 ∧ x = (b : ℝ)/a := by
  rw [← not_iff_not]
  change Irrational x ↔ _
  simp [irrational_iff_ne_rational]

theorem p036_l49 : Nonempty (Field ℚ) := ⟨inferInstance⟩

theorem p036_l53 : Irrational (Real.sqrt (1^2+1^2)) := by
  rw [show (1 : ℝ)^2+1^2 = 2 by norm_num]
  exact irrational_sqrt_two

abbrev p036_l56 := Irrational

theorem p037_l07 (n : ℕ) (hn : 0 < n) :
    (Even n ↔ ∃ k : ℕ, 0 < k ∧ n = 2*k) ∧
    (Odd n ↔ ∃ k : ℕ, 0 < k ∧ n = 2*k-1) ∧ (Even n ↔ ¬ Odd n) := by
  rw [Nat.even_iff, Nat.odd_iff]
  refine ⟨⟨fun h => ⟨n/2, by omega, by omega⟩, ?_⟩,
    ⟨fun h => ⟨n/2+1, by omega, by omega⟩, ?_⟩, by omega⟩ <;>
    rintro ⟨k,hk,h⟩ <;> omega

theorem p037_l13 (r : ℚ) (k : ℕ) (hk : 0 < k) (h : r^2 = k) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ p^2 = k*q^2 := by
  have hd := r.den_pos
  have h' : (r.num : ℚ)^2 = k*(r.den : ℚ)^2 := by
    have hq : (r.den : ℚ) ≠ 0 := by positivity
    rw [← Rat.num_div_den r, div_pow, div_eq_iff (pow_ne_zero 2 hq)] at h
    exact h
  have h'' : r.num^2 = (k : ℤ)*(r.den : ℤ)^2 := by exact_mod_cast h'
  have he : r.num.natAbs^2 = k*r.den^2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs h''
  refine ⟨_, _, ?_, hd, r.reduced, he⟩
  by_contra! hz
  have hh : 0 < r.num.natAbs^2 := by rw [he]; positivity
  rw [Nat.eq_zero_of_le_zero hz] at hh
  norm_num at hh

theorem p037_l16 (n : ℕ) (hn : 0 < n) :
    Odd ((2*n-1)^2) ∧ (2*(n : ℤ)-1)^2 = 2*(2*(n : ℤ)^2-2*n+1)-1 := by
  exact ⟨Odd.pow (by rw [Nat.odd_iff]; omega), by ring⟩

private theorem prime_once (p k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) :
    ¬ ∃ r : ℚ, r^2 = ((p*k : ℕ) : ℚ) := by
  rintro ⟨r,h⟩
  have hkp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hk (dvd_zero _))
  obtain ⟨a,b,_,_,hc,he⟩ := p037_l13 r _ (Nat.mul_pos hp.pos hkp) h
  have ha : p ∣ a := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [he,mul_assoc]; exact dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := ha
  have ha : p ∣ a := ⟨u,hu⟩
  have eq : k*b^2 = p*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc, ← he, hu]
    ring
  have hb : p ∣ b := hp.dvd_of_dvd_pow
    ((hp.dvd_mul.mp (show p ∣ k*b^2 by rw [eq]; exact dvd_mul_right _ _)).resolve_left hk)
  have hd := Nat.dvd_gcd ha hb
  rw [hc.gcd_eq_one] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

theorem theorem_2_1_4 : ¬ ∃ r : ℚ, r^2 = 2 := by
  simpa using prime_once 2 1 Nat.prime_two (by decide)

theorem hint_2_1_6 (q : ℤ) (h : Even (3*q^2)) : Even (q^2) ∧ Even q := by
  have ho : ¬ Even (3 : ℤ) := by decide
  have he := (Int.even_mul.mp h).resolve_left ho
  exact ⟨he,(Int.even_pow.mp he).1⟩

theorem exercise_2_1_6 : ¬ ∃ s : ℚ, s^2 = 6 := by
  have h := prime_once 2 3 Nat.prime_two (by decide)
  norm_num at h
  exact fun ⟨s,hs⟩ => h s hs

theorem hint_2_1_7 (p : ℕ) : ∃ m : ℕ, p = 3*m ∨ p = 3*m+1 ∨ p = 3*m+2 :=
  ⟨p/3, by omega⟩

theorem exercise_2_1_7 : ¬ ∃ t : ℚ, t^2 = 3 := by
  simpa using prime_once 3 1 Nat.prime_three (by decide)

abbrev CompleteOrderedField := @p034_l21
abbrev BinaryOperation := @p035_l03
abbrev RealField := @p034_l56
abbrev AdditionCommutes := @property_2_1_1_a1
abbrev AdditionAssociates := @property_2_1_1_a2
abbrev AdditiveIdentity := @property_2_1_1_a3
abbrev AdditiveInverse := @property_2_1_1_a4
abbrev MultiplicationCommutes := @property_2_1_1_m1
abbrev MultiplicationAssociates := @property_2_1_1_m2
abbrev MultiplicativeIdentity := @property_2_1_1_m3
abbrev MultiplicativeInverse := @property_2_1_1_m4
abbrev BothDistributiveLaws := @property_2_1_1_d
abbrev ZeroUnique := @theorem_2_1_2_a
abbrev UnitUnique := @theorem_2_1_2_b
abbrev ZeroAbsorbs := @theorem_2_1_2_c
abbrev ReciprocalUnique := @theorem_2_1_3_a
abbrev ZeroProduct := @theorem_2_1_3_b
abbrev DifferencesAndQuotients := @p036_l24
abbrev IntegerPowers := @p036_l29
abbrev IntegerEmbedding := @p036_l40
abbrev RationalReals := @p036_l45
abbrev RationalField := @p036_l49
abbrev UnitDiagonal := @p036_l53
abbrev IrrationalReal := @p036_l56
abbrev PositiveParity := @p037_l07
abbrev ReducedSquare := @p037_l13
abbrev OddSquare := @p037_l16
abbrev NoRationalSquareTwo := @theorem_2_1_4
abbrev TripleSquareParity := @hint_2_1_6
abbrev NoRationalSquareSix := @exercise_2_1_6
abbrev ThreeResidues := @hint_2_1_7
abbrev NoRationalSquareThree := @exercise_2_1_7

end

end Bartle.RealAnalysis.Chapter02
