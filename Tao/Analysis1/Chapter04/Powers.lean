import Tao.Analysis1.Chapter02.Powers
import Tao.Analysis1.Chapter04.Distance

/-! §4.3. Induction on natural exponents, then reduction of signed exponents
to natural ones. Negative powers are used only for nonzero bases. -/

namespace Tao.Analysis1.Chapter04

abbrev definition_4_3_9 (x : ℚ) (n : ℕ) := x ^ n

abbrev RationalNaturalPower := definition_4_3_9

theorem p106_l21 (x : ℚ) (n : ℕ) :
    x ^ (0 : ℕ) = 1 ∧ (0 : ℚ) ^ (0 : ℕ) = 1 ∧ x ^ (n+1) = x ^ n * x :=
  ⟨pow_zero _, pow_zero _, pow_succ _ _⟩

abbrev RationalPowerRecursion := p106_l21

theorem definition_4_3_9_unique (x : ℚ) (f : ℕ → ℚ) (h : f 0 = 1)
    (step : ∀ n, f (n+1) = f n * x) (n : ℕ) : f n = RationalNaturalPower x n := by
  change f n = x ^ n
  induction n with
  | zero => rw [h, pow_zero]
  | succ n ih => rw [step, ih, pow_succ]

abbrev RationalPowerUnique := definition_4_3_9_unique

theorem p106_l17 (x n : ℕ) : (Chapter02.PowerByMultiplying x n : ℚ) = (x : ℚ) ^ n := by
  rw [Chapter02.RepeatedMultiplicationEqualsNatPow, Nat.cast_pow]

abbrev RationalPowersExtendNatural := p106_l17

theorem proposition_4_3_10_a_add (x : ℚ) (n m : ℕ) : x^n * x^m = x^(n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x m, ← mul_assoc, ih, Nat.add_succ, pow_succ x (n+m)]

abbrev NaturalPowerAdd := proposition_4_3_10_a_add

theorem proposition_4_3_10_a_mul (x : ℚ) (n m : ℕ) : (x^n)^m = x^(n*m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, NaturalPowerAdd, Nat.mul_succ]

abbrev NaturalPowerIterate := proposition_4_3_10_a_mul

theorem proposition_4_3_10_a_product (x y : ℚ) (n : ℕ) : (x*y)^n = x^n * y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ x, pow_succ y]; ring

abbrev NaturalPowerProduct := proposition_4_3_10_a_product

theorem proposition_4_3_10_b (x : ℚ) (n : ℕ) (hn : 0 < n) : x^n = 0 ↔ x = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, mul_eq_zero]
    cases n with
    | zero => simp
    | succ n => rw [ih (Nat.succ_pos n), or_self]

abbrev NaturalPowerZeroIff := proposition_4_3_10_b

theorem proposition_4_3_10_c_weak (x y : ℚ) (n : ℕ) (h : y ≤ x) (hy : 0 ≤ y) :
    y^n ≤ x^n ∧ 0 ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨mul_le_mul ih.1 h hy (ih.2.trans ih.1), mul_nonneg ih.2 hy⟩

abbrev NaturalPowerWeakOrder := proposition_4_3_10_c_weak

theorem proposition_4_3_10_c_strict (x y : ℚ) (n : ℕ) (h : y < x) (hy : 0 ≤ y)
    (hn : 0 < n) : y^n < x^n ∧ 0 ≤ y^n := by
  cases n with
  | zero => omega
  | succ n =>
    have hxy := NaturalPowerWeakOrder x y n h.le hy
    have hx : 0 < x := hy.trans_lt h
    rw [pow_succ, pow_succ]
    exact ⟨(mul_le_mul_of_nonneg_right hxy.1 hy).trans_lt
      (mul_lt_mul_of_pos_left h (pow_pos hx n)), mul_nonneg hxy.2 hy⟩

abbrev NaturalPowerStrictOrder := proposition_4_3_10_c_strict

theorem proposition_4_3_10_d (x : ℚ) (n : ℕ) : |x^n| = |x|^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, (AbsoluteValueProduct _ _).1, ih, pow_succ]

abbrev NaturalPowerAbsolute := proposition_4_3_10_d

theorem exercise_4_3_3 (x y : ℚ) (n m : ℕ) :
    (x^n * x^m = x^(n+m) ∧ (x^n)^m = x^(n*m) ∧ (x*y)^n = x^n * y^n) ∧
    (0 < n → (x^n = 0 ↔ x = 0)) ∧
    (y ≤ x → 0 ≤ y → y^n ≤ x^n ∧ 0 ≤ y^n) ∧
    (y < x → 0 ≤ y → 0 < n → y^n < x^n ∧ 0 ≤ y^n) ∧ |x^n| = |x|^n :=
  ⟨⟨NaturalPowerAdd x n m, NaturalPowerIterate x n m, NaturalPowerProduct x y n⟩,
    NaturalPowerZeroIff x n, NaturalPowerWeakOrder x y n, NaturalPowerStrictOrder x y n,
    NaturalPowerAbsolute x n⟩

abbrev NaturalExponentLaws := exercise_4_3_3

def definition_4_3_11 (x : ℚ) (_hx : x ≠ 0) (n : ℕ) (_hn : 0 < n) : ℚ := 1 / x^n

abbrev NegativePower := definition_4_3_11

theorem definition_4_3_11_eq (x : ℚ) (hx : x ≠ 0) (n : ℕ) (hn : 0 < n) :
    x^n ≠ 0 ∧ x^(-(n : ℤ)) = NegativePower x hx n hn := by
  refine ⟨mt (NaturalPowerZeroIff x n hn).mp hx, ?_⟩
  change x^(-(n : ℤ)) = 1 / x^n
  rw [zpow_neg, zpow_natCast, one_div]

abbrev NegativePowerBridge := definition_4_3_11_eq

theorem p107_l07 (x : ℚ) (hx : x ≠ 0) :
    x^(-3 : ℤ) = 1 / x^(3 : ℕ) ∧ 1 / x^(3 : ℕ) = 1 / (x*x*x) :=
  ⟨(NegativePowerBridge x hx 3 (by decide)).2, by rw [show x*x*x = x^(3 : ℕ) by ring]⟩

abbrev NegativeCube := p107_l07

private theorem signedNat (n : ℤ) : (∃ a : ℕ, n = a) ∨ (∃ a : ℕ, n = -(a : ℤ)) := by
  rcases le_total 0 n with h | h
  · exact .inl ⟨n.toNat, by omega⟩
  · exact .inr ⟨(-n).toNat, by omega⟩

theorem p107_l08 (x : ℚ) (hx : x ≠ 0) (a b : ℕ) :
    x^((a : ℤ) - b) = x^a / x^b := by
  have nz (n : ℕ) : x^n ≠ 0 := by
    cases n with
    | zero => simp
    | succ n => exact mt (NaturalPowerZeroIff x _ (Nat.succ_pos n)).mp hx
  rcases le_total b a with h | h
  · rw [show (a : ℤ) - b = ↑(a-b : ℕ) by omega, zpow_natCast, eq_div_iff (nz b),
      NaturalPowerAdd, Nat.sub_add_cancel h]
  · rw [show (a : ℤ) - b = -(↑(b-a : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      ← one_div, div_eq_div_iff (nz _) (nz _), one_mul, NaturalPowerAdd, Nat.add_sub_of_le h]

abbrev PowerOfDifference := p107_l08

theorem proposition_4_3_12_a_add (x : ℚ) (hx : x ≠ 0) (n m : ℤ) :
    x^n * x^m = x^(n+m) := by
  obtain ⟨a,b,hn⟩ : ∃ a b : ℕ, n = (a : ℤ) - b := ⟨n.toNat, (-n).toNat, by omega⟩
  obtain ⟨c,d,hm⟩ : ∃ c d : ℕ, m = (c : ℤ) - d := ⟨m.toNat, (-m).toNat, by omega⟩
  rw [show n+m = (↑(a+c) : ℤ) - ↑(b+d) by omega, hn, hm, PowerOfDifference x hx,
    PowerOfDifference x hx, PowerOfDifference x hx, div_mul_div_comm,
    NaturalPowerAdd, NaturalPowerAdd]

abbrev IntegerPowerAdd := proposition_4_3_12_a_add

theorem proposition_4_3_12_a_mul (x : ℚ) (_hx : x ≠ 0) (n m : ℤ) :
    (x^n)^m = x^(n*m) := by
  rcases signedNat n with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases signedNat m with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [neg_mul, mul_neg, neg_neg, ← Nat.cast_mul, zpow_neg, zpow_natCast,
      inv_pow, inv_inv, NaturalPowerIterate]

abbrev IntegerPowerIterate := proposition_4_3_12_a_mul

theorem proposition_4_3_12_a_product (x y : ℚ) (_hx : x ≠ 0) (_hy : y ≠ 0) (n : ℤ) :
    (x*y)^n = x^n * y^n := by
  rcases signedNat n with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp only [zpow_neg, zpow_natCast, NaturalPowerProduct, mul_inv]

abbrev IntegerPowerProduct := proposition_4_3_12_a_product

theorem proposition_4_3_12_b_pos (x y : ℚ) (n : ℤ) (h : y ≤ x) (hy : 0 < y) (hn : 0 < n) :
    y^n ≤ x^n ∧ 0 < y^n := by
  obtain ⟨a, _, rfl⟩ := (IntegerSignsByNaturals n).1.mp hn
  rw [zpow_natCast, zpow_natCast]
  exact ⟨(NaturalPowerWeakOrder x y a h hy.le).1, pow_pos hy a⟩

abbrev PositiveExponentOrder := proposition_4_3_12_b_pos

theorem proposition_4_3_12_b_neg (x y : ℚ) (n : ℤ) (h : y ≤ x) (hy : 0 < y) (hn : n < 0) :
    0 < x^n ∧ x^n ≤ y^n := by
  obtain ⟨a, _, rfl⟩ := (IntegerSignsByNaturals n).2.mp hn
  simp only [zpow_neg, zpow_natCast]
  have hx := pow_pos (hy.trans_le h) a
  exact ⟨inv_pos.mpr hx, (inv_le_inv₀ hx (pow_pos hy a)).mpr
    (NaturalPowerWeakOrder x y a h hy.le).1⟩

abbrev NegativeExponentOrder := proposition_4_3_12_b_neg

theorem proposition_4_3_12_c (x y : ℚ) (n : ℤ) (hx : 0 < x) (hy : 0 < y) (hn : n ≠ 0)
    (e : x^n = y^n) : x = y := by
  have aux (a : ℕ) (ha : 0 < a) (k : x^a = y^a) : x = y := by
    rcases lt_trichotomy x y with h | h | h
    · exact ((NaturalPowerStrictOrder y x a h hx.le ha).1.ne k).elim
    · exact h
    · exact ((NaturalPowerStrictOrder x y a h hy.le ha).1.ne k.symm).elim
  rcases lt_trichotomy 0 n with h | h | h
  · obtain ⟨a, ha, rfl⟩ := (IntegerSignsByNaturals n).1.mp h
    exact aux a ha (by simpa only [zpow_natCast] using e)
  · exact (hn h.symm).elim
  · obtain ⟨a, ha, rfl⟩ := (IntegerSignsByNaturals n).2.mp h
    exact aux a ha (by simpa only [zpow_neg, zpow_natCast, inv_inj] using e)

abbrev NonzeroExponentInjective := proposition_4_3_12_c

theorem proposition_4_3_12_d (x : ℚ) (_hx : x ≠ 0) (n : ℤ) : |x^n| = |x|^n := by
  rcases signedNat n with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp only [zpow_neg, zpow_natCast, abs_inv, NaturalPowerAbsolute]

abbrev IntegerPowerAbsolute := proposition_4_3_12_d

theorem exercise_4_3_4 (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (n m : ℤ) :
    (x^n * x^m = x^(n+m) ∧ (x^n)^m = x^(n*m) ∧ (x*y)^n = x^n * y^n) ∧
    (y ≤ x → 0 < y → 0 < n → y^n ≤ x^n ∧ 0 < y^n) ∧
    (y ≤ x → 0 < y → n < 0 → 0 < x^n ∧ x^n ≤ y^n) ∧
    (0 < x → 0 < y → n ≠ 0 → x^n = y^n → x = y) ∧ |x^n| = |x|^n :=
  ⟨⟨IntegerPowerAdd x hx n m, IntegerPowerIterate x hx n m, IntegerPowerProduct x y hx hy n⟩,
    PositiveExponentOrder x y n, NegativeExponentOrder x y n, NonzeroExponentInjective x y n,
    IntegerPowerAbsolute x hx n⟩

abbrev IntegerExponentLaws := exercise_4_3_4

theorem exercise_4_3_5_induction (n : ℕ) : n + 1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

abbrev TwoPowerInduction := exercise_4_3_5_induction

theorem exercise_4_3_5 (N : ℤ) (h : 0 < N) : (N : ℚ) ≤ (2 : ℚ)^N := by
  obtain ⟨n, _, rfl⟩ := (IntegerSignsByNaturals N).1.mp h
  rw [zpow_natCast, Int.cast_natCast]
  exact_mod_cast (Nat.le_succ n).trans (TwoPowerInduction n)

abbrev TwoPowerDominatesExponent := exercise_4_3_5

end Tao.Analysis1.Chapter04
