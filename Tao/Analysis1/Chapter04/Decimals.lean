import Tao.Analysis1.Chapter04.Gaps
import Mathlib.Data.Nat.Sqrt

/-! §4.4. Decimal approximations using only integer square roots and rational
error bounds. Index n counts digits after the decimal point. -/

namespace Tao.Analysis1.Chapter04

private def digits (n : ℕ) := Nat.sqrt (2 * (10^n)^2)

def p110_l05 (n : ℕ) : ℚ := (digits n : ℚ) / 10^n

abbrev LowerDecimal := p110_l05

private theorem digits_eq (n k : ℕ) (h : k^2 ≤ 2*(10^n)^2 ∧ 2*(10^n)^2 < (k+1)^2) :
    LowerDecimal n = (k : ℚ) / 10^n := by
  have he : k = digits n := Nat.eq_sqrt'.mpr h
  exact congrArg (fun a : ℕ => (a : ℚ) / 10^n) he.symm

theorem p110_l06 :
    LowerDecimal 1 = 1.4 ∧ LowerDecimal 2 = 1.41 ∧ LowerDecimal 3 = 1.414 ∧
    LowerDecimal 4 = 1.4142 ∧ LowerDecimal 5 = 1.41421 := by
  rw [digits_eq 1 14 (by norm_num), digits_eq 2 141 (by norm_num),
    digits_eq 3 1414 (by norm_num), digits_eq 4 14142 (by norm_num),
    digits_eq 5 141421 (by norm_num)]
  norm_num

abbrev FirstFiveTruncations := p110_l06

theorem p110_l10_counterexample : (1.414 : ℚ)^2 ≠ 1.99396 := by norm_num

abbrev ThirdSquareMisprint := p110_l10_counterexample

theorem p110_l10_corrected :
    (LowerDecimal 1)^2 = 1.96 ∧ (LowerDecimal 2)^2 = 1.9881 ∧
    (LowerDecimal 3)^2 = 1.999396 ∧ (LowerDecimal 4)^2 = 1.99996164 ∧
    (LowerDecimal 5)^2 = 1.9999899241 := by
  obtain ⟨a,b,c,d,e⟩ := FirstFiveTruncations
  rw [a,b,c,d,e]
  norm_num

abbrev FiveCorrectSquares := p110_l10_corrected

theorem p109_l35 (n : ℕ) :
    0 ≤ LowerDecimal n ∧ (LowerDecimal n)^2 < 2 ∧
      2 < (LowerDecimal n + 1/10^n)^2 := by
  have hd : (0 : ℚ) < 10^n := pow_pos (by norm_num) _
  have lo : (digits n : ℚ)^2 ≤ 2*((10 : ℚ)^n)^2 := by
    exact_mod_cast Nat.sqrt_le' (2*(10^n)^2)
  have hi : 2*((10 : ℚ)^n)^2 < ((digits n : ℚ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (2*(10^n)^2)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, ?_, ?_⟩
  · refine lt_of_le_of_ne ?_ (fun e => NoRationalSquareRootTwo ⟨LowerDecimal n,e⟩)
    unfold LowerDecimal p110_l05
    rw [div_pow, div_le_iff₀ (pow_pos hd 2)]
    exact lo
  · unfold LowerDecimal p110_l05
    rw [← add_div, div_pow, lt_div_iff₀ (pow_pos hd 2)]
    exact hi

abbrev DecimalSquareBracket := p109_l35

theorem p110_l07 (n : ℕ) :
    LowerDecimal n ≤ LowerDecimal (n+1) ∧ (LowerDecimal n)^2 ≤ (LowerDecimal (n+1))^2 := by
  have le : digits n * 10 ≤ digits (n+1) := by
    change digits n * 10 ≤ Nat.sqrt (2*(10^(n+1))^2)
    apply Nat.le_sqrt.mpr
    rw [← pow_two, mul_pow, pow_succ (10 : ℕ) n]
    calc
      _ ≤ (2*(10^n)^2) * 10^2 := Nat.mul_le_mul_right _ (Nat.sqrt_le' (2*(10^n)^2))
      _ = _ := by ring
  have d : LowerDecimal n ≤ LowerDecimal (n+1) := by
    unfold LowerDecimal p110_l05
    rw [pow_succ (10 : ℚ) n, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0 : ℚ) < 10)).mpr
      (by exact_mod_cast le)) (pow_nonneg (by norm_num) n)
  exact ⟨d, (sq_le_sq₀ (DecimalSquareBracket n).1 (DecimalSquareBracket (n+1)).1).mpr d⟩

abbrev DecimalApproximationMonotone := p110_l07

private theorem smallMesh (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1 : ℚ)/10^n < ε := by
  obtain ⟨N, hN⟩ := NaturalAboveRational (1/ε)
  refine ⟨N, fun n hn => ?_⟩
  have hd : (0 : ℚ) < 10^n := pow_pos (by norm_num) _
  have le : N ≤ 10^n :=
    hn.trans (((Nat.le_succ n).trans (TwoPowerInduction n)).trans
      (pow_le_pow_left₀ (Nat.zero_le 2) (by decide : 2 ≤ 10) n))
  exact (one_div_lt hd hε).mpr (hN.trans_le (by exact_mod_cast le))

theorem p110_l07_cauchy (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → Close ε (LowerDecimal m) (LowerDecimal n) := by
  obtain ⟨N, h⟩ := smallMesh ε hε
  have step (i j : ℕ) (hj : N ≤ j) : LowerDecimal i < LowerDecimal j + ε := by
    obtain ⟨hi, lo, _⟩ := DecimalSquareBracket i
    obtain ⟨hj', _, up⟩ := DecimalSquareBracket j
    have hp : (0 : ℚ) < 1/10^j := one_div_pos.mpr (pow_pos (by norm_num) _)
    have := (sq_lt_sq₀ hi (add_nonneg hj' hp.le)).mp (lo.trans up)
    linarith [h j hj]
  refine ⟨N, ?_⟩
  intro m n hm hn
  refine ⟨hε, (AbsoluteValueBounds (LowerDecimal m - LowerDecimal n) ε).1.mp ?_⟩
  constructor <;> linarith [step m n hn, step n m hm]

abbrev DecimalApproximantsCauchy := p110_l07_cauchy

private theorem decimal_lt_two (n : ℕ) : LowerDecimal n < 2 :=
  (sq_lt_sq₀ (DecimalSquareBracket n).1 (by norm_num : (0 : ℚ) ≤ 2)).mp
    ((DecimalSquareBracket n).2.1.trans (by norm_num))

theorem p110_l09 (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Close ε ((LowerDecimal n)^2) 2 := by
  obtain ⟨N, h⟩ := smallMesh (ε/5) (div_pos hε (by norm_num))
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨_, lo, hi⟩ := DecimalSquareBracket n
  have ht : (0 : ℚ) < 1/10^n := one_div_pos.mpr (pow_pos (by norm_num) _)
  have hu : (1 : ℚ)/10^n ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have bound : 2*LowerDecimal n + 1/10^n ≤ 5 := by linarith [decimal_lt_two n]
  have hb : 2 - (LowerDecimal n)^2 < 5 * (1/10^n) := by
    linear_combination hi + mul_le_mul_of_nonneg_right bound ht.le
  refine ⟨hε, ?_⟩
  change |(LowerDecimal n)^2-2| ≤ ε
  rw [abs_of_neg (sub_neg.mpr lo)]
  linarith [h n hn]

abbrev DecimalSquaresApproachTwo := p110_l09

theorem p110_l11 :
    ¬ ∃ q : ℚ, ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Close ε (LowerDecimal n) q := by
  rintro ⟨q, hq⟩
  refine NoRationalSquareRootTwo ⟨q, (EqualityByAllTolerances _ _).mpr ?_⟩
  intro ε hε
  have hd : 0 < 2 + |q| := add_pos_of_pos_of_nonneg (by norm_num) (abs_nonneg q)
  obtain ⟨N, hN⟩ := hq _ (div_pos (half_pos hε) hd)
  obtain ⟨M, hM⟩ := DecimalSquaresApproachTwo _ (half_pos hε)
  let n := max N M
  have close : Close (ε/2) ((LowerDecimal n)^2) (q^2) := by
    have h1 : |LowerDecimal n - q| ≤ ε/2 / (2 + |q|) := (hN n (le_max_left _ _)).2
    have h2 : |LowerDecimal n + q| ≤ 2 + |q| := by
      refine (AbsoluteValueTriangle _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (DecimalSquareBracket n).1]
      exact (decimal_lt_two n).le
    refine ⟨half_pos hε, ?_⟩
    change |(LowerDecimal n)^2-q^2| ≤ ε/2
    rw [show (LowerDecimal n)^2-q^2 = (LowerDecimal n-q)*(LowerDecimal n+q) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans ((le_div_iff₀ hd).mp h1)
  have e := ChainTolerances _ _ _ _ _ (CloseSymmetric _ _ _ close) (hM n (le_max_right _ _))
  rwa [add_halves] at e

abbrev NoRationalDecimalLimit := p110_l11

theorem p110_l16 :
    (∀ n : ℕ, (1 : ℚ)-1/10^(n+1) = (1-1/10^n) + 9/10^(n+1)) ∧
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Close ε (1-1/10^n) 1 := by
  constructor
  · intro n
    rw [pow_succ, div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  · intro ε hε
    obtain ⟨N,h⟩ := smallMesh ε hε
    refine ⟨N, ?_⟩
    intro n hn
    refine ⟨hε, ?_⟩
    change |(1-1/(10:ℚ)^n)-1| ≤ ε
    rw [show (1-1/(10:ℚ)^n)-1 = -(1/10^n) by ring, abs_neg,
      abs_of_pos (one_div_pos.mpr (pow_pos (by norm_num : (0 : ℚ) < 10) n))]
    exact (h n hn).le

abbrev AllNinesApproachOne := p110_l16

end Tao.Analysis1.Chapter04
