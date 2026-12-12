import Abbott.UnderstandingAnalysis.Chapter01.Opening
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith

/-! Remaining mathematical assertions in section 1.1, printed pages 2–4. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem theorem_P015L014 (r : ℚ) :
    ∃ p : ℤ, ∃ q : ℕ, q ≠ 0 ∧ Nat.Coprime p.natAbs q ∧ r = (p : ℚ) / q :=
  ⟨r.num, r.den, r.den_ne_zero, r.reduced, r.num_div_den.symm⟩
abbrev RationalInLowestTerms := theorem_P015L014

theorem theorem_P015L019 (p q : ℤ) (hq : q ≠ 0)
    (h : ((p : ℚ) / q) ^ 2 = 2) : p ^ 2 = 2 * q ^ 2 := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have h' : (p : ℚ) ^ 2 = 2 * (q : ℚ) ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq')] at h
    exact h
  exact_mod_cast h'
abbrev ClearSquareDenominator := theorem_P015L019

theorem theorem_P015L021 (p : ℤ) : Even (p ^ 2) ↔ Even p :=
  Int.even_pow' (by decide)
abbrev SquareEvenIffEven := theorem_P015L021

theorem definition_P015L021 (p : ℤ) : Even p ↔ 2 ∣ p := even_iff_two_dvd
abbrev EvenMeansDivisibleByTwo := definition_P015L021

theorem theorem_P015L022 (p : ℤ) (hp : Odd p) : Odd (p ^ 2) := hp.pow
abbrev OddSquareIsOdd := theorem_P015L022

theorem theorem_P015L025 (r q : ℤ) (h : (2 * r) ^ 2 = 2 * q ^ 2) :
    2 * r ^ 2 = q ^ 2 := by nlinarith
abbrev EvenNumeratorSubstitution := theorem_P015L025

theorem theorem_P015L028 (p q : ℤ) (hcop : Nat.Coprime p.natAbs q.natAbs)
    (hp : Even p) (hq : Even q) : False := by
  have hp' : 2 ∣ p.natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp hp)
  have hq' : 2 ∣ q.natAbs := Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp hq)
  have : 2 ∣ Nat.gcd p.natAbs q.natAbs := Nat.dvd_gcd hp' hq'
  rw [hcop] at this
  norm_num at this
abbrev ReducedFractionNotBothEven := theorem_P015L028

/-- Positive lengths share a common unit precisely when their ratio is rational. -/
theorem theorem_P015L037 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∃ d : ℝ, 0 < d ∧ ∃ m n : ℕ, x = m * d ∧ y = n * d) ↔
      ∃ r : ℚ, y = r * x := by
  constructor
  · rintro ⟨d, hd, m, n, hxm, hyn⟩
    have hm : (m : ℝ) ≠ 0 := by intro hm; simp [hm] at hxm; linarith
    refine ⟨(n : ℚ) / m, ?_⟩
    push_cast
    rw [hxm, hyn]
    field_simp
  · rintro ⟨r, hr⟩
    have hrpos : (0 : ℝ) < r := by nlinarith
    have hnum : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hrpos)
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    refine ⟨x / r.den, div_pos hx hden, r.den, r.num.toNat, ?_, ?_⟩
    · field_simp
    · have hn : ((r.num.toNat : ℕ) : ℝ) = r.num := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      rw [hn, hr, Rat.cast_def]
      ring
abbrev CommensurableLengthsIffRationalMultiple := theorem_P015L037

abbrev notation_P015L048 := ℕ+
abbrev PositiveNaturalNumbers := notation_P015L048

theorem theorem_P016L025 :
    ∃ d : ℝ, 0 < d ∧ d ^ 2 = (1 : ℝ) ^ 2 + 1 ^ 2 ∧ Irrational d := by
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), ?_, irrational_sqrt_two⟩
  norm_num
abbrev IrrationalUnitSquareDiagonal := theorem_P016L025

theorem theorem_P016L032 (m n : ℕ+) : 0 < (m : ℕ) + (n : ℕ) :=
  Nat.add_pos_left m.pos _
abbrev PositiveNaturalsClosedUnderAddition := theorem_P016L032

abbrev notation_P016L034 := ℤ
abbrev IntegerNumbers := notation_P016L034

theorem theorem_P016L035 (z : ℤ) : 0 + z = z ∧ -z + z = 0 :=
  ⟨zero_add z, neg_add_cancel z⟩
abbrev IntegerAdditiveIdentityAndInverse := theorem_P016L035

theorem theorem_P016L037 (z : ℤ) : 1 * z = z ∧ z * 1 = z :=
  ⟨one_mul z, mul_one z⟩
abbrev IntegerMultiplicativeIdentity := theorem_P016L037

abbrev notation_P016L044 := ℚ
abbrev RationalNumbers := notation_P016L044

abbrev definition_P016L047 := Field
abbrev FieldStructure := definition_P016L047

theorem theorem_P016L046 : IsField ℚ := Field.toIsField ℚ
abbrev RationalField := theorem_P016L046

/-- With ordinary integer multiplication, two has no inverse. -/
theorem theorem_P016L053a : ¬ IsField ℤ := by
  intro h
  obtain ⟨z, hz⟩ := h.mul_inv_cancel (a := 2) (by decide)
  omega
abbrev IntegersAreNotAField := theorem_P016L053a

/-- With ordinary addition, the positive naturals have no additive identity. -/
theorem theorem_P016L053b : ¬ ∃ e : ℕ+, ∀ n : ℕ+, e + n = n := by
  rintro ⟨e, he⟩
  have h := congrArg (fun n : ℕ+ => (n : ℕ)) (he 1)
  have hp := e.pos
  change (e : ℕ) + 1 = 1 at h
  omega
abbrev PositiveNaturalsLackAdditiveIdentity := theorem_P016L053b

theorem example_P016L053 : IsField (ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Field.toIsField (ZMod 5)
abbrev IntegersModuloFiveField := example_P016L053

theorem example_P016L054 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
abbrev IntegersModuloFiveCardinality := example_P016L054

theorem theorem_P016L057 (r s : ℚ) :
    (r < s ∨ r = s ∨ s < r) ∧
    ¬ (r < s ∧ r = s) ∧ ¬ (r < s ∧ s < r) ∧ ¬ (r = s ∧ s < r) := by
  constructor
  · exact lt_trichotomy r s
  · constructor
    · rintro ⟨h, rfl⟩; exact (lt_irrefl _ h)
    · constructor
      · rintro ⟨h, h'⟩; exact lt_asymm h h'
      · rintro ⟨rfl, h⟩; exact (lt_irrefl _ h)
abbrev RationalOrderTrichotomy := theorem_P016L057

theorem theorem_P017L020 (r s t : ℚ) (hrs : r < s) (hst : s < t) : r < t :=
  lt_trans hrs hst
abbrev RationalOrderTransitive := theorem_P017L020

theorem theorem_P017L022 : ¬ ∃ z : ℤ, 0 < z ∧ z < 1 := by omega
abbrev IntegerGapBetweenZeroAndOne := theorem_P017L022

theorem theorem_P017L024 (r s : ℚ) (h : r < s) :
    r < (r + s) / 2 ∧ (r + s) / 2 < s := by constructor <;> linarith
abbrev RationalMidpointBetween := theorem_P017L024

theorem example_P017L033 : (1.414 : ℚ) ^ 2 = 1.999396 := by norm_num
abbrev DecimalSquareApproximation := example_P017L033

theorem theorem_P017L018 : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith
abbrev SquareRootTwoRationalBounds := theorem_P017L018

theorem theorem_P017L034 (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, |(q : ℝ) - Real.sqrt 2| < ε := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show Real.sqrt 2 - ε < Real.sqrt 2 + ε by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
abbrev ArbitrarilyCloseRationalApproximations := theorem_P017L034

/-- Truncation to `n` decimal places has error less than one unit in that place. -/
theorem theorem_P017L035 (n : ℕ) :
    0 ≤ Real.sqrt 2 - (⌊Real.sqrt 2 * (10 : ℝ) ^ n⌋ : ℝ) / (10 : ℝ) ^ n ∧
    Real.sqrt 2 - (⌊Real.sqrt 2 * (10 : ℝ) ^ n⌋ : ℝ) / (10 : ℝ) ^ n <
      1 / (10 : ℝ) ^ n := by
  have hd : (0 : ℝ) < 10 ^ n := pow_pos (by norm_num) n
  have hlo := Int.floor_le (Real.sqrt 2 * (10 : ℝ) ^ n)
  have hhi := Int.lt_floor_add_one (Real.sqrt 2 * (10 : ℝ) ^ n)
  have hmul := div_mul_cancel₀ (⌊Real.sqrt 2 * (10 : ℝ) ^ n⌋ : ℝ) hd.ne'
  have hone := div_mul_cancel₀ (1 : ℝ) hd.ne'
  constructor <;> nlinarith
abbrev DecimalTruncationError := theorem_P017L035

theorem theorem_P017L039 : Irrational (Real.sqrt 3) ∧ Irrational (Real.sqrt 5) := by
  constructor <;> norm_num
abbrev SquareRootsThreeAndFiveIrrational := theorem_P017L039

/-- The source inclusions are expressed as inclusions of cast ranges in the reals. -/
theorem theorem_P017L042 :
    Set.range (fun n : ℕ+ => ((n : ℕ) : ℝ)) ⊆ Set.range (fun z : ℤ => (z : ℝ)) ∧
    Set.range (fun z : ℤ => (z : ℝ)) ⊆ Set.range (fun q : ℚ => (q : ℝ)) := by
  constructor
  · rintro x ⟨n, rfl⟩; exact ⟨(n : ℕ), by simp⟩
  · rintro x ⟨z, rfl⟩; exact ⟨z, by simp⟩
abbrev NumberSystemInclusions := theorem_P017L042

abbrev notation_P017L042 := ℝ
abbrev RealNumbers := notation_P017L042

abbrev definition_P017L046 := Irrational
abbrev IrrationalRealNumbers := definition_P017L046

theorem theorem_P017L047 :
    Set.range (fun q : ℚ => (q : ℝ)) ∪ {x : ℝ | Irrational x} = Set.univ := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, Irrational]
  exact Classical.em _
abbrev RealsAreRationalOrIrrational := theorem_P017L047

theorem example_P017L056 :
    Irrational ((2 : ℝ) ^ (1 / 3 : ℝ)) ∧ Irrational ((3 : ℝ) ^ (1 / 5 : ℝ)) := by
  constructor <;> norm_num
abbrev CubeRootTwoAndFifthRootThreeIrrational := example_P017L056

end Abbott.UnderstandingAnalysis.Chapter01
