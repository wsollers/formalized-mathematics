import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.RealField
import Mathlib.Algebra.Order.Floor.Ring

/-! Decimal truncations in 1.22, printed page 11 / PDF 20. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

noncomputable def definition_1_22_integer (x : ℝ) : ℤ := ⌊x⌋
noncomputable abbrev DecimalIntegerPart := @definition_1_22_integer

noncomputable def definition_1_22_truncation (x : ℝ) (k : ℕ) : ℝ :=
  (⌊(10 : ℝ) ^ k * x⌋ : ℤ) / (10 : ℝ) ^ k
noncomputable abbrev DecimalTruncation := @definition_1_22_truncation

noncomputable def definition_1_22_digit (x : ℝ) : ℕ → ℤ
  | 0 => ⌊x⌋
  | k + 1 => ⌊(10 : ℝ) ^ (k + 1) * x⌋ - 10 * ⌊(10 : ℝ) ^ k * x⌋
noncomputable abbrev GreedyDecimalDigit := @definition_1_22_digit

theorem claim_P020L022 (x : ℝ) :
    (DecimalIntegerPart x : ℝ) ≤ x ∧ ∀ m : ℤ, (m : ℝ) ≤ x → m ≤ DecimalIntegerPart x :=
  ⟨Int.floor_le x, fun _ h => Int.le_floor.mpr h⟩
abbrev DecimalIntegerPartIsGreatestIntegerBelow := @claim_P020L022

theorem helper_decimalBounds (x : ℝ) (k : ℕ) :
    DecimalTruncation x k ≤ x ∧ x < DecimalTruncation x k + 1 / (10 : ℝ) ^ k := by
  have hp : (0 : ℝ) < 10 ^ k := by positivity
  have hlo := Int.floor_le ((10 : ℝ) ^ k * x)
  have hhi := Int.lt_floor_add_one ((10 : ℝ) ^ k * x)
  change (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k ≤ x ∧ _
  constructor
  · exact (div_le_iff₀ hp).mpr (by nlinarith)
  · change x < (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k + 1 / 10 ^ k
    rw [← add_div]
    exact (lt_div_iff₀ hp).mpr (by nlinarith)
abbrev DecimalTruncationErrorBounds := @helper_decimalBounds

theorem helper_decimalRecursion (x : ℝ) (k : ℕ) :
    DecimalTruncation x (k + 1) = DecimalTruncation x k +
      (GreedyDecimalDigit x (k + 1) : ℝ) / 10 ^ (k + 1) := by
  dsimp [DecimalTruncation, definition_1_22_truncation, GreedyDecimalDigit,
    definition_1_22_digit]
  push_cast
  rw [pow_succ]
  have hp : (10 : ℝ) ^ k ≠ 0 := by positivity
  field_simp
  ring
abbrev DecimalTruncationRecursion := @helper_decimalRecursion

theorem claim_P020L025 (x : ℝ) (k : ℕ) :
    DecimalTruncation x k + (GreedyDecimalDigit x (k + 1) : ℝ) / 10 ^ (k + 1) ≤ x ∧
    ∀ m : ℤ, DecimalTruncation x k + (m : ℝ) / 10 ^ (k + 1) ≤ x →
      m ≤ GreedyDecimalDigit x (k + 1) := by
  constructor
  · rw [← helper_decimalRecursion]
    exact (helper_decimalBounds x (k + 1)).1
  · intro m hm
    have hupper := (helper_decimalBounds x (k + 1)).2
    rw [helper_decimalRecursion] at hupper
    have hp : (0 : ℝ) < 10 ^ (k + 1) := by positivity
    have hlt : (m : ℝ) < (GreedyDecimalDigit x (k + 1) : ℝ) + 1 := by
      have hdiv : (m : ℝ) / 10 ^ (k + 1) <
          ((GreedyDecimalDigit x (k + 1) : ℝ) + 1) / 10 ^ (k + 1) := by
        rw [add_div]
        linarith
      exact (div_lt_div_iff_of_pos_right hp).mp hdiv
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
abbrev DecimalDigitIsGreatestAdmissibleInteger := @claim_P020L025

theorem helper_decimalDigitBounds (x : ℝ) (k : ℕ) :
    0 ≤ GreedyDecimalDigit x (k + 1) ∧ GreedyDecimalDigit x (k + 1) ≤ 9 := by
  have hlo := Int.floor_le ((10 : ℝ) ^ k * x)
  have hhi := Int.lt_floor_add_one ((10 : ℝ) ^ k * x)
  have hnextlo := Int.floor_le ((10 : ℝ) ^ (k + 1) * x)
  have hnext := Int.lt_floor_add_one ((10 : ℝ) ^ (k + 1) * x)
  have h1 : (10 * ⌊(10 : ℝ) ^ k * x⌋ : ℤ) ≤ ⌊(10 : ℝ) ^ (k + 1) * x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ]
    nlinarith
  have h2 : ⌊(10 : ℝ) ^ (k + 1) * x⌋ < (10 * ⌊(10 : ℝ) ^ k * x⌋ + 10 : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    rw [pow_succ]
    nlinarith
  dsimp [GreedyDecimalDigit, definition_1_22_digit]
  constructor <;> omega
abbrev FractionalDecimalDigitsLieBetweenZeroAndNine := @helper_decimalDigitBounds

theorem identity_P020L031 (x : ℝ) (k : ℕ) :
    DecimalTruncation x k = (DecimalIntegerPart x : ℝ) +
      ∑ i ∈ Finset.range k, (GreedyDecimalDigit x (i + 1) : ℝ) / 10 ^ (i + 1) := by
  induction k with
  | zero => simp [DecimalTruncation, definition_1_22_truncation, DecimalIntegerPart,
      definition_1_22_integer]
  | succ k ih => rw [helper_decimalRecursion, Finset.sum_range_succ, ih, add_assoc]
abbrev DecimalTruncationEqualsFiniteDigitSum := @identity_P020L031

def definition_P020L029 (x : ℝ) : Set ℝ := Set.range (DecimalTruncation x)
abbrev DecimalTruncationSet := @definition_P020L029

theorem claim_P020L034 (x : ℝ) : IsLUB (DecimalTruncationSet x) x := by
  constructor
  · rintro _ ⟨k, rfl⟩
    exact (helper_decimalBounds x k).1
  · intro b hb
    by_contra h
    have hbx : b < x := lt_of_not_ge h
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hbx) (show (1 / 10 : ℝ) < 1 by norm_num)
    rw [one_div_pow] at hk
    have hbound := hb ⟨k, rfl⟩
    have herror := (helper_decimalBounds x k).2
    linarith
abbrev RealIsSupremumOfItsDecimalTruncations := @claim_P020L034

noncomputable def definition_P020L039 (a : ℕ) (digits : ℕ → Fin 10) (k : ℕ) : ℝ :=
  a + ∑ i ∈ Finset.range k, (digits i : ℝ) / 10 ^ (i + 1)
noncomputable abbrev ArbitraryDecimalPartialSum := @definition_P020L039

theorem helper_arbitraryDecimalBound (a : ℕ) (digits : ℕ → Fin 10) (k : ℕ) :
    ArbitraryDecimalPartialSum a digits k + 1 / (10 : ℝ) ^ k ≤ (a : ℝ) + 1 := by
  induction k with
  | zero => simp [ArbitraryDecimalPartialSum, definition_P020L039]
  | succ k ih =>
    have hd : (digits k : ℝ) ≤ 9 := by exact_mod_cast (show (digits k : ℕ) ≤ 9 by omega)
    have hp : (0 : ℝ) < 10 ^ k := by positivity
    have hfrac : (digits k : ℝ) / 10 ^ (k + 1) + 1 / 10 ^ (k + 1) ≤ 1 / (10 : ℝ) ^ k := by
      rw [← add_div, pow_succ]
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      nlinarith
    simp only [ArbitraryDecimalPartialSum, definition_P020L039, Finset.sum_range_succ] at *
    linarith
abbrev ArbitraryDecimalTailUpperBound := @helper_arbitraryDecimalBound

theorem claim_P020L039 (a : ℕ) (digits : ℕ → Fin 10) :
    BddAbove (Set.range (ArbitraryDecimalPartialSum a digits)) := by
  refine ⟨a + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := helper_arbitraryDecimalBound a digits k
  have hp : (0 : ℝ) ≤ 1 / 10 ^ k := by positivity
  linarith
abbrev EveryDecimalHasBoundedPartialSums := @claim_P020L039

theorem helper_decimalValueExists (a : ℕ) (digits : ℕ → Fin 10) :
    ∃ x : ℝ, IsLUB (Set.range (ArbitraryDecimalPartialSum a digits)) x :=
  ⟨sSup _, isLUB_csSup (Set.range_nonempty _) (claim_P020L039 a digits)⟩
abbrev EveryDecimalHasASupremumValue := @helper_decimalValueExists

theorem helper_allNinesPartialSum (k : ℕ) :
    ArbitraryDecimalPartialSum 0 (fun _ => (9 : Fin 10)) k = 1 - 1 / (10 : ℝ) ^ k := by
  induction k with
  | zero => simp [ArbitraryDecimalPartialSum, definition_P020L039]
  | succ k ih =>
    have hs : ArbitraryDecimalPartialSum 0 (fun _ => (9 : Fin 10)) (k + 1) =
        ArbitraryDecimalPartialSum 0 (fun _ => (9 : Fin 10)) k + 9 / (10 : ℝ) ^ (k + 1) := by
      simp [ArbitraryDecimalPartialSum, definition_P020L039, Finset.sum_range_succ]
    rw [hs, ih, pow_succ]
    have hp : (10 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
abbrev RepeatingNinesPartialSum := @helper_allNinesPartialSum

theorem helper_repeatingNines :
    IsLUB (Set.range (ArbitraryDecimalPartialSum 0 (fun _ => (9 : Fin 10)))) 1 ∧
      DecimalIntegerPart 1 ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [helper_allNinesPartialSum]
    have hp : (0 : ℝ) ≤ 1 / 10 ^ k := by positivity
    linarith
  · intro b hb
    by_contra hn
    have h : b < 1 := lt_of_not_ge hn
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (show (1 / 10 : ℝ) < 1 by norm_num)
    rw [one_div_pow] at hk
    have hbound := hb ⟨k, rfl⟩
    rw [helper_allNinesPartialSum] at hbound
    linarith
  · norm_num [DecimalIntegerPart, definition_1_22_integer]
abbrev RepeatingNinesDoNotRecoverGreedyIntegerPart := @helper_repeatingNines

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
