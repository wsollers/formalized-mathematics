import Bartle.RealAnalysis.Chapter02.Periodic

/-! §2.5. Numerals for the worked examples and exercises. A block width retains leading zeros. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Real
variable {b : ℕ} [NeZero b]

def place (b : ℕ) [NeZero b] (a k i : ℕ) : Fin b :=
  ⟨(a / b^(k-1-i)) % b,Nat.mod_lt _ (NeZero.pos _)⟩

def block (b : ℕ) [NeZero b] (a m i : ℕ) : Fin b := place b a m (i%m)

def word (b : ℕ) [NeZero b] (p k a m i : ℕ) : Fin b :=
  if i < k then place b p k i else block b a m (i-k)

theorem blockShift (a m : ℕ) : tailAt (block b a m) m = block b a m := by
  funext i; simp [tailAt,block]

theorem wordShift (p k a m : ℕ) : tailAt (word b p k a m) k = block b a m := by
  funext i; simp [tailAt,word]

theorem blockValue (hb : 1 < b) (a m : ℕ) (hm : 0 < m) (ha : numeral (block b a m) m = a) :
    ofDigits (block b a m) = (a : ℝ)/((b : ℝ)^m-1) := by
  have t := scaleDigits hb (block b a m) m
  rw [blockShift,ha] at t
  have k : 1 < (b : ℝ)^m := one_lt_pow₀ (by exact_mod_cast hb) hm.ne'
  rw [eq_div_iff (sub_pos.mpr k).ne']
  linarith

theorem wordValue (hb : 1 < b) (p k a m : ℕ) (hm : 0 < m)
    (hp : numeral (word b p k a m) k = p) (ha : numeral (block b a m) m = a) :
    ofDigits (word b p k a m) = ((p : ℝ)+a/((b : ℝ)^m-1))/(b : ℝ)^k := by
  have h := scaleDigits hb (word b p k a m) k
  rw [wordShift,hp,blockValue hb a m hm ha] at h
  rw [eq_div_iff (by positivity),mul_comm]
  exact h

theorem p060_l54 : ofDigits (word 2 2 2 1 1) = 3/4 ∧ ofDigits (word 2 3 2 0 1) = 3/4 := by
  rw [wordValue (b := 2) (by decide) 2 2 1 1 (by decide) (by decide) (by decide),
    wordValue (b := 2) (by decide) 3 2 0 1 (by decide) (by decide) (by decide)]
  norm_num

theorem p061_l38 : ofDigits (word 10 4 1 9 1) = 1/2 ∧ ofDigits (word 10 5 1 0 1) = 1/2 := by
  rw [wordValue (b := 10) (by decide) 4 1 9 1 (by decide) (by decide) (by decide),
    wordValue (b := 10) (by decide) 5 1 0 1 (by decide) (by decide) (by decide)]
  norm_num

theorem p061_l39 : ofDigits (word 10 37 2 9 1) = 38/100 ∧ ofDigits (word 10 38 2 0 1) = 38/100 := by
  rw [wordValue (b := 10) (by decide) 37 2 9 1 (by decide) (by decide) (by decide),
    wordValue (b := 10) (by decide) 38 2 0 1 (by decide) (by decide) (by decide)]
  norm_num

theorem p061_l48 :
    let d := word 10 215 3 90 2
    ofDigits d = 19/88 ∧ p061_l45 d 3 2 ∧ p061_l47 d 2 := by
  intro d
  have h (i : ℕ) (hi : 3 ≤ i) :
      (d i).val = if (i-3)%2 = 0 then 9 else 0 := by
    simp only [d,word,if_neg (not_lt.mpr hi),block]
    rcases show (i-3)%2 = 0 ∨ (i-3)%2 = 1 by omega with e|e <;> rw [e] <;> decide
  have rep : p061_l45 d 3 2 := by
    refine ⟨by decide,fun i hi => Fin.ext ?_⟩
    rw [h _ (by omega),h i hi,show (i+2-3)%2 = (i-3)%2 by omega]
  refine ⟨?_,rep,⟨3,rep⟩,?_⟩
  · unfold d
    rw [wordValue (b := 10) (by decide) 215 3 90 2 (by decide) (by decide) (by decide)]
    norm_num
  rintro m ⟨k,hk⟩
  have eq := congrArg Fin.val (hk.2 (k+3) (by omega))
  rw [h _ (by omega),h _ (by omega)] at eq
  have := hk.1
  split_ifs at eq <;> omega

theorem p061_l64 :
    let x := 7+ofDigits (word 10 3 1 14 2)
    let y := ofDigits (block 10 14 2)
    10*x = 73+y ∧ 1000*x = 7314+y ∧ 1000*x-10*x = 7241 ∧ x = 7241/990 := by
  dsimp only
  rw [wordValue (b := 10) (by decide) 3 1 14 2 (by decide) (by decide) (by decide),
    blockValue (b := 10) (by decide) 14 2 (by decide) (by decide)]
  norm_num

theorem exercise_2_5_12_a : ofDigits (word 2 3 3 0 1) = 3/8 ∧ ofDigits (word 2 2 3 1 1) = 3/8 := by
  rw [wordValue (b := 2) (by decide) 3 3 0 1 (by decide) (by decide) (by decide),
    wordValue (b := 2) (by decide) 2 3 1 1 (by decide) (by decide) (by decide)]
  norm_num

theorem exercise_2_5_12_b : ofDigits (word 2 7 4 0 1) = 7/16 ∧ ofDigits (word 2 6 4 1 1) = 7/16 := by
  rw [wordValue (b := 2) (by decide) 7 4 0 1 (by decide) (by decide) (by decide),
    wordValue (b := 2) (by decide) 6 4 1 1 (by decide) (by decide) (by decide)]
  norm_num

theorem exercise_2_5_13_b : ofDigits (block 2 1 2) = 1/3 := by
  rw [blockValue (b := 2) (by decide) 1 2 (by decide) (by decide)]; norm_num

theorem exercise_2_5_13_a : ∃ d : ℕ → Fin 2, ofDigits d = 1/3 ∧
    d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0 ∧ d 3 = 1 :=
  ⟨_,exercise_2_5_13_b,by decide⟩

def padDecimal (d : ℕ → Fin 10) (n i : ℕ) := if i < n then d i else 0

private theorem paddedValue (d : ℕ → Fin 10) (n : ℕ) :
    ofDigits (padDecimal d n) = p060_l44 d n := by
  rw [ofDigits_eq_sum_add_ofDigits _ n]
  have e : (fun i => padDecimal d n (i+n)) = (fun _ => (0 : Fin 10)) := by
    funext i; simp [padDecimal]
  have z : ofDigits (fun _ => (0 : Fin 10)) = 0 := by simp [ofDigits,ofDigitsTerm]
  rw [e,z,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun i hi => by simp [ofDigitsTerm,padDecimal,Finset.mem_range.mp hi]

theorem exercise_2_5_14_counterexample :
    ∃ (d : ℕ → Fin 10) (n m : ℕ), 0 < n ∧ 0 < m ∧ p060_l44 d n = p060_l44 d m ∧
      p060_l44 d n ≠ 0 ∧ n ≠ m := by
  refine ⟨fun i => if i = 0 then 1 else 0,1,2,?_⟩
  norm_num [p060_l44,Finset.sum_range_succ,ofDigitsTerm]

theorem exercise_2_5_14_padding (d e : ℕ → Fin 10) (n m : ℕ) (h : p060_l44 d n = p060_l44 e m) :
    padDecimal d n = padDecimal e m := by
  apply equalWithSameEnd (by decide) _ _ 0
  · exact ⟨n,fun i hi => by simp [padDecimal,not_lt.mpr hi]⟩
  · exact ⟨m,fun i hi => by simp [padDecimal,not_lt.mpr hi]⟩
  · rw [paddedValue,paddedValue,h]

theorem exercise_2_5_14_corrected (d e : ℕ → Fin 10) (n m : ℕ)
    (hd : d n ≠ 0) (he : e m ≠ 0) (h : p060_l44 d (n+1) = p060_l44 e (m+1)) :
    n+1 = m+1 ∧ ∀ i < n+1, d i = e i := by
  have k := congrFun (exercise_2_5_14_padding d e _ _ h)
  rcases lt_trichotomy n m with l|rfl|l
  · exact (he (by simpa [padDecimal,not_lt.mpr (Nat.succ_le_of_lt l)] using (k m).symm)).elim
  · exact ⟨rfl,fun i hi => by simpa [padDecimal,hi] using k i⟩
  · exact (hd (by simpa [padDecimal,not_lt.mpr (Nat.succ_le_of_lt l)] using k n)).elim

theorem exercise_2_5_15 : -ofDigits (block 10 285714 6) = -2/7 := by
  rw [blockValue (b := 10) (by decide) 285714 6 (by decide) (by decide)]; norm_num

theorem exercise_2_5_16_a : ofDigits (block 10 142857 6) = 1/7 := by
  rw [blockValue (b := 10) (by decide) 142857 6 (by decide) (by decide)]; norm_num

theorem exercise_2_5_16_b : ofDigits (block 10 105263157894736842 18) = 2/19 := by
  rw [blockValue (b := 10) (by decide) 105263157894736842 18 (by decide) (by decide)]; norm_num

theorem exercise_2_5_17_a : 1+ofDigits (word 10 25 2 137 3) = 31253/24975 := by
  rw [wordValue (b := 10) (by decide) 25 2 137 3 (by decide) (by decide) (by decide)]; norm_num

theorem exercise_2_5_17_b : 35+ofDigits (word 10 14 2 653 3) = 3511139/99900 := by
  rw [wordValue (b := 10) (by decide) 14 2 653 3 (by decide) (by decide) (by decide)]; norm_num

abbrev ThreeQuarters := @p060_l54
abbrev HalfDecimal := @p061_l38
abbrev ThirtyEightHundredths := @p061_l39
abbrev TwoDigitPeriod := @p061_l48
abbrev ShiftExample := @p061_l64
abbrev ThreeEighths := @exercise_2_5_12_a
abbrev SevenSixteenths := @exercise_2_5_12_b
abbrev BinaryThird := @exercise_2_5_13_b
abbrev FirstFourBits := @exercise_2_5_13_a
abbrev TrailingZeroCounterexample := @exercise_2_5_14_counterexample
abbrev PaddedAgreement := @exercise_2_5_14_padding
abbrev FiniteDecimalUniqueness := @exercise_2_5_14_corrected
abbrev NegativeSevenths := @exercise_2_5_15
abbrev OneSeventh := @exercise_2_5_16_a
abbrev TwoNineteenths := @exercise_2_5_16_b
abbrev FirstRepeatingFraction := @exercise_2_5_17_a
abbrev SecondRepeatingFraction := @exercise_2_5_17_b

end

end Bartle.RealAnalysis.Chapter02
