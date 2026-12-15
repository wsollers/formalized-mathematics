import Tao.Analysis1.AppendixB.Series
import Tao.Analysis1.Chapter05.Bounds

/-! Theorem B.2.2. The ordinary grid takes the cell closed on the left.
The opposite endpoint convention will supply the second spelling. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open Filter Chapter06 Chapter07
open scoped Topology

def zeroBody : Mantissa := ⟨0,fun _ => 0⟩

theorem p353_l20 : RealValue ⟨false,zeroBody⟩ = 0 := by
  simp [RealValue,definition_B_2_1_value,sign,magnitude,zeroBody,fractionTerm]
abbrev AllZeroExpansion := p353_l20

def flipSign (s : RealDecimal) : RealDecimal := ⟨!s.negative,s.body⟩

theorem p353_l21 (s : RealDecimal) : RealValue (flipSign s) = -RealValue s := by
  rcases s with ⟨b,d⟩
  cases b <;> simp [flipSign,RealValue,definition_B_2_1_value,sign]
abbrev ReverseDecimalSign := p353_l21

theorem p353_l24 (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ∃ M : ℕ, x < (M : ℝ) * placeUnit n := by
  rcases hx.eq_or_lt with e | h
  · exact ⟨1,by simpa [← e] using unit_positive n⟩
  obtain ⟨z,hz,ht⟩ := Chapter05.StepPastTarget x _ h (unit_positive n)
  refine ⟨z.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hz.le]
  exact ht
abbrev DecimalGridOvershoot := p353_l24

def Cell (strict : Bool) (x : ℝ) (n s : ℕ) : Prop :=
  if strict then (s : ℝ) * placeUnit n < x ∧ x ≤ (s+1 : ℝ) * placeUnit n
  else (s : ℝ) * placeUnit n ≤ x ∧ x < (s+1 : ℝ) * placeUnit n

theorem p353_l27 (x : ℝ) (hx : 0 ≤ x) (strict : Bool) (hp : strict = true → 0 < x)
    (n : ℕ) : ∃ s, Cell strict x n s := by
  obtain ⟨M,hM⟩ := p353_l24 x hx n
  by_contra! bad
  cases strict with
  | false =>
    have all (s : ℕ) : (s : ℝ) * placeUnit n ≤ x := by
      induction s with
      | zero => simpa using hx
      | succ i ih =>
        rw [Nat.cast_succ]
        exact le_of_not_gt fun h => bad i ⟨ih,h⟩
    exact hM.not_ge (all M)
  | true =>
    have all (s : ℕ) : (s : ℝ) * placeUnit n < x := by
      induction s with
      | zero => simpa using hp rfl
      | succ i ih =>
        rw [Nat.cast_succ]
        exact lt_of_not_ge fun h => bad i ⟨ih,h⟩
    exact hM.not_ge (all M).le
abbrev AdjacentGridPoints := p353_l27

def Fits (strict : Bool) (x : ℝ) (s : ℕ → ℕ) := ∀ n, Cell strict x n (s n)

theorem p353_l31 (x : ℝ) (hx : 0 ≤ x) (strict : Bool) (hp : strict = true → 0 < x) :
    ∃ s, Fits strict x s :=
  ⟨fun n => Classical.choose (p353_l27 x hx strict hp n),
    fun n => Classical.choose_spec (p353_l27 x hx strict hp n)⟩
abbrev CoherentGridIndices := p353_l31

variable {x : ℝ} {strict : Bool} {s : ℕ → ℕ}

theorem p354_l05 (h : Fits strict x s) (n : ℕ) :
    10 * s n < s (n+1) + 1 ∧ s (n+1) < 10 * s n + 10 := by
  have a := h n
  have b := h (n+1)
  have p := unit_positive n
  have aux : (10 * (s n : ℝ)) * placeUnit n < (s (n+1) + 1 : ℝ) * placeUnit n ∧
      (s (n+1) : ℝ) * placeUnit n < (10 * (s n : ℝ) + 10) * placeUnit n := by
    cases strict <;> simp [Cell,unit_succ] at a b <;> constructor <;> linarith
  exact ⟨by exact_mod_cast (mul_lt_mul_iff_left₀ p).mp aux.1,
    by exact_mod_cast (mul_lt_mul_iff_left₀ p).mp aux.2⟩
abbrev CompareAdjacentDecimalScales := @p354_l05

theorem p354_l07 (h : Fits strict x s) (n : ℕ) :
    10 * s n ≤ s (n+1) ∧ s (n+1) ≤ 10 * s n + 9 := by
  have := p354_l05 h n
  omega
abbrev NextIndexWithinNine := @p354_l07

def fromGrid (h : Fits strict x s) : Mantissa :=
  ⟨s 0,fun n => ⟨s (n+1) - 10 * s n,by
    change s (n+1) - 10 * s n < 10
    have := p354_l07 h n
    omega⟩⟩

theorem p354_l08 (h : Fits strict x s) (n : ℕ) :
    s (n+1) = 10 * s n + ((fromGrid h).frac n).val ∧
    (s (n+1) : ℝ) * placeUnit (n+1) =
      (s n : ℝ) * placeUnit n + fractionTerm (fromGrid h) n := by
  have e : s (n+1) = 10 * s n + ((fromGrid h).frac n).val :=
    (Nat.add_sub_of_le (p354_l07 h n).1).symm
  refine ⟨e,?_⟩
  rw [e,fractionTerm,unit_succ]
  push_cast
  ring
abbrev ExtractNextDecimalDigit := @p354_l08

theorem grid_digits (h : Fits strict x s) (n : ℕ) :
    digitsThrough (fromGrid h) n = s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digitsThrough,ih,← (p354_l08 h n).1]

theorem p354_l12_corrected (h : Fits strict x s) (n : ℕ) :
    (s n : ℝ) * placeUnit n = (s 0 : ℝ) + Prefix (fractionTerm (fromGrid h)) n := by
  have e := cut_sum (fromGrid h) n
  rw [cut,grid_digits] at e
  exact e
abbrev GridSumFromFirstFractionalPlace := @p354_l12_corrected

theorem p354_l18 (h : Fits strict x s) :
    Approaches (fun n => (s n : ℝ) * placeUnit n)
      ((s 0 : ℝ) + ∑' k, fractionTerm (fromGrid h) k) :=
  ((exercise_B_2_1_tail (fromGrid h)).2.const_add (s 0 : ℝ)).congr
    fun n => (p354_l12_corrected h n).symm
abbrev GridLimitBySeries := @p354_l18

theorem p354_l25 (h : Fits strict x s) (n : ℕ) :
    x - placeUnit n ≤ (s n : ℝ) * placeUnit n ∧ (s n : ℝ) * placeUnit n ≤ x := by
  have a := h n
  cases strict <;> simp [Cell] at a <;> constructor <;> linarith
abbrev DecimalGridError := @p354_l25

theorem p354_l27 (h : Fits strict x s) :
    Approaches (fun n => (s n : ℝ) * placeUnit n) x :=
  Squeeze (fun n => x - placeUnit n) _ (fun _ => x) x (p354_l25 h)
    (by simpa using unit_limit.const_sub x) tendsto_const_nhds
abbrev GridLimitBySqueezing := @p354_l27

theorem p354_l30 (h : Fits strict x s) : magnitude (fromGrid h) = x :=
  tendsto_nhds_unique (p354_l18 h) (p354_l27 h)
abbrev GridRepresentsMagnitude := @p354_l30

theorem p354_l12_counterexample :
    ∃ h : Fits false 1 (fun n => 10^n),
      (fromGrid h).whole = 1 ∧
      cut (fromGrid h) 0 ≠ 1 + 1 * placeUnit 0 ∧
      (1 : ℝ) ≠ 1 + 1 * placeUnit 0 + ∑' i, fractionTerm (fromGrid h) i := by
  have h : Fits false 1 (fun n => 10^n) := by
    intro n
    have e : (10 : ℝ)^n * placeUnit n = 1 := by
      rw [placeUnit,← mul_pow]
      norm_num
    simp only [Cell,Bool.false_eq_true,if_false,Nat.cast_pow,Nat.cast_ofNat]
    constructor <;> linarith [unit_positive n]
  have hw : (fromGrid h).whole = 1 := rfl
  have total := p354_l30 h
  unfold magnitude at total
  rw [hw,Nat.cast_one] at total
  refine ⟨h,hw,by norm_num [cut,digitsThrough,hw,placeUnit],?_⟩
  rw [show placeUnit 0 = 1 by simp [placeUnit]]
  linarith
abbrev UnitsCountedTwiceAtOne := p354_l12_counterexample

theorem p354_l36_counterexample :
    (0 : ℝ) < 1/2 ∧ Cell false (1/2) 0 0 ∧ ¬ ∃ w, NaturalValue w = 0 := by
  refine ⟨by norm_num,by norm_num [Cell,placeUnit],?_⟩
  rintro ⟨w,hw⟩
  exact (word_pos w).ne' hw
abbrev HalfHasZeroWholePart := p354_l36_counterexample

theorem p354_l36_corrected (h : Fits strict x s) :
    (s 0 = 0 ∨ ∃! w, NaturalValue w = s 0) ∧
      ∃ d : Mantissa, d.whole = s 0 ∧ magnitude d = x ∧ Fits strict x (digitsThrough d) := by
  refine ⟨?_,fromGrid h,rfl,p354_l30 h,?_⟩
  · rcases Nat.eq_zero_or_pos (s 0) with z | p
    · exact .inl z
    · exact .inr (theorem_B_1_4 _ p)
  · intro n
    rw [grid_digits]
    exact h n
abbrev AllowZeroLeftOfPoint := @p354_l36_corrected

theorem spelling (x : ℝ) (hx : 0 ≤ x) (b : Bool) (hp : b = true → 0 < x) :
    ∃ d : Mantissa, magnitude d = x ∧ Fits b x (digitsThrough d) := by
  obtain ⟨s,hs⟩ := p353_l31 x hx b hp
  obtain ⟨d,_,v,f⟩ := (p354_l36_corrected hs).2
  exact ⟨d,v,f⟩

theorem theorem_B_2_2 (x : ℝ) : ∃ s : RealDecimal, RealValue s = x := by
  have pos (y : ℝ) (hy : 0 < y) : ∃ s, RealValue s = y := by
    obtain ⟨d,e,_⟩ := spelling y hy.le false (by simp)
    exact ⟨⟨false,d⟩,by simp [RealValue,definition_B_2_1_value,sign,e]⟩
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨s,e⟩ := pos (-x) (neg_pos.mpr h)
    exact ⟨flipSign s,by rw [p353_l21,e,neg_neg]⟩
  · exact ⟨_,p353_l20.trans h.symm⟩
  · exact pos x h
abbrev RealDecimalExistence := theorem_B_2_2

end Tao.Analysis1.AppendixB
