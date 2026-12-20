import Lebl.BasicAnalysis1.Chapter01.Completeness
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp

/-! §1.5. The digit stored at `i` has weight `b^(-i-1)`. Complementing
the usual floor expansion reverses the side that owns each endpoint. -/

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

abbrev p044_l06 := Fin 10
abbrev DecimalDigit := p044_l06

theorem p044_l08 (n : ℕ) (hn : 0 < n) :
    ∃ (L : List ℕ) (h : L ≠ []), (∀ i ∈ L, i < 10) ∧ Nat.ofDigits 10 L = n ∧
      L.getLast h ≠ 0 :=
  ⟨Nat.digits 10 n, Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne',
    fun _ hi => Nat.digits_lt_base (by decide) hi, Nat.ofDigits_digits _ _,
    Nat.getLast_digit_ne_zero _ hn.ne'⟩
abbrev PositiveIntegerDigits := p044_l08

def p044_l13 (x : ℝ) := ∃ m n : ℕ, x = (m : ℝ) / 10^n
abbrev FiniteDecimal := p044_l13

theorem p044_l16 (x : ℝ) :
    (FiniteDecimal x ↔ ∃ (L : List ℕ) (n : ℕ), (∀ i ∈ L, i < 10) ∧
        x = ((Nat.ofDigits 10 L : ℕ) : ℝ)/10^n) ∧
      (FiniteDecimal x → x ∈ range (Rat.cast : ℚ → ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨Nat.digits 10 m, n, fun _ hi => Nat.digits_lt_base (by decide) hi,
      by rw [Nat.ofDigits_digits]⟩
  · rintro ⟨L,n,_,h⟩
    exact ⟨Nat.ofDigits 10 L,n,h⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨(m : ℚ)/10^n, by push_cast <;> rfl⟩
abbrev FiniteDigitStringsAreRational := p044_l16

theorem p044_l17 : ¬ FiniteDecimal (1/3) ∧ ¬ FiniteDecimal (Real.sqrt 2) := by
  constructor
  · rintro ⟨m,n,h⟩
    have he : 10^n = 3 * m := by
      have : (10 : ℝ)^n = 3 * (m : ℝ) := by field_simp at h; linarith
      exact_mod_cast this
    exact (by decide : ¬ (3 : ℕ) ∣ 10) (Nat.prime_three.dvd_of_dvd_pow ⟨m, he⟩)
  · rintro ⟨m,n,h⟩
    exact irrational_sqrt_two ⟨(m : ℚ) / 10^n, by push_cast; exact h.symm⟩
abbrev NonterminatingExamples := p044_l17

variable {b : ℕ}

def p044_l27 (d : ℕ → Fin b) (n : ℕ) := ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i
abbrev Truncation := @p044_l27

def p044_l33 (d : ℕ → Fin b) (x : ℝ) : Prop := IsLUB (range (p044_l27 d)) x
abbrev Represents := @p044_l33

def residual (d : ℕ → Fin b) (n : ℕ) := Real.ofDigits (fun i => d (i+n))

theorem res_zero (d : ℕ → Fin b) : residual d 0 = Real.ofDigits d := by simp [residual]

theorem res_mem (d : ℕ → Fin b) (n : ℕ) : residual d n ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem splitDigits (d : ℕ → Fin b) (n : ℕ) :
    Real.ofDigits d = p044_l27 d n + ((b : ℝ)^n)⁻¹ * residual d n :=
  Real.ofDigits_eq_sum_add_ofDigits d n

theorem res_step (d : ℕ → Fin b) (n : ℕ) :
    (b : ℝ) * residual d n = (d n).val + residual d (n+1) := by
  have hb := Fin.pos (d n)
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => d (i+n)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, pow_zero,
    Nat.add_assoc, Nat.add_comm 1 n] at h
  unfold residual
  rw [h]
  field_simp <;> ring

theorem prefix_integer (d : ℕ → Fin b) (n : ℕ) :
    ∃ m : ℕ, (b : ℝ)^n * p044_l27 d n = m ∧
      (b : ℝ)^n * Real.ofDigits d = m + residual d n := by
  have hb := Fin.pos (d 0)
  have aux : ∃ m : ℕ, (b : ℝ)^n * Real.ofDigits d = m + residual d n := by
    induction n with
    | zero => exact ⟨0, by simp [res_zero]⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨b*m+(d n).val, ?_⟩
      rw [pow_succ', mul_assoc, hm, mul_add, res_step]
      push_cast
      ring
  obtain ⟨m, hm⟩ := aux
  refine ⟨m, ?_, hm⟩
  rw [splitDigits d n, mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hm
  exact add_right_cancel hm

theorem exercise_1_5_8 (hb : 1 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ((b : ℝ)^n)⁻¹ < ε := by
  have h : 1 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ h)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [← inv_pow, pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (inv_lt_one_of_one_lt₀ h).le).trans_lt hn
abbrev ArbitrarilyFineBaseScale := @exercise_1_5_8

theorem p049_l06 (hb : 1 < b) (n : ℕ) : n < b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith
abbrev BasePowerBeatsIndex := @p049_l06

theorem digit_bounds (d : ℕ → Fin b) (n : ℕ) :
    p044_l27 d n ≤ Real.ofDigits d ∧ Real.ofDigits d ≤ p044_l27 d n + ((b : ℝ)^n)⁻¹ := by
  rw [splitDigits d n]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (res_mem d n).1),
    add_le_add_right (mul_le_of_le_one_right (by positivity) (res_mem d n).2) _⟩

theorem p045_l29 (hb : 1 < b) (d : ℕ → Fin b) : p044_l33 d (Real.ofDigits d) := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact (digit_bounds d n).1, ?_⟩
  intro y hy
  by_contra! h
  obtain ⟨n, _, hn⟩ := exercise_1_5_8 hb (sub_pos.mpr h)
  linarith [(digit_bounds d n).2, show p044_l27 d n ≤ y from hy (mem_range_self n)]
abbrev DigitSumIsTruncationSupremum := @p045_l29

def regular (d : ℕ → Fin b) := ∀ n, 0 < residual d n
def ordinary (d : ℕ → Fin b) := ∀ n, residual d n < 1

theorem regular_iff (d : ℕ → Fin b) :
    regular d ↔ ∀ n, p044_l27 d n < Real.ofDigits d := by
  have := Fin.pos (d 0)
  unfold regular
  apply forall_congr'
  intro n
  rw [splitDigits d n, lt_add_iff_pos_right, mul_pos_iff_of_pos_left (by positivity)]

theorem digit_ext {d e : ℕ → Fin b} (h : Real.ofDigits d = Real.ofDigits e)
    (hs : (regular d ∧ regular e) ∨ (ordinary d ∧ ordinary e)) : d = e := by
  have step (n : ℕ) (he : residual d n = residual e n) :
      d n = e n ∧ residual d (n+1) = residual e (n+1) := by
    have ht := res_step d n
    rw [he] at ht
    have h₁ := res_step e n
    have h₂ := res_mem d (n+1)
    have h₃ := res_mem e (n+1)
    have heq : (d n).val = (e n).val := by
      rcases lt_trichotomy (d n).val (e n).val with hl | heq | hl
      · have le : ((d n).val : ℝ) + 1 ≤ (e n).val := by exact_mod_cast hl
        rcases hs with ⟨hd,he'⟩ | ⟨hd,he'⟩ <;> linarith [hd (n+1), he' (n+1), h₂.2, h₃.1]
      · exact heq
      · have le : ((e n).val : ℝ) + 1 ≤ (d n).val := by exact_mod_cast hl
        rcases hs with ⟨hd,he'⟩ | ⟨hd,he'⟩ <;> linarith [hd (n+1), he' (n+1), h₂.1, h₃.2]
    rw [heq] at ht
    exact ⟨Fin.ext heq, by linarith⟩
  funext n
  refine (step n ?_).1
  induction n with
  | zero => simpa [res_zero] using h
  | succ n ih => exact (step n ih).2

theorem ordinary_digits [NeZero b] (hb : 1 < b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ordinary (Real.digits x b) := by
  intro n
  obtain ⟨m, hm, h⟩ := prefix_integer (Real.digits x b) n
  rw [Real.ofDigits_digits hb hx] at h
  have hf := Nat.lt_floor_add_one ((b : ℝ)^n*x)
  rw [← Real.ofDigits_digits_sum_eq (b := b) hx n] at hf
  unfold p044_l27 at hm
  linarith

def flipDigits (d : ℕ → Fin b) : ℕ → Fin b :=
  fun i => ⟨b-1-(d i).val, by have := (d i).isLt; omega⟩

theorem res_flip (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    residual (flipDigits d) n + residual d n = 1 := by
  unfold residual Real.ofDigits
  rw [← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm,
    ← Real.ofDigits_const_last_eq_one' hb]
  unfold Real.ofDigits
  apply tsum_congr
  intro i
  simp only [Real.ofDigitsTerm, flipDigits, ← add_mul, ← Nat.cast_add]
  rw [Nat.sub_add_cancel (show (d (i+n)).val ≤ b-1 by have := (d (i+n)).isLt; omega)]

def strictDigits (x : ℝ) (b : ℕ) [NeZero b] := flipDigits (Real.digits (1-x) b)

theorem strict_spec [NeZero b] (hb : 1 < b) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Real.ofDigits (strictDigits x b) = x ∧ regular (strictDigits x b) := by
  have hx' : 1-x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf := res_flip hb (Real.digits (1-x) b)
  constructor
  · have h := hf 0
    rw [res_zero, res_zero, Real.ofDigits_digits hb hx'] at h
    unfold strictDigits
    linarith
  · intro n
    unfold strictDigits
    linarith [hf n, ordinary_digits hb hx' n]

def ExpansionLaw (b : ℕ) :=
  (∀ d : ℕ → Fin b, ∃! x : ℝ, p044_l33 d x ∧ x ∈ Icc (0 : ℝ) 1 ∧
    ∀ n, p044_l27 d n ≤ x ∧ x ≤ p044_l27 d n + ((b : ℝ)^n)⁻¹) ∧
  (∀ x ∈ Ioc (0 : ℝ) 1, ∃! d : ℕ → Fin b, p044_l33 d x ∧
    ∀ n, p044_l27 d n < x ∧ x ≤ p044_l27 d n + ((b : ℝ)^n)⁻¹)

theorem exercise_1_5_4 (hb : 1 < b) : ExpansionLaw b := by
  letI : NeZero b := ⟨by omega⟩
  constructor
  · intro d
    exact ⟨Real.ofDigits d, ⟨p045_l29 hb d, ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩,
      digit_bounds d⟩, fun _ h => IsLUB.unique h.1 (p045_l29 hb d)⟩
  · intro x hx
    obtain ⟨he,hr⟩ := strict_spec hb hx
    refine ⟨strictDigits x b, ?_, ?_⟩
    · exact ⟨(show p044_l33 (strictDigits x b) x by
        exact Eq.mp (congrArg (p044_l33 (strictDigits x b)) he) (p045_l29 hb _)), fun n =>
        ⟨((regular_iff _).mp hr n).trans_eq he, he.symm.trans_le (digit_bounds _ n).2⟩⟩
    · rintro d ⟨hd,hd'⟩
      have he' := IsLUB.unique (p045_l29 hb d) hd
      exact digit_ext (he'.trans he.symm) (.inl ⟨(regular_iff _).mpr fun n =>
        (hd' n).1.trans_eq he'.symm, hr⟩)
abbrev PositionalRepresentation := @exercise_1_5_4

theorem proposition_1_5_1 : ExpansionLaw 10 := exercise_1_5_4 (by decide)
abbrev DecimalRepresentation := proposition_1_5_1

theorem p044_l22 (x : ℝ) : ∃ k : ℤ, ∃ d : ℕ → Fin 10, x = k + Real.ofDigits d := by
  let y := x - ⌊x⌋
  have hy : y ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), by unfold y; linarith [Int.lt_floor_add_one x]⟩
  exact ⟨⌊x⌋, Real.digits y 10, by rw [Real.ofDigits_digits (by decide) hy]; unfold y; ring⟩
abbrev DecimalWithIntegralPart := p044_l22

end Lebl.BasicAnalysis1.Chapter01
