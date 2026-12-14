import Bartle.RealAnalysis.Chapter02.Nested
import Mathlib.Analysis.Real.OfDigits

/-! §2.5. Closed prefix intervals allow both endpoint choices. The empty prefix is included. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Real

variable {b : ℕ}

theorem p059_l61 (x : ℝ) : ∃ z : ℤ, x-z ∈ Ico (0 : ℝ) 1 :=
  ⟨⌊x⌋,sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩

theorem p060_l03 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ d : Fin 2, x ∈ Icc ((d.val : ℝ)/2) ((d.val+1 : ℝ)/2)) ∧
    (x ∈ Icc 0 (1/2) ∧ x ∈ Icc (1/2) 1 ↔ x = 1/2) := by
  obtain ⟨l,u⟩ := hx
  constructor
  · rcases le_total x (1/2) with h|h
    · exact ⟨0,by norm_num; constructor <;> linarith⟩
    · exact ⟨1,by norm_num; constructor <;> linarith⟩
  · simp only [mem_Icc]; constructor <;> intro h <;> grind

theorem p060_l11 (x : ℝ) (a : Fin 2) (h : x ∈ Icc ((a.val : ℝ)/2) ((a.val+1 : ℝ)/2)) :
    let J := fun d : Fin 2 => Icc ((a.val : ℝ)/2+d.val/4) ((a.val : ℝ)/2+(d.val+1 : ℝ)/4)
    (∃ d, x ∈ J d) ∧ (x ∈ J 0 ∧ x ∈ J 1 ↔ x = (a.val : ℝ)/2+1/4) := by
  intro J
  obtain ⟨l,u⟩ := h
  constructor
  · rcases le_total x ((a.val : ℝ)/2+1/4) with k|k
    · exact ⟨0,by norm_num [J]; constructor <;> linarith⟩
    · exact ⟨1,by norm_num [J]; constructor <;> linarith⟩
  · norm_num [J]; constructor
    · rintro ⟨⟨_,k⟩,t,_⟩; linarith
    · intro e; exact ⟨⟨l,e.le⟩,e.ge,by linarith⟩

def p060_l44 (d : ℕ → Fin b) (n : ℕ) := ∑ i ∈ Finset.range n, ofDigitsTerm d i

def p060_l46 (d : ℕ → Fin b) (n : ℕ) : Set ℝ :=
  Icc (p060_l44 d n) (p060_l44 d n + ((b : ℝ)^n)⁻¹)

def tailAt (d : ℕ → Fin b) (n : ℕ) : ℕ → Fin b := fun i => d (i+n)

def numeral (d : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * numeral d n + (d n).val

theorem scalePrefix (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    (b : ℝ)^n * p060_l44 d n = (numeral d n : ℝ) := by
  have bp : 0 < b := by omega
  induction n with
  | zero => simp [numeral,p060_l44]
  | succ n ih =>
    rw [show p060_l44 d (n+1) = p060_l44 d n + ofDigitsTerm d n from Finset.sum_range_succ _ _,
      mul_add, ofDigitsTerm, mul_left_comm ((b : ℝ)^(n+1)) ((d n).val : ℝ),
      mul_inv_cancel₀ (by positivity),mul_one,pow_succ',mul_assoc,ih,numeral]
    simp

theorem scaleDigits (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    (b : ℝ)^n * ofDigits d = (numeral d n : ℝ) + ofDigits (tailAt d n) := by
  have bp : 0 < b := by omega
  rw [ofDigits_eq_sum_add_ofDigits d n,mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact congrArg (· + ofDigits (tailAt d n)) (scalePrefix hb d n)

theorem valueInPrefix (d : ℕ → Fin b) (n : ℕ) : ofDigits d ∈ p060_l46 d n := by
  rw [ofDigits_eq_sum_add_ofDigits d n]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (ofDigits_nonneg _)),
    add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (ofDigits_le_one _))⟩

theorem prefixChain (hb : 1 < b) (d : ℕ → Fin b) : Antitone (p060_l46 d) := by
  have bp : 0 < b := by omega
  apply antitone_nat_of_succ_le
  intro n
  have e : p060_l44 d (n+1) = p060_l44 d n + ofDigitsTerm d n := Finset.sum_range_succ _ _
  apply Icc_subset_Icc
  · rw [e]; exact le_add_of_nonneg_right ofDigitsTerm_nonneg
  · rw [e,add_assoc,ofDigitsTerm,← add_one_mul]
    have k : ((d n).val : ℝ)+1 ≤ b := by exact_mod_cast (d n).isLt
    have t := mul_le_mul_of_nonneg_right k (show 0 ≤ ((b : ℝ)^(n+1))⁻¹ by positivity)
    rw [show (b : ℝ)*((b : ℝ)^(n+1))⁻¹ = ((b : ℝ)^n)⁻¹ by rw [pow_succ]; field_simp] at t
    exact add_le_add le_rfl t

theorem p060_l26 (d : ℕ → Fin 2) (n : ℕ) (x : ℝ) (h : x ∈ p060_l46 d n) :
    let l := p060_l44 d n
    let m := l+((2 : ℝ)^(n+1))⁻¹
    (x ∈ p060_l46 d (n+1) ↔ if (d n).val = 0 then x ≤ m else m ≤ x) ∧
    (2 : ℝ)^(n+1)*m = 2*(numeral d n : ℝ)+1 := by
  intro l m
  have u : ((2 : ℝ)^n)⁻¹ = 2*((2 : ℝ)^(n+1))⁻¹ := by rw [pow_succ]; field_simp
  have s : p060_l44 d (n+1) = l + ofDigitsTerm d n := Finset.sum_range_succ _ _
  have a : l ≤ x ∧ x ≤ l+((2 : ℝ)^n)⁻¹ := by simpa [p060_l46,l] using h
  constructor
  · unfold p060_l46
    rw [s,ofDigitsTerm,mem_Icc]
    have k := (d n).isLt
    rcases show (d n).val = 0 ∨ (d n).val = 1 by omega with e|e <;>
      norm_num [e,m] <;> constructor <;> intro t <;> grind
  · have k : (2 : ℝ)^n*l = numeral d n := by simpa [l] using scalePrefix (by decide) d n
    unfold m
    rw [mul_add,mul_inv_cancel₀ (by positivity),pow_succ',mul_assoc,k]

theorem exercise_2_5_11 (d : ℕ → Fin 2) : Antitone (p060_l46 d) := prefixChain (by decide) d

theorem p060_l57 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin 2, ofDigits d = x ∧ ∀ n, x ∈ p060_l46 d n := by
  obtain ⟨d,_,rfl⟩ := ofDigits_SurjOn (b := 2) (by decide) hx
  exact ⟨d,rfl,valueInPrefix d⟩

theorem p060_l69 (hb : 1 < b) (d : ℕ → Fin b) (x : ℝ) :
    (∀ n, x ∈ p060_l46 d n) ↔ x = ofDigits d := by
  refine ⟨fun hx => ?_,by rintro rfl; exact valueInPrefix d⟩
  have k : 1 < (b : ℝ) := by exact_mod_cast hb
  let a := p060_l44 d
  let u := fun n => a n + ((b : ℝ)^n)⁻¹
  have h (n : ℕ) : a n ≤ u n := le_add_of_nonneg_right (by positivity)
  have l : IsGLB (range fun n => u n-a n) 0 := by
    constructor
    · rintro _ ⟨n,rfl⟩; exact sub_nonneg.mpr (h n)
    · intro y hy
      by_contra! he
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ k)
      have t' : y ≤ u n - a n := hy (mem_range_self n)
      simp only [u,add_sub_cancel_left,← inv_pow] at t'
      exact hn.not_ge t'
  exact (theorem_2_5_3 a u h (prefixChain hb d) l).unique hx (valueInPrefix d)

theorem p060_l72 (d : ℕ → Fin 2) :
    ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ ∀ n, x ∈ p060_l46 d n :=
  ⟨_,⟨⟨ofDigits_nonneg d,ofDigits_le_one d⟩,valueInPrefix d⟩,
    fun x hx => (p060_l69 (by decide) d x).mp hx.2⟩

theorem p061_l03 (d : ℕ → Fin 2) (n : ℕ) :
    ofDigits d-p060_l44 d n ∈ Icc (0 : ℝ) ((2^n : ℝ)⁻¹) := by
  have h := valueInPrefix d n
  norm_num [p060_l46] at h
  constructor <;> linarith [h.1,h.2]

theorem p061_l04 (n : ℕ) :
    (∀ d : ℕ → Fin 2, ofDigits d-p060_l44 d n ≤ 1/20000) ↔ 15 ≤ n := by
  constructor
  · intro h
    by_contra! k
    have hn : n ≤ 14 := by omega
    have t := h (fun _ => 1)
    rw [ofDigits_eq_sum_add_ofDigits _ n] at t
    have e : ofDigits (fun _ => (1 : Fin 2)) = 1 := ofDigits_const_last_eq_one 1
    simp only [p060_l44,add_sub_cancel_left,e,mul_one,Nat.cast_ofNat] at t
    have l := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn
    have u := inv_anti₀ (by positivity) l
    norm_num at u
    linarith
  · intro h d
    have k := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
    exact (p061_l03 d n).2.trans ((inv_anti₀ (by positivity) k).trans (by norm_num))

theorem p061_l13 (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin 10, ofDigits d = x ∧
      x ∈ Icc (((d 0).val : ℝ)/10) (((d 0).val+1 : ℝ)/10) ∧ ∀ n, x ∈ p060_l46 d n := by
  obtain ⟨d,_,rfl⟩ := ofDigits_SurjOn (b := 10) (by decide) h
  refine ⟨d,rfl,?_,valueInPrefix d⟩
  have k := valueInPrefix d 1
  norm_num [p060_l46,p060_l44,ofDigitsTerm] at k
  constructor <;> linarith [k.1,k.2]

theorem p061_l26 (x : ℝ) (B : ℕ) (h : (B : ℝ) ≤ |x|) (u : |x| < B+1) :
    ∃ d : ℕ → Fin 10, x = if x < 0 then -(B+ofDigits d) else B+ofDigits d := by
  obtain ⟨d,e,_⟩ := p061_l13 (|x|-B) ⟨by linarith,by linarith⟩
  refine ⟨d,?_⟩
  rw [e]
  split
  · rename_i t; rw [abs_of_neg t]; ring
  · rename_i t; rw [abs_of_nonneg (not_lt.mp t)]; ring

theorem p061_l29 (d : ℕ → Fin 10) : Antitone (p060_l46 d) ∧
    ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ ∀ n, x ∈ p060_l46 d n :=
  ⟨prefixChain (by decide) d,_,⟨⟨ofDigits_nonneg d,ofDigits_le_one d⟩,valueInPrefix d⟩,
    fun x hx => (p060_l69 (by decide) d x).mp hx.2⟩

abbrev IntegerTranslation := @p059_l61
abbrev FirstBisection := @p060_l03
abbrev NextBisection := @p060_l11
abbrev PrefixSum := @p060_l44
abbrev PrefixInterval := @p060_l46
abbrev RepeatedBisection := @p060_l26
abbrev BinaryNesting := @exercise_2_5_11
abbrev BinaryRepresentation := @p060_l57
abbrev PrefixValue := @p060_l69
abbrev UniqueBinaryValue := @p060_l72
abbrev BitTruncation := @p061_l03
abbrev FourDecimalAccuracy := @p061_l04
abbrev DecimalRepresentation := @p061_l13
abbrev SignedDecimal := @p061_l26
abbrev UniqueDecimalValue := @p061_l29

end

end Bartle.RealAnalysis.Chapter02
