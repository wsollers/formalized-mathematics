import Tao.Analysis1.AppendixB.Integers

/-! §B.1. Carry propagation, the last occupied place, and shifted rows. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open Finset

def w372 := appendUnit (appendUnit (single 3 (by decide)) 7) 2

theorem exercise_B_1_1_example :
    NaturalValue w372 = 372 ∧ w372.place 0 = 2 ∧ w372.place 1 = 7 ∧
    w372.place 2 = 3 ∧ ∀ i, 2 < i → w372.place i = 0 := by
  refine ⟨?_,rfl,rfl,rfl,w372.padded⟩
  rw [w372,p351_l10,p351_l10,(remark_B_1_3 3 (by decide)).1] <;> rfl
abbrev UnitsFirstPaddingExample := exercise_B_1_1_example

variable (a b : PositiveWord)

def exercise_B_1_1_carry : ℕ → ℕ
  | 0 => 0
  | i+1 => if a.place i + b.place i + exercise_B_1_1_carry i < 10 then 0 else 1
abbrev Carry := exercise_B_1_1_carry

def column (i : ℕ) := a.place i + b.place i + Carry a b i

def exercise_B_1_1_output (i : ℕ) :=
  if column a b i < 10 then column a b i else column a b i - 10
abbrev OutputDigit := exercise_B_1_1_output

theorem exercise_B_1_1_step (i : ℕ) :
    Carry a b 0 = 0 ∧ Carry a b i ≤ 1 ∧
    column a b i = OutputDigit a b i + Carry a b (i+1) * Ten := by
  have hc (n : ℕ) : Carry a b n ≤ 1 := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => unfold Carry; rw [exercise_B_1_1_carry]; split <;> decide
  refine ⟨rfl,hc i,?_⟩
  change column a b i = (if column a b i < 10 then column a b i else column a b i - 10) +
    (if column a b i < 10 then 0 else 1) * 10
  split <;> omega
abbrev BinaryCarryAndColumnBalance := exercise_B_1_1_step

theorem exercise_B_1_1_digits (i : ℕ) : OutputDigit a b i < Ten := by
  have ha : a.place i < 10 := a.small i
  have hb : b.place i < 10 := b.small i
  have hc := (exercise_B_1_1_step a b i).2.1
  change (if column a b i < 10 then column a b i else column a b i - 10) < 10
  unfold column
  split <;> omega
abbrev AllOutputPlacesAreDigits := exercise_B_1_1_digits

theorem exercise_B_1_1_invariant (n : ℕ) :
    block a.place n + block b.place n =
    block (OutputDigit a b) n + Carry a b n * Ten^n := by
  induction n with
  | zero => simp [block,(exercise_B_1_1_step a b 0).1]
  | succ i ih =>
    have step (f : ℕ → ℕ) : block f (i+1) = block f i + f i * Ten^i :=
      sum_range_succ _ i
    rw [step,step,step,pow_succ]
    calc
      _ = block a.place i + block b.place i + (a.place i + b.place i) * Ten^i := by ring
      _ = block (OutputDigit a b) i + column a b i * Ten^i := by rw [ih]; unfold column; ring
      _ = _ := by rw [(exercise_B_1_1_step a b i).2.2]; ring
abbrev PartialAdditionWithCarry := exercise_B_1_1_invariant

def outer := max a.top b.top

private theorem outside (i : ℕ) (hi : outer a b < i) :
    OutputDigit a b i = Carry a b i ∧ Carry a b (i+1) = 0 := by
  have hi' := (max_lt_iff.mp hi)
  have hc := (exercise_B_1_1_step a b i).2.1
  have h : column a b i = Carry a b i := by
    simp [column,a.padded i hi'.1,b.padded i hi'.2]
  have e := (exercise_B_1_1_step a b i).2.2
  rw [h] at e
  change Carry a b i = OutputDigit a b i + Carry a b (i+1) * 10 at e
  omega

theorem exercise_B_1_1_last :
    ∃ l, outer a b ≤ l ∧ l ≤ outer a b + 1 ∧ OutputDigit a b l ≠ 0 ∧
      ∀ i, l < i → OutputDigit a b i = 0 := by
  let t := outer a b
  have stop (i : ℕ) (hi : t+1 < i) : OutputDigit a b i = 0 := by
    cases i with
    | zero => omega
    | succ i =>
      exact (outside a b _ (show t < i+1 by omega)).1.trans
        (outside a b i (show t < i by omega)).2
  have last := (outside a b (t+1) (Nat.lt_succ_self t)).1
  by_cases c : Carry a b (t+1) = 0
  · refine ⟨t,le_rfl,Nat.le_succ _,?_,?_⟩
    · have e := (exercise_B_1_1_step a b t).2.2
      rw [c,zero_mul,add_zero] at e
      rw [← e]
      unfold column
      rcases le_total b.top a.top with h | h
      · have h' : t = a.top := max_eq_left h
        rw [h']; have := a.leading; omega
      · have h' : t = b.top := max_eq_right h
        rw [h']; have := b.leading; omega
    · intro i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | h
      · exact e ▸ last.trans c
      · exact stop i h
  · exact ⟨t+1,Nat.le_succ _,le_rfl,fun h => c (last.symm.trans h),stop⟩
abbrev LastNonzeroSumColumn := exercise_B_1_1_last

private theorem block_pad (w : PositiveWord) (n : ℕ) (h : w.top < n) :
    block w.place n = NaturalValue w := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_of_lt h))
  intro i _ hi
  simp only [mem_range] at hi
  rw [w.padded i (by omega),zero_mul]

theorem exercise_B_1_1 :
    ∃! w : PositiveWord, w.place = OutputDigit a b ∧
      NaturalValue w = NaturalValue a + NaturalValue b := by
  obtain ⟨l,_,hl,hne,hzero⟩ := exercise_B_1_1_last a b
  let w : PositiveWord := ⟨l,OutputDigit a b,exercise_B_1_1_digits a b,hne,hzero⟩
  let n := outer a b + 2
  have e := exercise_B_1_1_invariant a b n
  have ht : outer a b < n := by unfold n; omega
  have hw : w.top < n := Nat.lt_succ_of_le hl
  have hc : Carry a b n = 0 :=
    (outside a b (outer a b+1) (Nat.lt_succ_self _)).2
  rw [block_pad a n (max_lt_iff.mp ht).1,block_pad b n (max_lt_iff.mp ht).2,
    hc,zero_mul,add_zero] at e
  have hv : NaturalValue w = NaturalValue a + NaturalValue b :=
    (block_pad w n hw).symm.trans e.symm
  exact ⟨w,⟨rfl,hv⟩,fun _ h => value_injective (h.2.trans hv.symm)⟩
abbrev LongAdditionCorrect := exercise_B_1_1

def longAdd := Classical.choose (exercise_B_1_1 a b).exists

theorem longAdd_value : NaturalValue (longAdd a b) = NaturalValue a + NaturalValue b :=
  (Classical.choose_spec (exercise_B_1_1 a b).exists).2

theorem p352_l33 (c : PositiveWord) :
    longAdd (longAdd a b) c = longAdd a (longAdd b c) := by
  apply value_injective
  simp only [longAdd_value,add_assoc]
abbrev ColumnAdditionAssociative := p352_l33

/- Allow empty rows, implement one digit times the multiplicand by repeated
   column addition, then add a zero place for each shift. -/
def rowValue : Option PositiveWord → ℕ
  | none => 0
  | some w => NaturalValue w

def addRows : Option PositiveWord → Option PositiveWord → Option PositiveWord
  | none, y => y
  | x, none => x
  | some x, some y => some (longAdd x y)

private theorem addRows_value (x y : Option PositiveWord) :
    rowValue (addRows x y) = rowValue x + rowValue y := by
  cases x <;> cases y <;> simp [addRows,rowValue,longAdd_value]

def copies : ℕ → Option PositiveWord
  | 0 => none
  | n+1 => addRows (copies n) (some a)

def shiftRow (x : Option PositiveWord) : ℕ → Option PositiveWord
  | 0 => x
  | i+1 => (shiftRow x i).map (fun w => appendUnit w 0)

def rows : ℕ → Option PositiveWord
  | 0 => none
  | i+1 => addRows (rows i) (shiftRow (copies a (b.place i)) i)

theorem p352_l04 :
    ∃ w : PositiveWord, rows a b (b.top+1) = some w ∧
      NaturalValue w = NaturalValue a * NaturalValue b := by
  have cp (n : ℕ) : rowValue (copies a n) = NaturalValue a * n := by
    induction n with
    | zero => simp [copies,rowValue]
    | succ i ih => rw [copies,addRows_value,ih,Nat.mul_succ] <;> rfl
  have sh (x : Option PositiveWord) (i : ℕ) :
      rowValue (shiftRow x i) = rowValue x * Ten^i := by
    induction i with
    | zero => simp [shiftRow]
    | succ i ih =>
      rw [shiftRow,pow_succ,← mul_assoc,← ih]
      cases shiftRow x i <;> simp [rowValue,p351_l10]
  have val (n : ℕ) : rowValue (rows a b n) = NaturalValue a * block b.place n := by
    induction n with
    | zero => simp [rows,rowValue,block]
    | succ i ih =>
      rw [rows,addRows_value,ih,sh,cp]
      unfold block
      rw [sum_range_succ,mul_add,mul_assoc]
  have e : rowValue (rows a b (b.top+1)) = NaturalValue a * NaturalValue b := val _
  cases h : rows a b (b.top+1) with
  | none =>
    rw [h] at e
    exact False.elim ((Nat.mul_pos (word_pos a) (word_pos b)).ne e)
  | some w =>
    rw [h] at e
    exact ⟨w,rfl,e⟩
abbrev LongMultiplicationByShiftedRows := p352_l04

end Tao.Analysis1.AppendixB
