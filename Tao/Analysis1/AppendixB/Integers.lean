import Tao.Analysis1.Chapter02.Induction
import Tao.Analysis1.Chapter02.Division
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §B.1. Finite words with the units place at zero. -/

namespace Tao.Analysis1.AppendixB
open Finset

abbrev definition_B_1_1_ten := Nat.succ 9
abbrev Ten := definition_B_1_1_ten

abbrev definition_B_1_1 := Fin Ten
abbrev Digit := definition_B_1_1

theorem p349_l26 (i : Digit) :
    i.val = 0 ∨ ∃ j : Digit, i.val = j.val.succ := by
  rcases i with ⟨_ | n,h⟩
  · exact .inl rfl
  · exact .inr ⟨⟨n,Nat.lt_of_succ_lt h⟩,rfl⟩
abbrev DigitSuccessorInterpretation := p349_l26

structure definition_B_1_2 where
  top : ℕ
  place : ℕ → ℕ
  small : ∀ i, place i < Ten
  leading : place top ≠ 0
  padded : ∀ i, top < i → place i = 0
abbrev PositiveWord := definition_B_1_2

def block (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i * Ten ^ i

def definition_B_1_2_value (w : PositiveWord) := block w.place (w.top + 1)
abbrev NaturalValue := definition_B_1_2_value

private theorem shiftBlock (f : ℕ → ℕ) (n : ℕ) :
    block f (n+1) = block (fun i => f (i+1)) n * Ten + f 0 := by
  unfold block
  rw [sum_range_succ',sum_mul]
  simp only [pow_succ, pow_zero, mul_one, mul_assoc]

theorem p349_l36 (f : ℕ → ℕ) (n : ℕ) :
    block f n = Nat.ofDigits Ten ((List.range n).map f) := by
  induction n generalizing f with
  | zero => simp [block]
  | succ n ih =>
    rw [shiftBlock,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.ofDigits_cons]
    simp only [Function.comp_def,Nat.succ_eq_add_one]
    ring
abbrev PositionalSumIsOfDigits := p349_l36

def single (d : Digit) (h : d.val ≠ 0) : PositiveWord :=
  ⟨0,fun i => if i = 0 then d.val else 0,
    fun i => by split; exact d.isLt; decide,
    by simpa using h,fun i hi => if_neg hi.ne'⟩

def splice (r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => f i

def appendUnit (w : PositiveWord) (r : Digit) : PositiveWord where
  top := w.top + 1
  place := splice r.val w.place
  small i := by cases i with
    | zero => exact r.isLt
    | succ i => exact w.small i
  leading := w.leading
  padded i h := by cases i with
    | zero => omega
    | succ i => exact w.padded i (Nat.lt_of_succ_lt_succ h)

theorem p351_l10 (w : PositiveWord) (r : Digit) :
    NaturalValue (appendUnit w r) = NaturalValue w * Ten + r.val :=
  shiftBlock (appendUnit w r).place (w.top+1)
abbrev AdjoinUnitsDigit := p351_l10

theorem p351_l11 (w : PositiveWord) :
    NaturalValue (appendUnit w 0) = NaturalValue w * Ten ∧
      NaturalValue w * Ten = ∑ i ∈ range (w.top+1), w.place i * Ten^(i+1) := by
  constructor
  · simpa using p351_l10 w 0
  · simp only [NaturalValue,definition_B_1_2_value,block,sum_mul,pow_succ,mul_assoc]
abbrev DecimalShiftByOne := p351_l11

def w3049 := appendUnit (appendUnit (appendUnit (single 3 (by decide)) 0) 4) 9

theorem p349_l33 : NaturalValue w3049 = 3049 ∧
    (¬ ∃ w : PositiveWord, w.top = 3 ∧ (List.range 4).map w.place = [3,9,4,0]) ∧
    (¬ ∃ w : PositiveWord, w.top = 0 ∧ w.place 0 = 0) := by
  refine ⟨?_,?_,?_⟩
  · rw [w3049,p351_l10,p351_l10,p351_l10]
    norm_num [NaturalValue,definition_B_1_2_value,block,single,Ten,definition_B_1_1_ten]
  · rintro ⟨w,e,h⟩
    have f : some (w.place 3) = some 0 := congrArg (fun ds : List ℕ => ds[3]?) h
    exact w.leading (by rw [e,Option.some.inj f])
  · rintro ⟨w,e,h⟩
    exact w.leading (by rw [e,h])
abbrev ValidAndInvalidIntegerWords := p349_l33

theorem remark_B_1_3 (d : Digit) (h : d.val ≠ 0) :
    NaturalValue (single d h) = d.val ∧
    NaturalValue (single 3 (by decide)) = 3 ∧
    NaturalValue (appendUnit (single 1 (by decide)) 0) = Ten ∧ Ten = 10 := by
  have s (a : Digit) (ha : a.val ≠ 0) : NaturalValue (single a ha) = a.val := by
    simp [NaturalValue,definition_B_1_2_value,block,single]
  refine ⟨s d h,s 3 (by decide),?_,rfl⟩
  rw [p351_l10,s] <;> rfl
abbrev SingleDigitAndTen := remark_B_1_3

theorem p349_l21 :
    NaturalValue (appendUnit (single 3 (by decide)) 4) = 34 ∧ (34 : ℕ) ≠ 3 * 4 := by
  rw [p351_l10,(remark_B_1_3 3 (by decide)).1]
  decide
abbrev ConcatenationIsNotMultiplication := p349_l21

theorem p350_l11 (w : PositiveWord) :
    0 < w.place w.top * Ten^w.top ∧ w.place w.top * Ten^w.top ≤ NaturalValue w := by
  have ht : 0 < Ten := by decide
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero w.leading) (Nat.pow_pos ht),?_⟩
  unfold NaturalValue definition_B_1_2_value block
  rw [sum_range_succ]
  exact Nat.le_add_left _ _
abbrev LeadingTermPositive := p350_l11

theorem word_pos (w : PositiveWord) : 0 < NaturalValue w :=
  (p350_l11 w).1.trans_le (p350_l11 w).2

theorem p350_l22 (m : ℕ) (h : 0 < m) :
    Ten ≤ m ∨ m ∈ [1,2,3,4,5,6,7,8,9] := by
  simp [Ten,definition_B_1_1_ten]
  omega
abbrev SmallOrAtLeastTen := p350_l22

theorem p350_l27 (w : PositiveWord) (h : 0 < w.top) : Ten ≤ NaturalValue w := by
  have e : Ten ≤ Ten^w.top :=
    calc
      Ten = Ten^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < Ten) h
  exact (e.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero w.leading))).trans
    (p350_l11 w).2
abbrev SeveralDigitsAtLeastTen := p350_l27

theorem p350_l35 (m : ℕ) (h : Ten ≤ m) :
    ∃ s : ℕ, ∃ r : Digit, 0 < s ∧ s < s * Ten ∧ s * Ten ≤ m ∧ m = s * Ten + r.val := by
  obtain ⟨s,r,_,hr,he⟩ := Chapter02.EuclideanDivision m Ten
    ((Chapter02.PositiveIffNatPositive Ten).mpr (by decide))
  change 10 ≤ m at h
  change r < 10 at hr
  change m = s * 10 + r at he
  refine ⟨s,⟨r,hr⟩,by omega,?_,?_,he⟩
  · change s < s * 10; omega
  · change s * 10 ≤ m; omega
abbrev SmallerPositiveQuotient := p350_l35

theorem p351_l37 (a b : ℕ) (u v : Digit)
    (e : a * Ten + u.val = b * Ten + v.val) :
    ((v.val : ℤ) - u.val = ((a : ℤ) - b) * Ten) ∧
    (-(Ten : ℤ) < (v.val : ℤ) - u.val ∧ (v.val : ℤ) - u.val < Ten) ∧
    a = b ∧ u = v := by
  have hu : u.val < 10 := u.isLt
  have hv : v.val < 10 := v.isLt
  change a * 10 + u.val = b * 10 + v.val at e
  have ha : a = b := by omega
  have hd : u = v := Fin.ext (by omega)
  subst b
  subst v
  norm_num [Ten,definition_B_1_1_ten]
abbrev EqualUnitsAndQuotients := p351_l37

theorem word_ext {a b : PositiveWord} (ht : a.top = b.top)
    (hp : ∀ i, a.place i = b.place i) : a = b := by
  rcases a with ⟨n,f,_,_,_⟩
  rcases b with ⟨m,g,_,_,_⟩
  change n = m at ht
  have hf : f = g := funext hp
  subst m
  subst g
  rfl

theorem p351_l28 (w : PositiveWord) (h : 0 < w.top) :
    ∃ a : PositiveWord, ∃ r : Digit, w = appendUnit a r := by
  let a : PositiveWord :=
    ⟨w.top-1,fun i => w.place (i+1),fun i => w.small _,
      by simpa [Nat.sub_add_cancel h] using w.leading,
      fun i hi => w.padded _ (by omega)⟩
  refine ⟨a,⟨w.place 0,w.small 0⟩,word_ext ?_ ?_⟩
  · exact (Nat.sub_add_cancel h).symm
  · intro i; cases i <;> rfl
abbrev SplitOffUnits := p351_l28

theorem p351_l48 (a : PositiveWord) (r : Digit) :
    NaturalValue a < NaturalValue (appendUnit a r) := by
  rw [p351_l10]
  change NaturalValue a < NaturalValue a * 10 + r.val
  have := word_pos a
  omega
abbrev ShorterPrefixInductionBound := p351_l48

theorem theorem_B_1_4 (m : ℕ) (hm : 0 < m) : ∃! w : PositiveWord, NaturalValue w = m := by
  refine Chapter02.StrongInductionFrom 1 (fun x => ∃! w : PositiveWord, NaturalValue w = x)
    ?_ m hm
  intro x hx ih
  by_cases h : x < Ten
  · let d : Digit := ⟨x,h⟩
    have hd : d.val ≠ 0 := Nat.ne_of_gt hx
    refine ⟨single d hd,(remark_B_1_3 d hd).1,?_⟩
    intro w hw
    have ht : w.top = 0 := Nat.eq_zero_of_not_pos fun k => h.not_ge (hw ▸ p350_l27 w k)
    refine word_ext (b := single d hd) ht ?_
    intro i
    cases i with
    | zero => simpa [NaturalValue,definition_B_1_2_value,block,ht,single,d] using hw
    | succ i => simpa [single] using w.padded (i+1) (by omega)
  obtain ⟨s,r,hs,lt,le,e⟩ := p350_l35 x (le_of_not_gt h)
  obtain ⟨a,ha,uniq⟩ := ih s hs (lt.trans_le le)
  refine ⟨appendUnit a r,by dsimp only; rw [p351_l10,ha,← e],?_⟩
  intro w hw
  have ht : 0 < w.top := by
    by_contra! bad
    have hz := Nat.eq_zero_of_le_zero bad
    have f : w.place 0 = x := by
      simpa [NaturalValue,definition_B_1_2_value,block,hz] using hw
    exact h (f ▸ w.small 0)
  obtain ⟨b,u,rfl⟩ := p351_l28 w ht
  rw [p351_l10] at hw
  obtain ⟨hb,hu⟩ := (p351_l37 _ _ u r (hw.trans e)).2.2
  rw [uniq b hb,hu]
abbrev UniquePositiveExpansion := theorem_B_1_4

noncomputable def p351_l58 (m : ℕ) (hm : 0 < m) :=
  Classical.choose (theorem_B_1_4 m hm).exists
noncomputable abbrev DecimalExpansion := p351_l58

theorem expansion_value (m : ℕ) (hm : 0 < m) :
    NaturalValue (DecimalExpansion m hm) = m :=
  Classical.choose_spec (theorem_B_1_4 m hm).exists

theorem value_injective : Function.Injective NaturalValue := by
  intro a b e
  exact (theorem_B_1_4 _ (word_pos b)).unique e rfl

inductive p352_l07
  | zero
  | pos (w : PositiveWord)
  | neg (w : PositiveWord)
abbrev SignedWord := p352_l07

def integerValue : SignedWord → ℤ
  | .zero => 0
  | .pos w => NaturalValue w
  | .neg w => -(NaturalValue w : ℤ)

theorem p352_l09 (z : ℤ) : ∃ w, integerValue w = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨.zero,rfl⟩
    | succ n =>
      obtain ⟨w,hw⟩ := (theorem_B_1_4 (n+1) (by omega)).exists
      exact ⟨.pos w,congrArg Int.ofNat hw⟩
  | negSucc n =>
    obtain ⟨w,hw⟩ := (theorem_B_1_4 (n+1) (by omega)).exists
    exact ⟨.neg w,congrArg (fun m : ℕ => -(m : ℤ)) hw⟩
abbrev EveryIntegerHasSignedWord := p352_l09

theorem p352_l10 (q : ℚ) :
    ∃ a b : SignedWord, integerValue b ≠ 0 ∧ (integerValue a : ℚ) / integerValue b = q := by
  obtain ⟨a,ha⟩ := p352_l09 q.num
  obtain ⟨b,hb⟩ := p352_l09 q.den
  refine ⟨a,b,?_⟩
  rw [ha,hb,Int.cast_natCast]
  exact ⟨by exact_mod_cast q.den_pos.ne',Rat.num_div_den q⟩
abbrev RationalAsSignedWordRatio := p352_l10

def Presents (a b : ℤ) (q : ℚ) := ∃ u v : SignedWord,
  integerValue u = a ∧ integerValue v = b ∧ integerValue v ≠ 0 ∧
    (integerValue u : ℚ) / integerValue v = q

theorem p352_l11 :
    Presents 335 113 (335/113) ∧ Presents (-1) 2 (-1/2) ∧
    ((6,4) : ℤ × ℤ) ≠ (3,2) ∧ Presents 6 4 (3/2) ∧ Presents 3 2 (3/2) := by
  have showRatio (a b : ℤ) (q : ℚ) (p : b ≠ 0) (e : (a : ℚ) / b = q) :
      Presents a b q := by
    obtain ⟨u,hu⟩ := p352_l09 a
    obtain ⟨v,hv⟩ := p352_l09 b
    exact ⟨u,v,hu,hv,by rw [hv]; exact p,by rw [hu,hv]; exact e⟩
  refine ⟨showRatio _ _ _ ?_ ?_,showRatio _ _ _ ?_ ?_,?_,
    showRatio _ _ _ ?_ ?_,showRatio _ _ _ ?_ ?_⟩ <;> norm_num
abbrev RationalWordExamples := p352_l11

end Tao.Analysis1.AppendixB
