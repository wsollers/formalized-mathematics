import Tao.Analysis1.AppendixB.Columns
import Tao.Analysis1.Chapter07.Positive
import Mathlib.Algebra.BigOperators.Intervals

/-! §B.2. Decimal points, descending place labels, and rational truncations. -/

noncomputable section
namespace Tao.Analysis1.AppendixB
open Finset Filter Chapter06 Chapter07
open scoped Topology

theorem p353_l08 : Function.Bijective rowValue := by
  constructor
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact False.elim ((word_pos b).ne h)
    · exact False.elim ((word_pos a).ne' h)
    · exact congrArg some (value_injective h)
  · intro n
    cases n with
    | zero => exact ⟨none,rfl⟩
    | succ n => exact ⟨some (DecimalExpansion (n+1) (by omega)),expansion_value _ (by omega)⟩
abbrev WholePartBijection := p353_l08

structure Mantissa where
  whole : ℕ
  frac : ℕ → Digit

structure definition_B_2_1 where
  negative : Bool
  body : Mantissa
abbrev RealDecimal := definition_B_2_1

def placeUnit (n : ℕ) := (1 / 10 : ℝ)^n

theorem unit_positive (n : ℕ) : 0 < placeUnit n := by unfold placeUnit; positivity

theorem unit_succ (n : ℕ) : placeUnit (n+1) = placeUnit n / 10 := by
  unfold placeUnit
  rw [pow_succ]
  ring

theorem unit_limit : Approaches placeUnit 0 :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/10 by norm_num) (by norm_num)

theorem p353_l14 (n : ℕ) : placeUnit n = (10 : ℝ)^(-(n : ℤ)) := by
  rw [zpow_neg,zpow_natCast,placeUnit,one_div,inv_pow]
abbrev NegativePlaceWeight := p353_l14

def fractionTerm (d : Mantissa) (k : ℕ) := ((d.frac k).val : ℝ) * placeUnit (k+1)

theorem frac_nonneg (d : Mantissa) (k : ℕ) : 0 ≤ fractionTerm d k :=
  mul_nonneg (Nat.cast_nonneg _) (unit_positive _).le

theorem exercise_B_2_1_tail (d : Mantissa) :
    Absolute (fractionTerm d) ∧ SumsTo (fractionTerm d) (∑' k, fractionTerm d k) := by
  have bound (i : ℕ) : |fractionTerm d i| ≤ placeUnit i := by
    rw [abs_of_nonneg (frac_nonneg _ _),fractionTerm,unit_succ]
    have h : (d.frac i).val < 10 := (d.frac i).isLt
    have h' : ((d.frac i).val : ℝ) < 10 := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_right h' (unit_positive i)]
  have g : SeriesConverges placeUnit :=
    ⟨_,((GeometricSeries (1/10)).2 (by norm_num)).2⟩
  obtain ⟨⟨s,hs⟩,absConv,_⟩ := corollary_7_3_2 bound g
  have e := ((p187_l11_bridge (frac_nonneg d) s).mp hs).tsum_eq
  exact ⟨absConv,e.symm ▸ hs⟩
abbrev FractionalGeometricComparison := exercise_B_2_1_tail

def magnitude (d : Mantissa) := (d.whole : ℝ) + ∑' i, fractionTerm d i

def sign (neg : Bool) : ℝ := if neg then -1 else 1

def definition_B_2_1_value (s : RealDecimal) := sign s.negative * magnitude s.body
abbrev RealValue := definition_B_2_1_value

def wordFor (d : Mantissa) : Option PositiveWord := (Equiv.ofBijective rowValue p353_l08).symm d.whole
def high (d : Mantissa) := ((wordFor d).map (fun w => w.top)).getD 0
def leftDigit (d : Mantissa) (i : ℕ) := ((wordFor d).map (fun w => w.place i)).getD 0

theorem whole_sum (d : Mantissa) :
    (∑ i ∈ range (high d + 1), (leftDigit d i : ℝ) * 10^i) = d.whole := by
  have e : rowValue (wordFor d) = d.whole :=
    (Equiv.ofBijective rowValue p353_l08).apply_symm_apply _
  have b : block (leftDigit d) (high d + 1) = d.whole := by
    unfold leftDigit high
    cases h : wordFor d with
    | none => rw [h] at e; simpa [block,rowValue] using e
    | some w => rw [h] at e; exact e
  change (∑ i ∈ range (high d + 1), leftDigit d i * 10^i) = d.whole at b
  exact_mod_cast b

-- Offset k has integer place label high − k; the first fractional offset is high + 1.
def definition_B_2_1_terms (d : Mantissa) (k : ℕ) : ℝ :=
  if k ≤ high d then (leftDigit d (high d-k) : ℝ) * 10^(high d-k)
  else fractionTerm d (k-(high d+1))
abbrev DescendingTerms := definition_B_2_1_terms

theorem p353_l10 (d : Mantissa) :
    Prefix (DescendingTerms d) (high d+1) = (d.whole : ℝ) ∧
    ∀ i, DescendingTerms d (high d+1+i) =
      ((d.frac i).val : ℝ) * 10^(-((i+1 : ℕ) : ℤ)) := by
  constructor
  · refine Eq.trans ?_ (whole_sum d)
    rw [← sum_range_reflect (fun j => (leftDigit d j : ℝ) * 10^j) (high d+1)]
    apply sum_congr rfl
    intro i hi
    have h : i ≤ high d := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [DescendingTerms,definition_B_2_1_terms,h]
  · intro i
    simp [DescendingTerms,definition_B_2_1_terms,show ¬ high d + 1 + i ≤ high d by omega,
      fractionTerm,p353_l14]
abbrev SplitAtDecimalPoint := p353_l10

theorem p353_l15 (s : RealDecimal) :
    SumsTo (DescendingTerms s.body) (magnitude s.body) ∧
    SumsTo (fun i => sign s.negative * DescendingTerms s.body i) (RealValue s) := by
  have h : SumsTo (DescendingTerms s.body) (magnitude s.body) := by
    apply (DropPrefixLimit _ (high s.body + 1) _).mpr
    have t : (fun i => DescendingTerms s.body (high s.body + 1 + i)) =
        fractionTerm s.body := by
      funext i
      rw [(p353_l10 _).2,fractionTerm,p353_l14]
    rw [t,(p353_l10 _).1,magnitude,add_sub_cancel_left]
    exact (exercise_B_2_1_tail _).2
  exact ⟨h,proposition_7_2_14_b h _⟩
abbrev SignedOrderedDecimalSum := p353_l15

theorem exercise_B_2_1 (s : RealDecimal) : Absolute (DescendingTerms s.body) := by
  have p (i : ℕ) : 0 ≤ DescendingTerms s.body i := by
    unfold DescendingTerms definition_B_2_1_terms
    split
    · positivity
    · exact frac_nonneg _ _
  exact (p187_l11 p).mpr ⟨_,(p353_l15 s).1⟩
abbrev AbsoluteDecimalSeries := exercise_B_2_1

def digitsThrough (d : Mantissa) : ℕ → ℕ
  | 0 => d.whole
  | n+1 => 10 * digitsThrough d n + (d.frac n).val

def cut (d : Mantissa) (n : ℕ) := (digitsThrough d n : ℝ) * placeUnit n

theorem cut_step (d : Mantissa) (n : ℕ) :
    cut d (n+1) = cut d n + fractionTerm d n := by
  unfold cut fractionTerm
  rw [digitsThrough,unit_succ]
  push_cast
  ring

theorem cut_sum (d : Mantissa) (n : ℕ) :
    cut d n = (d.whole : ℝ) + Prefix (fractionTerm d) n := by
  induction n with
  | zero => simp [cut,digitsThrough,placeUnit]
  | succ n ih => rw [cut_step,ih,prefix_succ,add_assoc]

theorem cut_limit (d : Mantissa) : Approaches (cut d) (magnitude d) := by
  have t := (exercise_B_2_1_tail d).2
  exact (t.const_add (d.whole : ℝ)).congr fun n => (cut_sum d n).symm

theorem magnitude_nonneg (d : Mantissa) : 0 ≤ magnitude d :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (cut_limit d)
    fun i => mul_nonneg (Nat.cast_nonneg _) (unit_positive _).le

def rationalCut (d : Mantissa) (i : ℕ) := (digitsThrough d (i+1) : ℚ) / 10^(i+1)

theorem p349_l13 (d : Mantissa) :
    ∃ h : Chapter05.RationalCauchy (rationalCut d),
      Chapter05.FormalLimit (Chapter05.pack (rationalCut d) h) = magnitude d := by
  have t : Approaches (fun i => (rationalCut d i : ℝ)) (magnitude d) := by
    apply ((ShiftLimit _ _ 1).mp (cut_limit d)).congr
    intro i
    simp [rationalCut,cut,placeUnit,one_div,inv_pow,div_eq_mul_inv]
  have h := (RationalCauchyBridge (rationalCut d)).mpr
    ((RealCompleteness _).mpr ⟨_,t⟩)
  exact ⟨h,tendsto_nhds_unique (proposition_6_1_15 _ h) t⟩
abbrev DecimalAsFormalRationalLimit := p349_l13

theorem p349_l15 (d : Mantissa) (h : d.whole = 3)
    (h₁ : (d.frac 0).val = 1) (h₂ : (d.frac 1).val = 4) (h₃ : (d.frac 2).val = 1)
    (h₄ : (d.frac 3).val = 5) (h₅ : (d.frac 4).val = 9) :
    rationalCut d 0 = 3.1 ∧ rationalCut d 1 = 3.14 ∧ rationalCut d 2 = 3.141 ∧
    rationalCut d 3 = 3.1415 ∧ rationalCut d 4 = 3.14159 := by
  norm_num [rationalCut,digitsThrough,h,h₁,h₂,h₃,h₄,h₅]
abbrev FirstFivePiStylePrefixes := p349_l15

end Tao.Analysis1.AppendixB
