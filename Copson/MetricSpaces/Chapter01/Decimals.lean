import Copson.MetricSpaces.Chapter01.Sets
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Real
namespace Copson.MetricSpaces.Chapter01

theorem p019_l34 (terms : ℕ → ℝ) : ¬Function.Surjective terms := by
  intro covers
  exact p008_l37 ((countable_range terms).mono (by rw [covers.range_eq]; exact subset_univ _))
abbrev NoRealEnumeration := p019_l34

abbrev Decimal := ℕ → Fin 10
def canonical (digits : Decimal) : Prop := ∀ start, ∃ i, (digits (i + start)).val < 9

private lemma properValue {digits : Decimal} (notNines : ∃ i, (digits i).val < 9) :
    ofDigits digits < 1 := by
  obtain ⟨i, smaller⟩ := notNines
  have allNines : ofDigits (fun _ : ℕ => (9 : Fin 10)) = 1 := ofDigits_const_last_eq_one 9
  rw [← allNines]
  unfold ofDigits
  refine Summable.tsum_lt_tsum (i := i) ?_ ?_ summable_ofDigitsTerm summable_ofDigitsTerm
  · intro n
    unfold ofDigitsTerm
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (show (digits n).val ≤ 9 from Nat.le_of_lt_succ (digits n).isLt)
  · unfold ofDigitsTerm
    exact mul_lt_mul_of_pos_right (by exact_mod_cast smaller) (by positivity)

lemma canonicalValue {digits : Decimal} (normal : canonical digits) :
    ofDigits digits ∈ Ico 0 1 :=
  ⟨ofDigits_nonneg _, properValue (digits := digits) (normal 0)⟩

private lemma canonicalExpansion {x : ℝ} (member : x ∈ Ico 0 1) :
    canonical (Real.digits x 10) := by
  intro start
  by_contra! impossible
  have nines : (fun i => Real.digits x 10 (i + start)) = fun _ => (9 : Fin 10) := by
    funext i
    apply Fin.ext
    change (Real.digits x 10 (i + start)).val = 9
    have := impossible i
    omega
  have expansion := ofDigits_eq_sum_add_ofDigits (Real.digits x 10) start
  rw [ofDigits_digits (b := 10) (by decide) member, nines,
    show ofDigits (fun _ : ℕ => (9 : Fin 10)) = 1 from ofDigits_const_last_eq_one 9] at expansion
  have scaled := congrArg (fun value : ℝ => (↑(10 : ℕ) : ℝ) ^ start * value) expansion
  rw [mul_add, ofDigits_digits_sum_eq (b := 10) member start, mul_one,
    mul_inv_cancel₀ (by positivity)] at scaled
  exact (Nat.lt_floor_add_one _).ne scaled

theorem p020_l02 {x : ℝ} (member : x ∈ Ico 0 1) :
    canonical (Real.digits x 10) ∧ ofDigits (Real.digits x 10) = x :=
  ⟨canonicalExpansion member, ofDigits_digits (by decide) member⟩
abbrev DecimalExpansion := @p020_l02

private lemma nextDigit (digits : Decimal) :
    10 * ofDigits digits = ((digits 0).val : ℝ) + ofDigits (fun i => digits (i + 1)) := by
  conv_lhs => rw [ofDigits_eq_sum_add_ofDigits digits 1]
  norm_num [Finset.sum_range_one, ofDigitsTerm]
  <;> ring

private lemma tailCanonical {digits : Decimal} (normal : canonical digits) :
    canonical (fun i => digits (i + 1)) := by
  intro start
  simpa only [Nat.add_assoc] using normal (start + 1)

private lemma decimalHead {left right : Decimal} (first : canonical left) (second : canonical right)
    (equal : ofDigits left = ofDigits right) :
    left 0 = right 0 ∧ ofDigits (fun i => left (i + 1)) = ofDigits (fun i => right (i + 1)) := by
  have balance := nextDigit left
  rw [equal, nextDigit right] at balance
  have digitsEqual : left 0 = right 0 := by
    apply Fin.ext
    have compare : ((left 0).val : ℝ) < (right 0).val + 1 := by
      linarith [properValue (digits := fun i => right (i + 1)) (second 1),
        ofDigits_nonneg (fun i => left (i + 1))]
    have reverse : ((right 0).val : ℝ) < (left 0).val + 1 := by
      linarith [properValue (digits := fun i => left (i + 1)) (first 1),
        ofDigits_nonneg (fun i => right (i + 1))]
    exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast compare))
      (Nat.le_of_lt_succ (by exact_mod_cast reverse))
  rw [digitsEqual] at balance
  exact ⟨digitsEqual, (add_left_cancel balance).symm⟩

theorem p020_l04 {left right : Decimal} (first : canonical left) (second : canonical right)
    (equal : ofDigits left = ofDigits right) : left = right := by
  funext index
  induction index generalizing left right with
  | zero => exact (decimalHead first second equal).1
  | succ n previous =>
    exact previous (left := fun i => left (i + 1)) (right := fun i => right (i + 1))
      (tailCanonical first) (tailCanonical second) (decimalHead first second equal).2
abbrev UniqueCanonicalDecimal := @p020_l04

def p020_l11 (digit : Fin 10) : Fin 10 :=
  if digit.val = 9 then 0 else if digit.val = 8 then 7 else digit + 1
abbrev DiagonalDigit := p020_l11

theorem p020_l13 (rows : ℕ → Decimal) (normal : ∀ n, canonical (rows n)) :
    let diagonal := fun i => DiagonalDigit (rows i i)
    ofDigits diagonal ∈ Ico 0 1 ∧ ∀ n, ofDigits diagonal ≠ ofDigits (rows n) := by
  let diagonal := fun i => DiagonalDigit (rows i i)
  have rule : ∀ digit, (DiagonalDigit digit).val < 9 ∧ DiagonalDigit digit ≠ digit := by decide
  have valid : canonical diagonal := fun start => ⟨0, (rule _).1⟩
  refine ⟨canonicalValue valid, fun n equal => ?_⟩
  exact (rule (rows n n)).2 (congrFun (p020_l04 valid (normal n) equal) n)
abbrev DiagonalDiffersFromEveryRow := p020_l13

theorem p020_l14_counterexample :
    ∃ rows : ℕ → Decimal, (∀ n, canonical (rows n) ∧ ofDigits (rows n) ∈ Ioo 0 1) ∧
      ofDigits (fun i => DiagonalDigit (rows i i)) = 0 := by
  let rows := fun n i : ℕ => if i = n then (9 : Fin 10) else 0
  refine ⟨rows, fun n => ?_, ?_⟩
  · have normal : canonical (rows n) := by
      intro start
      exact ⟨n + 1, by simp [rows, show n + 1 + start ≠ n by omega]⟩
    refine ⟨normal, ?_, (canonicalValue normal).2⟩
    have positive : 0 < ofDigitsTerm (rows n) n := by
      norm_num [ofDigitsTerm, rows]
      <;> positivity
    exact positive.trans_le (summable_ofDigitsTerm.le_tsum n (fun _ _ => ofDigitsTerm_nonneg))
  · simp [rows, DiagonalDigit, p020_l11, ofDigits, ofDigitsTerm]
abbrev DiagonalMayReachZero := p020_l14_counterexample

private def positiveReplacement (digit : Fin 10) :=
  if digit.val = 9 then (1 : Fin 10) else DiagonalDigit digit

-- Digits avoid zero because of Errata Copson-008.
theorem p020_l14_corrected (rows : ℕ → Decimal) (normal : ∀ n, canonical (rows n)) :
    ∃ diagonal : Decimal, ofDigits diagonal ∈ Ioo 0 1 ∧
      ∀ n, ofDigits diagonal ≠ ofDigits (rows n) := by
  have rule : ∀ digit, 0 < (positiveReplacement digit).val ∧ (positiveReplacement digit).val < 9 ∧
      positiveReplacement digit ≠ digit := by decide
  let diagonal := fun i => positiveReplacement (rows i i)
  have valid : canonical diagonal := fun start => ⟨0, (rule _).2.1⟩
  refine ⟨diagonal, ⟨?_, (canonicalValue valid).2⟩, fun n equal =>
    (rule (rows n n)).2.2 (congrFun (p020_l04 valid (normal n) equal) n)⟩
  have positive : 0 < ((diagonal 0).val : ℝ) := by exact_mod_cast (rule (rows 0 0)).1
  linarith [nextDigit diagonal, ofDigits_nonneg (fun i => diagonal (i + 1))]
abbrev PositiveDiagonalWitness := p020_l14_corrected

theorem p020_l17 (terms : ℕ → Ioo (0 : ℝ) 1) :
    ∃ missing ∈ Ioo (0 : ℝ) 1, ∀ n, missing ≠ (terms n).val := by
  have member (n : ℕ) := Ioo_subset_Ico_self (terms n).property
  obtain ⟨diagonal, inside, different⟩ :=
    p020_l14_corrected (fun n => Real.digits (terms n).val 10)
      (fun n => (p020_l02 (member n)).1)
  exact ⟨_, inside, fun n => by simpa only [(p020_l02 (member n)).2] using different n⟩
abbrev DecimalOmission := p020_l17

end Copson.MetricSpaces.Chapter01
