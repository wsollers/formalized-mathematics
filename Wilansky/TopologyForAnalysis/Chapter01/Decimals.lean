import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set Real Function

abbrev DigitStream := ℕ → Fin 10

-- Skipping a finite prefix must never expose a tail of recurring nines.
def CanonicalDecimal (digits : DigitStream) : Prop :=
  ∀ start, ∃ offset, (digits (offset + start)).val < 9

private theorem tailBelowOne {digits : DigitStream} (canonical : CanonicalDecimal digits) :
    ofDigits digits < 1 := by
  obtain ⟨position, smaller⟩ := canonical 0
  rw [Nat.add_zero] at smaller
  rw [← ofDigits_const_last_eq_one 9]
  unfold ofDigits
  refine Summable.tsum_lt_tsum (i := position) (fun i => ?_) ?_
    summable_ofDigitsTerm summable_ofDigitsTerm
  · unfold ofDigitsTerm
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (show (digits i).val ≤ 9 from Nat.le_of_lt_succ (digits i).isLt)
  · unfold ofDigitsTerm
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact Nat.cast_lt.mpr smaller

private theorem tailCanonical {digits : DigitStream} (canonical : CanonicalDecimal digits) :
    CanonicalDecimal (fun i => digits (i + 1)) := by
  intro start
  simpa only [Nat.add_assoc] using canonical (start + 1)

private theorem decimalHead (digits : DigitStream) :
    10 * ofDigits digits = ((digits 0).val : ℝ) + ofDigits (fun i => digits (i + 1)) := by
  have split := ofDigits_eq_sum_add_ofDigits digits 1
  norm_num [ofDigitsTerm] at split
  linarith

private theorem decimalHeadsEqual {first second : DigitStream} (firstOK : CanonicalDecimal first)
    (secondOK : CanonicalDecimal second) (sameValue : ofDigits first = ofDigits second) :
    first 0 = second 0 := by
  have both := (decimalHead first).symm.trans
    ((congrArg (fun value : ℝ => 10 * value) sameValue).trans (decimalHead second))
  have leftBound := tailBelowOne (tailCanonical firstOK)
  have rightBound := tailBelowOne (tailCanonical secondOK)
  have leftNonneg := ofDigits_nonneg (fun i => first (i + 1))
  have rightNonneg := ofDigits_nonneg (fun i => second (i + 1))
  apply Fin.ext
  rcases lt_trichotomy (first 0).val (second 0).val with smaller | equal | larger
  · have step : ((first 0).val : ℝ) + 1 ≤ (second 0).val := by
      exact_mod_cast Nat.succ_le_of_lt smaller
    linarith
  · exact equal
  · have step : ((second 0).val : ℝ) + 1 ≤ (first 0).val := by
      exact_mod_cast Nat.succ_le_of_lt larger
    linarith

private theorem sameDecimal {first second : DigitStream} (firstOK : CanonicalDecimal first)
    (secondOK : CanonicalDecimal second) (sameValue : ofDigits first = ofDigits second) :
    first = second := by
  funext position
  induction position generalizing first second with
  | zero => exact decimalHeadsEqual firstOK secondOK sameValue
  | succ index inductionHypothesis =>
    apply inductionHypothesis (tailCanonical firstOK) (tailCanonical secondOK)
    have split := decimalHead first
    rw [decimalHeadsEqual firstOK secondOK sameValue, sameValue] at split
    linarith [decimalHead second]

private theorem canonicalOfReal {x : ℝ} (inUnit : x ∈ Ico (0 : ℝ) 1) :
    CanonicalDecimal (Real.digits x 10) := by
  intro start
  by_contra! allNine
  have constant : (fun i => Real.digits x 10 (i + start)) = (fun _ => Fin.last 9) := by
    funext i
    apply Fin.ext
    exact le_antisymm (Nat.le_of_lt_succ (Real.digits x 10 (i + start)).isLt) (allNine i)
  have split := ofDigits_eq_sum_add_ofDigits (Real.digits x 10) start
  rw [ofDigits_digits (by decide : 1 < 10) inUnit, constant, ofDigits_const_last_eq_one] at split
  have scaled := congrArg (fun y : ℝ => (↑(10 : ℕ) : ℝ) ^ start * y) split
  dsimp only at scaled
  rw [mul_add, ofDigits_digits_sum_eq inUnit, mul_one, mul_inv_cancel₀ (by positivity)] at scaled
  exact (Nat.lt_floor_add_one _).ne scaled

def interleaveDigits (pair : DigitStream × DigitStream) : DigitStream :=
  fun i => if i % 2 = 0 then pair.1 (i / 2) else pair.2 (i / 2)

private theorem evenDigit (pair : DigitStream × DigitStream) (i : ℕ) :
    interleaveDigits pair (2 * i) = pair.1 i := by
  simp [interleaveDigits]

private theorem oddDigit (pair : DigitStream × DigitStream) (i : ℕ) :
    interleaveDigits pair (2 * i + 1) = pair.2 i := by
  unfold interleaveDigits
  rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

private theorem interleaveCanonical (pair : DigitStream × DigitStream)
    (leftOK : CanonicalDecimal pair.1) : CanonicalDecimal (interleaveDigits pair) := by
  intro start
  obtain ⟨offset, smaller⟩ := leftOK start
  refine ⟨2 * offset + start, ?_⟩
  rw [show 2 * offset + start + start = 2 * (offset + start) by omega, evenDigit]
  exact smaller

abbrev DecimalInterval := Ico (0 : ℝ) 1

private def decimalPair (point : DecimalInterval × DecimalInterval) : DigitStream × DigitStream :=
  (Real.digits point.1.val 10, Real.digits point.2.val 10)

def fractionalShuffle (point : DecimalInterval × DecimalInterval) : DecimalInterval :=
  ⟨ofDigits (interleaveDigits (decimalPair point)), ofDigits_nonneg _,
    tailBelowOne (interleaveCanonical (decimalPair point) (canonicalOfReal point.1.property))⟩

private theorem fractionalShuffleInjective : Injective fractionalShuffle := by
  intro first second same
  have streams : interleaveDigits (decimalPair first) = interleaveDigits (decimalPair second) :=
    sameDecimal (interleaveCanonical (decimalPair first) (canonicalOfReal first.1.property))
      (interleaveCanonical (decimalPair second) (canonicalOfReal second.1.property))
      (congrArg Subtype.val same)
  have digitsEqual : decimalPair first = decimalPair second := by
    apply Prod.ext
    · funext i
      simpa only [evenDigit] using congrFun streams (2 * i)
    · funext i
      simpa only [oddDigit] using congrFun streams (2 * i + 1)
  apply Prod.ext
  · apply Subtype.ext
    rw [← ofDigits_digits (by decide : 1 < 10) first.1.property,
      ← ofDigits_digits (by decide : 1 < 10) second.1.property]
    exact congrArg (fun pair => ofDigits pair.1) digitsEqual
  · apply Subtype.ext
    rw [← ofDigits_digits (by decide : 1 < 10) first.2.property,
      ← ofDigits_digits (by decide : 1 < 10) second.2.property]
    exact congrArg (fun pair => ofDigits pair.2) digitsEqual

private theorem fractionalShuffleNotOnto : ¬Surjective fractionalShuffle := by
  let missing : DigitStream × DigitStream := (fun _ => 0, fun _ => Fin.last 9)
  have allowed : CanonicalDecimal (interleaveDigits missing) :=
    interleaveCanonical missing (fun _ => ⟨0, by simp [missing]⟩)
  intro onto
  obtain ⟨point, equal⟩ := onto
    ⟨ofDigits (interleaveDigits missing), ofDigits_nonneg _, tailBelowOne allowed⟩
  have streams : interleaveDigits (decimalPair point) = interleaveDigits missing :=
    sameDecimal (interleaveCanonical (decimalPair point) (canonicalOfReal point.1.property)) allowed
      (congrArg Subtype.val equal)
  obtain ⟨offset, smaller⟩ := canonicalOfReal point.2.property 0
  have digitEq := congrFun streams (2 * (offset + 0) + 1)
  rw [oddDigit, oddDigit] at digitEq
  change Real.digits point.2.val 10 (offset + 0) = Fin.last 9 at digitEq
  rw [digitEq] at smaller
  exact (lt_irrefl (9 : ℕ)) smaller

-- Transport the digit construction rather than discarding signs or integer parts.
def fractionalCoordinates : ℝ ≃ DecimalInterval :=
  Classical.choice (Cardinal.eq.mp
    (Cardinal.mk_real.trans (Cardinal.mk_Ico_real (zero_lt_one : (0 : ℝ) < 1)).symm))

def decimalShuffle : ℝ × ℝ → ℝ :=
  fractionalCoordinates.symm ∘ fractionalShuffle ∘
    fractionalCoordinates.prodCongr fractionalCoordinates

theorem problem_1_2_101_hint_injective : Injective decimalShuffle :=
  fractionalCoordinates.symm.injective.comp
    (fractionalShuffleInjective.comp (fractionalCoordinates.prodCongr fractionalCoordinates).injective)
abbrev DecimalShuffleInjective := problem_1_2_101_hint_injective

theorem problem_1_2_101_hint_onto : ¬Surjective decimalShuffle := by
  intro onto
  apply fractionalShuffleNotOnto
  intro output
  obtain ⟨point, equal⟩ := onto (fractionalCoordinates.symm output)
  exact ⟨(fractionalCoordinates.prodCongr fractionalCoordinates) point,
    fractionalCoordinates.symm.injective equal⟩
abbrev DecimalShuffleNotOnto := problem_1_2_101_hint_onto

end Wilansky.TopologyForAnalysis.Chapter01
