import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace Zorich.MathematicalAnalysis2.Chapter11
noncomputable section

-- PDF 124:6–10. Keep the two opposite corners as data. The weak
-- inequalities permit intervals with some zero side lengths.
structure CoordinateInterval (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  ordered : ∀ i, lower i ≤ upper i

variable {n : ℕ}

def definition_11_1_1 (I : CoordinateInterval n) : Set (Fin n → ℝ) :=
  {x | ∀ i, I.lower i ≤ x i ∧ x i ≤ I.upper i}

abbrev CoordinateInterval.points := @definition_11_1_1

-- PDF 124:11–15. This product is denoted by |I|, v(I), or μ(I).
def definition_11_1_2 (I : CoordinateInterval n) : ℝ :=
  ∏ i, (I.upper i - I.lower i)

abbrev CoordinateInterval.volume := @definition_11_1_2

def CoordinateInterval.dilate (I : CoordinateInterval n) (t : ℝ) (nonnegative : 0 ≤ t) :
    CoordinateInterval n where
  lower i := t * I.lower i
  upper i := t * I.upper i
  ordered i := mul_le_mul_of_nonneg_left (I.ordered i) nonnegative

-- PDF 124:16–17. Each of the n lengths contributes one factor t.
theorem lemma_11_1_1_a (I : CoordinateInterval n) (t : ℝ) (nonnegative : 0 ≤ t) :
    (I.dilate t nonnegative).volume = t ^ n * I.volume := by
  change (∏ i, (t * I.upper i - t * I.lower i)) = t ^ n * ∏ i, (I.upper i - I.lower i)
  simp only [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

abbrev HomogeneityOfIntervalVolume := @lemma_11_1_1_a

end
end Zorich.MathematicalAnalysis2.Chapter11
