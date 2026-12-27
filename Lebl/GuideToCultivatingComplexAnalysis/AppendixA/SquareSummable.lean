import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Euclidean
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Exercise A.1.9, p. 236, lines 43–46. Index i records Lebl's
term numbered i + 1. At exponent two the norm power in the general
sequence space is exactly the square of the real term. -/
theorem p236_l43 (x : ℕ → ℝ) : Memℓp x 2 ↔ Summable (fun i => x i ^ 2) := by
  have exponent : (2 : ENNReal).toReal = 2 := by simp
  have positive : 0 < (2 : ENNReal).toReal := by
    rw [exponent]
    exact zero_lt_two
  rw [memℓp_gen_iff positive]
  simp only [exponent, Real.rpow_two, Real.norm_eq_abs, sq_abs]
abbrev SquareSumCondition := @p236_l43 -- 236:43-46

/-- Real sequences satisfying the square summability condition on
p. 236. The value at index zero is the first term. -/
abbrev SquareSummableSequences := lp (fun _ : ℕ => ℝ) 2

/-- Supplied solution of Exercise A.1.9(a). The larger absolute
value bounds both factors, so the product is controlled by the
sum of the squares. Apply Lemma A.1.3 to each pair of initial
segments and pass to the limits of their sums. -/
theorem exercise_A_1_9_a (x y : SquareSummableSequences) :
    Summable (fun i : ℕ => |x i * y i|) ∧
    (∑' i : ℕ, x i * y i) ^ 2 ≤ (∑' i : ℕ, x i ^ 2) * (∑' i : ℕ, y i ^ 2) := by
  have squaresX := (SquareSumCondition x).mp (lp.memℓp x)
  have squaresY := (SquareSumCondition y).mp (lp.memℓp y)
  have bound (i : ℕ) : |x i * y i| ≤ x i ^ 2 + y i ^ 2 := by
    rw [abs_mul]
    rcases le_total |x i| |y i| with smaller | smaller
    · calc
        |x i| * |y i| ≤ |y i| * |y i| := mul_le_mul_of_nonneg_right smaller (abs_nonneg _)
        _ = y i ^ 2 := by rw [← sq, sq_abs]
        _ ≤ x i ^ 2 + y i ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    · calc
        |x i| * |y i| ≤ |x i| * |x i| := mul_le_mul_of_nonneg_left smaller (abs_nonneg _)
        _ = x i ^ 2 := by rw [← sq, sq_abs]
        _ ≤ x i ^ 2 + y i ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have absolute : Summable (fun i : ℕ => |x i * y i|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) bound (squaresX.add squaresY)
  have products : Summable (fun i : ℕ => x i * y i) := summable_abs_iff.mp absolute
  refine ⟨absolute, ?_⟩
  apply le_of_tendsto_of_tendsto (products.tendsto_sum_tsum_nat.pow 2)
    (squaresX.tendsto_sum_tsum_nat.mul squaresY.tendsto_sum_tsum_nat)
  apply Filter.Eventually.of_forall
  intro n
  change (∑ i ∈ Finset.range n, x i * y i) ^ 2 ≤
    (∑ i ∈ Finset.range n, x i ^ 2) * (∑ i ∈ Finset.range n, y i ^ 2)
  rw [← Fin.sum_univ_eq_sum_range (fun i => x i * y i),
    ← Fin.sum_univ_eq_sum_range (fun i => x i ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun i => y i ^ 2)]
  exact FiniteCauchySchwarz (fun i : Fin n => x i.val) (fun i => y i.val)
abbrev InfiniteCauchySchwarz := @exercise_A_1_9_a -- 236:47-67

/-- Hint to Exercise A.1.9(b). The series under the square root
has a finite sum. Expand the square and use the absolute convergence
of the product series from part (a) for the cross term. -/
theorem p236_l70 (x y : SquareSummableSequences) :
    Summable (fun i : ℕ => (x i - y i) ^ 2) := by
  have squaresX := (SquareSumCondition x).mp (lp.memℓp x)
  have squaresY := (SquareSumCondition y).mp (lp.memℓp y)
  have products : Summable (fun i : ℕ => x i * y i) :=
    summable_abs_iff.mp (InfiniteCauchySchwarz x y).1
  have expanded := (squaresX.add squaresY).sub (products.mul_left 2)
  have identity (i : ℕ) : (x i - y i) ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := by
    ring
  simp only [identity]
  exact expanded
abbrev FiniteSquareDifferenceSum := @p236_l70 -- 236:70-71

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
