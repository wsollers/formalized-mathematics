import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Real n-tuples, with the Euclidean metric used in Example A.1.4. -/
abbrev p232_l27 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RealCoordinates := p232_l27 -- 232:27-30

/-- The double sum in Lebl's proof on p. 233. Each square is
nonnegative and expanding gives twice the required difference. -/
theorem p233_l03 {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ ∑ j, ∑ k, (x j*y k - x k*y j)^2 ∧
    (∑ j, ∑ k, (x j*y k - x k*y j)^2) =
      2 * ((∑ j, x j^2) * (∑ k, y k^2) - (∑ j, x j*y j)^2) := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ j, ∑ k, (x j^2*y k^2 + y j^2*x k^2 - 2*((x j*y j)*(x k*y k))) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
abbrev DoubleSumOfSquaredMinors := @p233_l03 -- 233:3-80

/-- Lemma A.1.3. Divide the double sum identity by the positive
factor two. No division by the length of either vector is needed. -/
theorem lemma_A_1_3 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ j, x j * y j) ^ 2 ≤ (∑ j, x j ^ 2) * (∑ k, y k ^ 2) := by
  obtain ⟨nonnegative, expansion⟩ := p233_l03 x y
  rw [expansion] at nonnegative
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonnegative zero_lt_two)
abbrev FiniteCauchySchwarz := @lemma_A_1_3 -- 232:31-233:81

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
