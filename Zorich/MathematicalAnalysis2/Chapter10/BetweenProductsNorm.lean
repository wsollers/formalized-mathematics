import Zorich.MathematicalAnalysis2.Chapter10.MapsBetweenProducts
import Zorich.MathematicalAnalysis2.Chapter10.IntoProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {m n : ℕ} {X : Fin m → Type*} {Y : Fin n → Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace K (X j)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace K (Y i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

-- In (10.23), i is the output row and j the input column.
def blockEntry (A : PiLp p X →ₗ[K] PiLp q Y) (i : Fin n) (j : Fin m) : X j →ₗ[K] Y i :=
  axisRestriction (productComponent A i) j

-- PDF 72:34–39 reverses the two upper limits. With one input and
-- two outputs the printed sum asks for the nonexistent second column.
theorem example_10_2_11_prime_obstruction :
    ∃ j : Fin 2, ¬ ∃ column : Fin 1, column.val = j.val := by
  refine ⟨1, ?_⟩
  rintro ⟨column, same⟩
  exact (Nat.ne_of_lt column.isLt) same

-- First apply Example 10′ to the output rows and then Example 9′
-- to the restrictions of each row to the input axes.
theorem example_10_2_11_prime_corrected (A : PiLp p X →ₗ[K] PiLp q Y) :
    (∀ i j, linearTransformationNorm (blockEntry A i j) ≤ linearTransformationNorm A) ∧
    linearTransformationNorm A ≤ ∑ i, ∑ j, linearTransformationNorm (blockEntry A i j) := by
  obtain ⟨rowBound, sumRows⟩ := example_10_2_10_prime A
  have entries (i : Fin n) := example_10_2_9_prime (productComponent A i)
  constructor
  · exact fun i j => ((entries i).2 j).trans (rowBound i)
  exact sumRows.trans (Finset.sum_le_sum fun i _ => (entries i).1)

-- When the two sizes agree, both printed limits apply literally.
theorem squareBlockNormBounds {Z : Fin m → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace K (Z i)]
    (A : PiLp p X →ₗ[K] PiLp q Z) :
    (∀ i j : Fin m, linearTransformationNorm (blockEntry A i j) ≤ linearTransformationNorm A) ∧
    linearTransformationNorm A ≤ ∑ i : Fin m, ∑ j : Fin m,
      linearTransformationNorm (blockEntry A i j) :=
  example_10_2_11_prime_corrected A

abbrev NonexistentSecondColumn := example_10_2_11_prime_obstruction
abbrev NormOfMapBetweenProducts := @example_10_2_11_prime_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
