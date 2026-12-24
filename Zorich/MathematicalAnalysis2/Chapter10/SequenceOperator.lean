import Zorich.MathematicalAnalysis2.Chapter10.VectorSpaces
import Zorich.MathematicalAnalysis2.Chapter10.FunctionalsAndOperators

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type} [Field K]

-- PDF 66:38–43. Coordinate i in Lean is position i + 1 in the book.
-- Multiplication by its position preserves the original zero tail.
def weightByPosition (x : FiniteSequenceSubspace K) : FiniteSequenceSubspace K := by
  refine ⟨fun i => ((i + 1 : ℕ) : K) * x.val i, ?_⟩
  obtain ⟨N,tail⟩ := (p058_l27 K x.val).mp x.property
  refine (p058_l27 K _).mpr ⟨N, fun i large => ?_⟩
  simp only [tail i large, mul_zero]

-- The two conditions of Definition 1 can now be checked entry by entry.
theorem example_10_2_1 (K : Type) [Field K] :
    definition_10_2_1 K (weightByPosition (K := K)) ∧
    ∀ (x : FiniteSequenceSubspace K) (i : ℕ),
      (weightByPosition x).val i = ((i + 1 : ℕ) : K) * x.val i := by
  refine ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro x y
    apply Subtype.ext
    funext i
    exact mul_add ((i + 1 : ℕ) : K) (x.val i) (y.val i)
  intro c x
  apply Subtype.ext
  funext i
  exact mul_left_comm ((i + 1 : ℕ) : K) c (x.val i)

abbrev PositionWeightedSequenceOperator := @example_10_2_1

end Zorich.MathematicalAnalysis2.Chapter10
