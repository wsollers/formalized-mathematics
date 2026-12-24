import Zorich.MathematicalAnalysis2.Chapter10.MapsFromProducts
import Zorich.MathematicalAnalysis2.Chapter10.MapsIntoProducts

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [Field K] {m n : ℕ} {X : Fin m → Type*} {Y : Fin n → Type*}
  [∀ j, AddCommGroup (X j)] [∀ j, Module K (X j)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

-- PDF 68:33–44. Entry (i,j) maps the j-th factor of the domain
-- into the i-th factor of the target. Sum along row i in that target.
def formula_10_23 (entries : ∀ i j, X j →ₗ[K] Y i) (x : ∀ j, X j) (i : Fin n) : Y i :=
  ∑ j, entries i j (x j)

-- PDF 68:28–44. Example 10 gives the output rows. For each row
-- take its restrictions to the input axes as in Example 9.
theorem example_10_2_11 (K : Type*) [Field K]
    [∀ j, Module K (X j)] [∀ i, Module K (Y i)]
    (A : (∀ j, X j) → (∀ i, Y i)) :
    definition_10_2_1 K A ↔
      ∃ entries : ∀ i j, X j →ₗ[K] Y i, ∀ x, A x = formula_10_23 entries x := by
  constructor
  · intro linear
    obtain ⟨rows, expansion⟩ := (example_10_2_10 K A).mp linear
    refine ⟨fun i => formula_10_21 (rows i), ?_⟩
    intro x
    rw [expansion x]
    exact funext fun i => formula_10_22 (rows i) x
  -- Conversely the sum in each row is linear, hence so is the tuple.
  rintro ⟨entries, expansion⟩
  have rowLinear (i : Fin n) :
      definition_10_2_1 K (fun x => formula_10_23 entries x i) :=
    (example_10_2_9 K _).mpr ⟨entries i, fun _ => rfl⟩
  apply (example_10_2_10 K A).mpr
  exact ⟨fun i => (rowLinear i).toLinearMap, expansion⟩

abbrev BlockMatrixAction := @formula_10_23
abbrev LinearMapsBetweenProducts := @example_10_2_11

end Zorich.MathematicalAnalysis2.Chapter10
