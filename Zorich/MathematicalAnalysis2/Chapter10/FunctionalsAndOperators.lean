import Zorich.MathematicalAnalysis2.Chapter10.MultilinearTransformations

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [Field K]

-- PDF 66:33–36. Taking the scalar field itself as target gives
-- the linear and multilinear functionals (in particular for ℝ and ℂ).
abbrev linearFunctionals (X : Type*) [AddCommGroup X] [Module K X] :=
  X →ₗ[K] K

abbrev multilinearFunctionals {n : ℕ} (V : Fin n → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] :=
  multilinearTransformations K V K

-- A linear transformation becomes an operator when its target
-- is the original space.
abbrev linearTransformations (X Y : Type*) [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] :=
  X →ₗ[K] Y

abbrev linearOperators (X : Type*) [AddCommGroup X] [Module K X] :=
  linearTransformations K X X

variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

-- In each case Definitions 1 and 2 give precisely the required
-- conditions on the original function, without any continuity hypothesis.
theorem p066_l33 (f : X → K) (g : (∀ i, V i) → K) (A : X → Y) (T : X → X) :
    (definition_10_2_1 K f ↔ ∃! L : linearFunctionals K X, (L : X → K) = f) ∧
    (definition_10_2_2 K g ↔
      ∃! L : multilinearFunctionals K V, (L : (∀ i, V i) → K) = g) ∧
    (definition_10_2_1 K A ↔ ∃! L : linearTransformations K X Y, (L : X → Y) = A) ∧
    (definition_10_2_1 K T ↔ ∃! L : linearOperators K X, (L : X → X) = T) :=
  ⟨linearTransformation_iff_unique_map, multilinearTransformation_iff_unique_map,
    linearTransformation_iff_unique_map, linearTransformation_iff_unique_map⟩

abbrev FunctionalsAndOperators := @p066_l33

end Zorich.MathematicalAnalysis2.Chapter10
