import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformations
import Mathlib.LinearAlgebra.Pi

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [Field K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [AddCommGroup Y] [Module K Y]

-- PDF 67:32–68:7. In coordinate j only the j-th summand contributes.
theorem formula_10_20 (x : ∀ i, X i) :
    x = ∑ i, Pi.single i (x i) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact (Pi.single_eq_same j (x j)).symm
  · intro i _ different
    exact Pi.single_eq_of_ne different.symm _
  · intro missing
    exact (missing (Finset.mem_univ j)).elim

-- PDF 68:8–12. Restrict A to axis i by putting zeros in every
-- other slot. This is linear as a composition of two linear maps.
def formula_10_21 (A : (∀ i, X i) →ₗ[K] Y) (i : Fin m) : X i →ₗ[K] Y :=
  A.comp (LinearMap.single K X i)

-- PDF 68:13–14. Apply A to the coordinate decomposition (10.20).
theorem formula_10_22 (A : (∀ i, X i) →ₗ[K] Y) (x : ∀ i, X i) :
    A x = ∑ i, formula_10_21 A i (x i) := by
  calc
    A x = A (∑ i, Pi.single i (x i)) := congrArg A (formula_10_20 x)
    _ = ∑ i, A (Pi.single i (x i)) := map_sum A _ _
    _ = ∑ i, formula_10_21 A i (x i) := rfl

-- PDF 68:15–17. Conversely, any family of linear maps gives
-- a linear transformation by this formula.
theorem example_10_2_9 (K : Type*) [Field K] [∀ i, Module K (X i)] [Module K Y]
    (A : (∀ i, X i) → Y) :
    definition_10_2_1 K A ↔
      ∃ components : ∀ i, X i →ₗ[K] Y, ∀ x, A x = ∑ i, components i (x i) := by
  constructor
  · intro linear
    exact ⟨formula_10_21 linear.toLinearMap, formula_10_22 linear.toLinearMap⟩
  rintro ⟨components, expansion⟩
  constructor
  · intro x y
    rw [expansion, expansion x, expansion y]
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  intro c x
  rw [expansion, expansion x, Finset.smul_sum]
  simp only [Pi.smul_apply, map_smul]

abbrev DecomposeIntoAxes := @formula_10_20
abbrev RestrictToAxis := @formula_10_21
abbrev SumOfAxisRestrictions := @formula_10_22
abbrev LinearMapsFromProducts := @example_10_2_9

end Zorich.MathematicalAnalysis2.Chapter10
