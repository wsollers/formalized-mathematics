import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Submodule
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]

theorem definition_9_4 (f : X → Y) :
    (∃ A : X →ₗ[ℝ] Y, ⇑A = f) ↔
      (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℝ) x, f (c • x) = c • f x) := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨map_add A, map_smul A⟩
  · rintro ⟨a, m⟩
    exact ⟨{ toFun := f, map_add' := a, map_smul' := m }, rfl⟩
noncomputable abbrev LinearTransformation := @definition_9_4

theorem definition_9_4_zero (A : X →ₗ[ℝ] Y) : A 0 = 0 := map_zero A
noncomputable abbrev LinearZero := @definition_9_4_zero

theorem definition_9_4_basis (A : X →ₗ[ℝ] Y) (b : Basis ι ℝ X) (x : X) :
    A x = ∑ i, b.repr x i • A (b i) := by
  simpa only [map_sum, map_smul] using (congrArg A (b.sum_repr x)).symm
noncomputable abbrev ActionOnBasis := @definition_9_4_basis

def definition_9_4_operator (X : Type*) [AddCommGroup X] [Module ℝ X] := X →ₗ[ℝ] X
noncomputable abbrev LinearOperator := @definition_9_4_operator

theorem definition_9_4_inverse (A : X →ₗ[ℝ] X) (h : Function.Bijective A) :
    ∃ B : X →ₗ[ℝ] X, Function.LeftInverse B A ∧ Function.RightInverse B A := by
  let e := LinearEquiv.ofBijective A h
  exact ⟨e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩
noncomputable abbrev InverseOperator := @definition_9_4_inverse

theorem theorem_9_5 [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) :
    Function.Injective A ↔ Function.Surjective A := LinearMap.injective_iff_surjective
noncomputable abbrev InjectiveIffOnto := @theorem_9_5

theorem definition_9_6 (c d : ℝ) (A B : X →ₗ[ℝ] Y) (x : X) :
    (c • A + d • B) x = c • A x + d • B x := rfl
noncomputable abbrev LinearMapSpace := @definition_9_6

theorem definition_9_6_product (B : Y →ₗ[ℝ] Z) (A : X →ₗ[ℝ] Y) (x : X) :
    B.comp A x = B (A x) := rfl
noncomputable abbrev OperatorProduct := @definition_9_6_product

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
