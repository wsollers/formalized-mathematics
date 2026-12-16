import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Spaces
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Operators
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Submodule
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]

theorem exercise_9_1 (s : Set X) :
    (span ℝ s : Set X).Nonempty ∧
    (∀ x ∈ span ℝ s, ∀ y ∈ span ℝ s, x + y ∈ span ℝ s) ∧
    (∀ c : ℝ, ∀ x ∈ span ℝ s, c • x ∈ span ℝ s) :=
  (definition_9_1 _).mpr ⟨span ℝ s, rfl⟩
noncomputable abbrev SpanClosure := @exercise_9_1

theorem exercise_9_2 (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) :
    ∃ C : X →ₗ[ℝ] Z, ⇑C = B ∘ A := ⟨B.comp A, rfl⟩
noncomputable abbrev CompositionAndInverse := @exercise_9_2

theorem exercise_9_2_inverse (A : X →ₗ[ℝ] X) (h : Function.Bijective A) :
    ∃ B : X →ₗ[ℝ] X, Function.LeftInverse B A ∧ Function.RightInverse B A ∧
      Function.Bijective B := by
  obtain ⟨B, l, r⟩ := definition_9_4_inverse A h
  exact ⟨B, l, r, r.injective, l.surjective⟩
noncomputable abbrev InverseBijective := @exercise_9_2_inverse

theorem exercise_9_3 (A : X →ₗ[ℝ] Y) (h : ∀ x, A x = 0 → x = 0) :
    Function.Injective A := fun x y e => sub_eq_zero.mp (h _ (by rw [map_sub, e, sub_self]))
noncomputable abbrev TrivialKernel := @exercise_9_3

theorem exercise_9_4 (A : X →ₗ[ℝ] Y) :
    (∃ U : Submodule ℝ X, (U : Set X) = {x | A x = 0}) ∧
    (∃ V : Submodule ℝ Y, (V : Set Y) = Set.range A) :=
  ⟨⟨LinearMap.ker A, rfl⟩, ⟨LinearMap.range A, rfl⟩⟩
noncomputable abbrev KernelRangeSpaces := @exercise_9_4

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

open InnerProductSpace
open scoped RealInnerProductSpace

theorem exercise_9_5 (A : E n →L[ℝ] ℝ) :
    ∃! y : E n, ∀ x, A x = ⟪x, y⟫ := by
  let e := toDual ℝ (E n)
  refine ⟨e.symm A, fun x => ?_, fun y h => ?_⟩
  · rw [real_inner_comm]
    exact (DFunLike.congr_fun (e.apply_symm_apply A) x).symm
  · apply e.injective
    rw [e.apply_symm_apply]
    ext x
    rw [h, real_inner_comm]
    rfl
noncomputable abbrev FunctionalVector := @exercise_9_5

theorem exercise_9_5_norm (A : E n →L[ℝ] ℝ) (y : E n) (h : ∀ x, A x = ⟪x, y⟫) :
    ‖A‖ = ‖y‖ := by
  have he : A = toDual ℝ (E n) y := by
    ext x
    rw [h, real_inner_comm]
    rfl
  rw [he, LinearIsometryEquiv.norm_map]
noncomputable abbrev FunctionalVectorNorm := @exercise_9_5_norm

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
