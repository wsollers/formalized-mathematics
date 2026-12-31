import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- PDF 122:46–50. Define the functional on the range first.
-- Changing the representative changes its value by B(x − x′),
-- which vanishes by the inclusion of the kernels.
theorem exercise_10_7_6_a_algebraic (A : X →ₗ[ℝ] Y) (B : X →ₗ[ℝ] ℝ)
    (inclusion : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ L : Y →ₗ[ℝ] ℝ, B = L.comp A := by
  have independent (x z : X) (same : A x = A z) : B x = B z := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact inclusion (show x - z ∈ LinearMap.ker A from
      LinearMap.mem_ker.mpr (by rw [map_sub, same, sub_self]))
  let R := LinearMap.range A
  have preimage (y : R) : ∃ x, A x = y.val := y.property
  choose representative image using preimage
  let onRange : R →ₗ[ℝ] ℝ :=
    { toFun := fun y => B (representative y)
      map_add' := by
        intro u v
        rw [← map_add]
        apply independent
        rw [map_add, image, image, image]
        rfl
      map_smul' := by
        intro c y
        change B (representative (c • y)) = c • B (representative y)
        rw [← map_smul]
        apply independent
        rw [map_smul, image, image]
        rfl }
  obtain ⟨L, extendsRange⟩ := onRange.exists_extend
  refine ⟨L, LinearMap.ext fun x => ?_⟩
  let y : R := ⟨A x, x, rfl⟩
  have same : L (A x) = onRange y := DFunLike.congr_fun extendsRange y
  exact (independent _ _ (image y)).symm.trans same.symm

-- PDF 122:46–50. If the target of A is finite dimensional,
-- the algebraic extension is continuous by §10.2 Problem 1(a).
theorem exercise_10_7_6_a_corrected [FiniteDimensional ℝ Y]
    (A : X →L[ℝ] Y) (B : X →L[ℝ] ℝ)
    (inclusion : LinearMap.ker A.toLinearMap ≤ LinearMap.ker B.toLinearMap) :
    ∃ L : Y →L[ℝ] ℝ, B = L.comp A := by
  obtain ⟨L, factor⟩ := exercise_10_7_6_a_algebraic _ _ inclusion
  have linear : definition_10_2_1 ℝ L := ⟨map_add L, map_smul L⟩
  exact ⟨⟨L,exercise_10_2_1_a linear⟩, ContinuousLinearMap.ext fun x =>
    DFunLike.congr_fun factor x⟩

-- A continuous linear right inverse also suffices in any dimension.
-- Here x − S(Ax) belongs to the kernel, so one may take L = B ∘ S.
theorem factorThroughSplitSurjection (A : X →L[ℝ] Y) (B : X →L[ℝ] ℝ)
    (inclusion : LinearMap.ker A.toLinearMap ≤ LinearMap.ker B.toLinearMap)
    (S : Y →L[ℝ] X) (right : Function.RightInverse S A) :
    ∃ L : Y →L[ℝ] ℝ, B = L.comp A := by
  refine ⟨B.comp S, ContinuousLinearMap.ext fun x => ?_⟩
  have member : x - S (A x) ∈ LinearMap.ker A.toLinearMap := by
    change A (x - S (A x)) = 0
    rw [map_sub, right (A x), sub_self]
  have zero : B (x - S (A x)) = 0 := inclusion member
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

abbrev AlgebraicFactorizationByKernel := @exercise_10_7_6_a_algebraic
abbrev KernelFactorizationWithFiniteTarget := @exercise_10_7_6_a_corrected

end Zorich.MathematicalAnalysis2.Chapter10
