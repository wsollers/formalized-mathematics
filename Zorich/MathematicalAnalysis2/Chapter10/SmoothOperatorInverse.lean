import Zorich.MathematicalAnalysis2.Chapter10.InverseFiniteExpansion
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentialsByOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set DifferentialTarget Asymptotics

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- Express the continuous linear derivatives in §10.2 notation.
private def repackageDerivative :
    (X →L[K] Y) →L[K] continuousLinearSubspace K X Y :=
  let linear : (X →L[K] Y) →ₗ[K] continuousLinearSubspace K X Y :=
    ⟨⟨textbookOperator, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  linear.mkContinuous 1 (fun L => by rw [one_mul]; exact (textbookOperatorNorm L).le)

private theorem stagesOfSmooth {U : Set X} {f : X → Y} (domain : IsOpen U)
    (n : ℕ) (regular : ContDiffOn K n f U) : continuousStages K U n f := by
  induction n generalizing Y with
  | zero => rw [continuousStages]; exact regular.continuousOn
  | succ n previous =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen domain] at regular
    rw [continuousStages]
    refine ⟨repackageDerivative ∘ fderiv K f, ?_,
      previous (repackageDerivative.contDiff.comp_contDiffOn regular.2.2)⟩
    intro x member
    have d := (regular.1 x member).differentiableAt (domain.mem_nhds member)
    exact ⟨domain.interior_eq.symm ▸ member, fun h => f (x + h) - f x - fderiv K f x h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp d.hasFDerivAt).mono nhdsWithin_le_nhds⟩

-- The linear term is −BhB, as in (10.33).
private theorem inverseFirstDerivative (inside : A ∈ interior (invertibleOperators K X Y)) :
    HasFDerivAt operatorInverse (inverseLinearPart (operatorInverse A)) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have first := finiteInverseExpansion inside 1
  simp only [pow_one] at first
  apply isLittleO_norm_right.mp
  apply first.congr' _ EventuallyEq.rfl
  filter_upwards with h
  rw [Finset.sum_range_succ, Finset.sum_range_one, ← sub_sub]
  simp only [inverseSeriesTerm, pow_zero, pow_one]
  rfl

-- If inversion is Cⁿ, then the two occurrences of B in h ↦ −BhB
-- depend Cⁿ on A. Composition is continuous bilinear, giving Cⁿ⁺¹.
theorem inverseContinuousOrder {U : Set (X →L[K] Y)} (domain : IsOpen U)
    (subset : U ⊆ invertibleOperators K X Y) (n : ℕ) :
    continuousOrder K U operatorInverse n := by
  have first (C : X →L[K] Y) (point : C ∈ U) :
      HasFDerivAt operatorInverse (inverseLinearPart (operatorInverse C)) C :=
    inverseFirstDerivative (interior_mono subset (domain.interior_eq.symm ▸ point))
  apply (continuousOrder_iff_stages domain n).mpr
  apply stagesOfSmooth domain
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun C point => (first C point).continuousAt.continuousWithinAt
  | succ n previous =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen domain]
    refine ⟨fun C point => (first C point).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have left : ContDiffOn K n
        (fun C => (ContinuousLinearMap.compL K Y X X).flip (operatorInverse C)) U :=
      contDiffOn_const.clm_apply previous
    have right : ContDiffOn K n
        (fun C => ContinuousLinearMap.compL K X Y X (operatorInverse C)) U :=
      contDiffOn_const.clm_apply previous
    apply (left.clm_comp right).neg.congr
    exact fun C point => (first C point).fderiv

end
end Zorich.MathematicalAnalysis2.Chapter10
