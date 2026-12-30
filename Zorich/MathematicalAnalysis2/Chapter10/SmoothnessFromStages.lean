import Zorich.MathematicalAnalysis2.Chapter10.SmoothOperatorInverse
import Zorich.MathematicalAnalysis2.Chapter10.HigherDerivativeClasses

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set DifferentialTarget Topology Filter

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y}

-- Transport an operator to the bundled space without changing
-- its values or its norm (§10.2). This reverses the packaging
-- used when verifying the smoothness of inversion.
private def bundleDifferential :
    continuousLinearSubspace K X Y →L[K] (X →L[K] Y) :=
  let linear : continuousLinearSubspace K X Y →ₗ[K] (X →L[K] Y) :=
    ⟨⟨fun A => ⟨A.val, A.property⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  linear.mkContinuous 1 (fun A => by
    rw [one_mul]
    exact (textbookOperatorNorm (linear A)).symm.le)

theorem operatorDerivativeOfExpansion {x : X} {A : X →L[K] Y}
    (tangent : definition_10_3_2 U f x (textbookOperator A)) :
    HasFDerivAt f A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨inside, R, expansion⟩ := tangent
  apply (remainderLittleONhds inside expansion).congr' _ EventuallyEq.rfl
  have shift : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id).const_add x
  filter_upwards [shift (mem_interior_iff_mem_nhds.mp inside)] with h member
  rw [expansion.1 h member]
  exact (add_sub_cancel_left (A h) (R h)).symm

-- Recursively identify the representatives of the textbook
-- differentials with the corresponding operator derivatives on U.
theorem smoothOfStages (domain : IsOpen U) (n : ℕ)
    (stages : continuousStages K U n f) : ContDiffOn K n f U := by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact stages.continuous
  | succ n previous =>
    rw [continuousStages] at stages
    obtain ⟨D, differential, higher⟩ := stages
    have derivative (x : X) (member : x ∈ U) : HasFDerivAt f (bundleDifferential (D x)) x :=
      operatorDerivativeOfExpansion (differential x member)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen domain]
    refine ⟨fun x hx => (derivative x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have smooth : ContDiffOn K n (bundleDifferential ∘ D) U :=
      bundleDifferential.contDiff.comp_contDiffOn (previous higher)
    exact smooth.congr (fun x hx => (derivative x hx).fderiv)

end
end Zorich.MathematicalAnalysis2.Chapter10
