import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferentialSymmetry
import Zorich.MathematicalAnalysis2.Chapter10.CompactImplicitDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set DifferentialTarget

universe u
variable {K : Type*} [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- Transfer the second differential to the nested operators of §10.5.
-- Only the first derivative is required on a neighborhood of x.
theorem secondDerivativeSwap {f : X → Y} {x : X}
    (first : ∀ᶠ t in 𝓝 x, DifferentiableAt K f t)
    (second : DifferentiableAt K (fderiv K f) x) (h₁ h₂ : X) :
    fderiv K (fderiv K f) x h₁ h₂ = fderiv K (fderiv K f) x h₂ h₁ := by
  let package : (X →L[K] Y) →L[K] continuousLinearSubspace K X Y :=
    let linear : (X →L[K] Y) →ₗ[K] continuousLinearSubspace K X Y :=
      ⟨⟨textbookOperator, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    linear.mkContinuous 1 (fun A => by rw [one_mul]; exact (textbookOperatorNorm A).le)
  let d := definition_10_5_1 K univ f 1
  have near : ∀ᶠ t in 𝓝 x, t ∈ d.domain ∧ package (fderiv K f t) = d.representative t := by
    filter_upwards [first] with t tangent
    have expansion : definition_10_3_2 univ f t (textbookOperator (fderiv K f t)) :=
      ⟨by simp, fun h => f (t+h) - f t - fderiv K f t h,
        fun _ _ => (add_sub_cancel _ _).symm,
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent.hasFDerivAt).mono nhdsWithin_le_nhds⟩
    have member : t ∈ d.domain := ⟨expansion.1, _, expansion.2⟩
    exact ⟨member, (formula_10_60 K univ f 0 member).2 _ expansion⟩
  let H := package.comp (fderiv K (fderiv K f) x)
  have tangent : HasFDerivAt d.representative H x :=
    (package.hasFDerivAt.comp x second.hasFDerivAt).congr_of_eventuallyEq
      (near.mono fun _ member => member.2.symm)
  have expansion : definition_10_3_2 d.domain d.representative x (textbookOperator H) :=
    ⟨mem_interior_iff_mem_nhds.mpr (near.mono fun _ member => member.1),
      fun h => d.representative (x+h) - d.representative x -
        (show (derivativeRange K X Y 1).carrier from H h),
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent).mono nhdsWithin_le_nhds⟩
  have twice : x ∈ (definition_10_5_1 K univ f 2).domain :=
    ⟨expansion.1, _, expansion.2⟩
  have swap := secondOperatorSwap K twice h₁ h₂
  dsimp only at swap
  rw [← (formula_10_60 K univ f 1 twice).2 _ expansion] at swap
  exact swap

-- PDF 122:3–6. The mixed term in the corrected (10.102)
-- makes this expression the actual second differential.
theorem exercise_10_7_3_a_corrected [CompleteSpace Y]
    {f : X → Y} {x : X} {D : X × Y → (X × Y) →L[K] Z}
    (first : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t)
    (second : DifferentiableAt K D (x,f x))
    (regular : secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z) :
    let A := D (x,f x)
    let B := operatorInverse (secondPartialOperator A)
    let L := fderiv K f x
    let H := fderiv K D (x,f x)
    let xx := firstPartialOperator (variationOfFirstPartial H)
    let xy := secondPartialOperator (variationOfFirstPartial H)
    let yx := firstPartialOperator (variationOfSecondPartial H)
    let yy := secondPartialOperator (variationOfSecondPartial H)
    let form := fun h₁ h₂ : X => B ((yx + yy.comp L) h₂ (B (firstPartialOperator A h₁)) -
      (xx + xy.comp L).flip h₁ h₂)
    ∀ h₁ h₂, form h₁ h₂ = form h₂ h₁ := by
  intro A B L H xx xy yx yy form h₁ h₂
  have twice := (p118_l37_corrected first second regular).1
  have swap := secondDerivativeSwap (first.mono fun _ d => d.differentiableAt) twice h₂ h₁
  have compact := formula_10_102_corrected first second regular
  exact (compact h₁ h₂).symm.trans (swap.trans (compact h₂ h₁))

abbrev CorrectedImplicitFormIsSymmetric := @exercise_10_7_3_a_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
