import Zorich.MathematicalAnalysis2.Chapter10.MovingFrame
import Zorich.MathematicalAnalysis2.Chapter10.BilinearInnerProduct
import Zorich.MathematicalAnalysis2.Chapter10.ConstantDifferential
import Zorich.MathematicalAnalysis2.Chapter10.ProductDifferential
import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}
local notation "Square" => Matrix (Fin n) (Fin n) ℝ
local notation "MatrixPair" => PiLp 2 (fun _ : Fin 2 => Square)

-- PDF 86:34–36. Matrix multiplication is linear in either factor
-- when the other is fixed, so Example 5 gives its differential.
theorem matrixMultiplicationBilinear :
    bilinearTransformation ℝ (fun v : Fin 2 → Square => v 0 * v 1) := by
  apply bilinearOfLinearSections (fun A B : Square => A * B)
  · exact fun B => ⟨fun A C => add_mul A C B, fun c A => smul_mul_assoc c A B⟩
  exact fun A => ⟨fun B C => mul_add A B C, fun c B => mul_smul_comm c A B⟩

private theorem matrixProductDifferential (x : MatrixPair) :
    ∃ d : definition_10_3_1 Set.univ (fun u : MatrixPair => u 0 * u 1) x ℝ,
      ∀ h : MatrixPair, (differentialAt d).val h = h 0 * x 1 + x 0 * h 1 := by
  let bilinear := (p066_l27 ℝ (fun v : Fin 2 → Square => v 0 * v 1)
    (fun _ : Fin 3 → Square => (0 : Square))).1.mpr matrixMultiplicationBilinear
  let product : p074_l22 ℝ (fun _ : Fin 2 => Square) Square :=
    ⟨bilinear.toMultilinearMap, (continuous_apply 0).mul (continuous_apply 1)⟩
  obtain ⟨d, formula⟩ := example_10_3_5 product x
  refine ⟨d, fun h => ?_⟩
  apply (formula h).trans
  rw [Fin.sum_univ_two]
  rfl

-- Transposition is continuous linear, so it passes through the time
-- derivative by Example 3.
theorem transposeVelocity {A : ℝ → Square} {t : ℝ}
    (d : definition_10_3_1 Set.univ A t ℝ) :
    ∃ transposed : definition_10_3_1 Set.univ (fun s => (A s).transpose) t ℝ,
      (differentialAt transposed).val 1 = ((differentialAt d).val 1).transpose := by
  let transpose : continuousLinearSubspace ℝ Square Square :=
    ⟨{ toFun := Matrix.transpose
       map_add' := Matrix.transpose_add
       map_smul' := fun c M => Matrix.transpose_smul c M },
      continuous_id.matrix_transpose⟩
  obtain ⟨transposed, linearPart⟩ := example_10_3_3 isOpen_univ d transpose
  exact ⟨transposed, congrArg (fun L : continuousLinearSubspace ℝ ℝ Square => L.val 1) linearPart⟩

-- PDF 86:36–38. Differentiate the two factors together by Example 4.
-- Their product is constant by (10.40), so its derivative vanishes.
theorem p086_l34 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ) :
    frameVelocity d * (frameMatrix motion t).transpose +
      frameMatrix motion t * (frameVelocity d).transpose = 0 := by
  let pair := fun s => WithLp.toLp 2 ![frameMatrix motion s, (frameMatrix motion s).transpose]
  obtain ⟨transposed, velocity⟩ := transposeVelocity d
  have components : ∀ i, definition_10_3_1 Set.univ (fun s => pair s i) t ℝ := by
    intro i
    fin_cases i
    · exact d
    exact transposed
  have tupleRule := example_10_3_4 isOpen_univ (Set.mem_univ t) pair ℝ
  have first := tupleRule.1.mpr components
  have coordinates := tupleRule.2 first components
  obtain ⟨second, productRule⟩ := matrixProductDifferential (pair t)
  let multiply := fun u : PiLp 2 (fun _ : Fin 2 => FrameMatrix) => u 0 * u 1
  have image : Set.MapsTo pair Set.univ Set.univ := fun _ _ => Set.mem_univ _
  obtain ⟨derivative, chain⟩ := p080_l10 isOpen_univ isOpen_univ image
    (Set.mem_univ t) first second
  obtain ⟨_, zero⟩ := example_10_3_1 ℝ (f := multiply ∘ pair) (x := t)
    (U := Set.univ) (y₀ := 1) (by simp) (fun s _ => formula_10_40 motion s)
  have vanishes : (differentialAt second).val ((differentialAt first).val 1) = 0 :=
    congrArg (fun L : continuousLinearSubspace ℝ ℝ FrameMatrix => L.val 1)
      (chain.symm.trans zero)
  rw [productRule, coordinates] at vanishes
  change frameVelocity d * (frameMatrix motion t).transpose +
    frameMatrix motion t * (differentialAt transposed).val 1 = 0 at vanishes
  rw [velocity] at vanishes
  exact vanishes

-- PDF 86:39–44. Multiply on the right by O(t), keeping the order
-- of the factors, then use the other orthogonality identity.
theorem formula_10_41 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ) :
    frameVelocity d =
      -(frameMatrix motion t * (frameVelocity d).transpose * frameMatrix motion t) := by
  have orthogonal := (Matrix.mem_specialOrthogonalGroup_iff.mp (motion t).property).1
  have inverse : (frameMatrix motion t).transpose * frameMatrix motion t = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp orthogonal
  have multiplied := congrArg (fun M : FrameMatrix => M * frameMatrix motion t) (p086_l34 d)
  rw [add_mul, mul_assoc (frameVelocity d), inverse, mul_one, zero_mul] at multiplied
  exact eq_neg_of_add_eq_zero_left multiplied

-- PDF 86:45–50. Coincidence of the axes at the chosen instant
-- fixes the columns of O(t), without constraining O at other times.
theorem formula_10_42 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ)
    (coincide : ∀ i, (frameMatrix motion t).col i = Pi.single i 1) :
    frameMatrix motion t = 1 ∧ frameVelocity d = -(frameVelocity d).transpose := by
  have identityAtTime : frameMatrix motion t = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.one_mulVec, Matrix.mulVec_single_one]
    exact coincide i
  refine ⟨identityAtTime, ?_⟩
  simpa only [identityAtTime, one_mul, mul_one] using formula_10_41 d

abbrev DifferentiatedFrameOrthogonality := @p086_l34
abbrev FrameVelocityFromItsTranspose := @formula_10_41
abbrev SkewSymmetryAtCoincidentFrames := @formula_10_42

end
end Zorich.MathematicalAnalysis2.Chapter10
