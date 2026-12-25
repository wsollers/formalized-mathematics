import Zorich.MathematicalAnalysis2.Chapter10.DifferentiatedOrthogonality

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped Matrix.Norms.L2Operator

-- PDF 87:3–15. Read the three entries with positive signs in the
-- displayed matrix, in the order ω¹, ω², ω³.
def angularCoordinates (A : FrameMatrix) : Fin 3 → ℝ :=
  ![A 2 1, A 0 2, A 1 0]

def angularVelocityMatrix (ω : Fin 3 → ℝ) : FrameMatrix :=
  !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]

-- The diagonal vanishes and the remaining three entries are obtained
-- by changing signs across the diagonal.
theorem reconstructSkewMatrix {A : FrameMatrix} (skew : A = -A.transpose) :
    angularVelocityMatrix (angularCoordinates A) = A := by
  have reflected (i j : Fin 3) : -A j i = A i j :=
    congrArg (fun M : FrameMatrix => M i j) skew.symm
  have diagonal (i : Fin 3) : 0 = A i i := by linarith [reflected i i]
  ext i j
  fin_cases i <;> fin_cases j
  · exact diagonal 0
  · exact reflected 0 1
  · rfl
  · rfl
  · exact diagonal 1
  · exact reflected 1 2
  · exact reflected 2 0
  · rfl
  · exact diagonal 2

theorem p087_l03 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ)
    (coincide : ∀ i, (frameMatrix motion t).col i = Pi.single i 1) :
    frameVelocity d = angularVelocityMatrix (angularCoordinates (frameVelocity d)) :=
  (reconstructSkewMatrix (formula_10_42 d coincide).2).symm

-- PDF 87:16–18. The condition (10.42) is linear in the velocity.
def skewFrameMatrices : Submodule ℝ FrameMatrix where
  carrier := {A | A = -A.transpose}
  zero_mem' := by simp
  add_mem' := by
    intro A B skewA skewB
    change A + B = -(A + B).transpose
    rw [Matrix.transpose_add, neg_add]
    exact congrArg₂ (· + ·) skewA skewB
  smul_mem' := by
    intro c A skew
    change c • A = -(c • A).transpose
    rw [Matrix.transpose_smul, ← smul_neg]
    exact congrArg (c • ·) skew

-- Every triple gives a skew matrix, with no conditions on its entries.
theorem angularMatrixSkew (ω : Fin 3 → ℝ) :
    angularVelocityMatrix ω ∈ skewFrameMatrices := by
  change angularVelocityMatrix ω = -(angularVelocityMatrix ω).transpose
  ext i j
  fin_cases i <;> fin_cases j <;> simp [angularVelocityMatrix]

theorem recoverAngularCoordinates (ω : Fin 3 → ℝ) :
    angularCoordinates (angularVelocityMatrix ω) = ω := by
  funext i
  fin_cases i <;> rfl

-- Reading the three positive positions and filling out the other six
-- entries are inverse operations.
def angularParameters : skewFrameMatrices ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := angularCoordinates A.val
  map_add' A B := by
    funext i
    fin_cases i <;> rfl
  map_smul' c A := by
    funext i
    fin_cases i <;> rfl
  invFun ω := ⟨angularVelocityMatrix ω, angularMatrixSkew ω⟩
  left_inv A := Subtype.ext (reconstructSkewMatrix A.property)
  right_inv := recoverAngularCoordinates

theorem p087_l16 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ)
    (coincide : ∀ i, (frameMatrix motion t).col i = Pi.single i 1) :
    Module.finrank ℝ skewFrameMatrices = 3 ∧
      ∃! ω : Fin 3 → ℝ, frameVelocity d = angularVelocityMatrix ω := by
  constructor
  · rw [angularParameters.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  refine ⟨angularCoordinates (frameVelocity d), p087_l03 d coincide, ?_⟩
  intro ω same
  rw [same, recoverAngularCoordinates]

abbrev MatrixOfInstantaneousAngularVelocity := @p087_l03
abbrev ThreeParametersOfAngularVelocity := @p087_l16

end
end Zorich.MathematicalAnalysis2.Chapter10
