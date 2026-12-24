import Tao.Analysis2.Chapter06.MatrixAction

/-! Lemma 6.1.13 through Lemma 6.1.16, PDF 130–132. Put the
images of standard basis vectors in the columns. Apply the linear
map to the basis expansion and recover each column for uniqueness. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

variable {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
variable {T : RowVector n → RowVector m}

def p130_l22 (T : RowVector n → RowVector m) : RealMatrix m n :=
  Matrix.of (fun i j => T (basisRow j) i)

abbrev imageColumns := @p130_l22

theorem p130_l27 (hT : LinearTransformation T) (x : RowVector n) :
    T x = ∑ j, x j • T (basisRow j) := by
  have h := congrArg (asLinearMap hT) (p127_l42 x)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

abbrev LinearFromBasisValues := @p130_l27

theorem p130_l48 (hT : LinearTransformation T) (x : RowVector n) (i : Fin m) :
    T x i = ∑ j, imageColumns T i j * x j := by
  conv_lhs => rw [p130_l27 hT x,rowSumAt]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

abbrev LinearOutputCoordinates := @p130_l48

theorem p131_l16 (hT : LinearTransformation T) : T = matrixAction (imageColumns T) := by
  funext x
  ext i
  rw [p130_l48 hT,p130_l03]

abbrev StandardMatrixRepresentsMap := @p131_l16

theorem p131_l18 (A B : RealMatrix m n) (he : matrixAction A = matrixAction B) : A = B := by
  by_contra h
  apply h
  ext i j
  rw [← p131_l32 A i j,he,p131_l32]

abbrev MatrixActionInjective := @p131_l18

theorem lemma_6_1_13 (hT : LinearTransformation T) :
    ∃! A : RealMatrix m n, T = matrixAction A :=
  ⟨imageColumns T,p131_l16 hT,fun A h => p131_l18 A _ (h.symm.trans (p131_l16 hT))⟩

abbrev UniqueMatrixRepresentation := @lemma_6_1_13

def remark_6_1_14 (m n : ℕ) [NeZero m] [NeZero n] :
    RealMatrix m n ≃ {S : RowVector n → RowVector m // LinearTransformation S} where
  toFun A := ⟨matrixAction A,p130_l15 A⟩
  invFun S := imageColumns S.val
  left_inv A := p131_l18 _ _ (p131_l16 (p130_l15 A)).symm
  right_inv S := Subtype.ext (p131_l16 S.property).symm

abbrev MatrixLinearCorrespondence := remark_6_1_14

theorem remark_6_1_15 (A : RealMatrix m n) (he : T = matrixAction A) :
    imageColumns T = A :=
  p131_l18 _ _ ((p131_l16 (show LinearTransformation T from he.symm ▸ p130_l15 A)).symm.trans he)

abbrev MatrixOfLinearMap := @remark_6_1_15

theorem lemma_6_1_16 (A : RealMatrix m n) (B : RealMatrix n p) :
    matrixAction A ∘ matrixAction B = matrixAction (matrixProduct A B) := by
  funext x
  have he : transposeRow (matrixAction A (matrixAction B x)) =
      transposeRow (matrixAction (matrixProduct A B) x) := by
    rw [p129_l34,p129_l34,p129_l34,productBridge,productBridge,productBridge,productBridge,
      Matrix.mul_assoc]
  exact congrArg columnToRow he

abbrev MatrixComposition := @lemma_6_1_16
abbrev exercise_6_1_3 := @lemma_6_1_16
abbrev VerifyMatrixComposition := @exercise_6_1_3

end

end Tao.Analysis2.Chapter06
