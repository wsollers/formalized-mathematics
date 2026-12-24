import Tao.Analysis2.Chapter06.GraphCoordinates
import Tao.Analysis2.Chapter06.SingularInverse

/-! PDF 155. Replace one coordinate by the scalar constraint.
For its derivative, recover the missing component by solving
the last row of the displayed linear system. The same formulas
work for every choice of dependent variable. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {y : RowVector (n+1)} {f : RowVector (n+1) → ℝ}
variable {L : RowVector (n+1) → RowVector 1}

def p155_l22 (f : RowVector (n+1) → ℝ) (y : RowVector (n+1)) :=
  insertCoordinate i (dropCoordinate i y) (f y)

abbrev constraintMap := @p155_l22

@[simp] theorem constraintValue (f : RowVector (n+1) → ℝ) (y : RowVector (n+1)) :
    constraintMap i f y i = f y := insertedValue _ _ _

@[simp] theorem constraintOther (f : RowVector (n+1) → ℝ) (y : RowVector (n+1)) (j : Fin n) :
    constraintMap i f y (i.succAbove j) = y (i.succAbove j) := insertedOther _ _ _ _

theorem p155_l24 (hz : f y = 0) : constraintMap i f y = zeroSlice i (dropCoordinate i y) := by
  simp [constraintMap,p155_l22,zeroSlice,hz]

abbrev ConstraintAtZero := @p155_l24

def constraintLinear (L : RowVector (n+1) → RowVector 1) := constraintMap i (fun v => L v 0)

theorem constraintLinearLaws (hl : LinearTransformation L) :
    LinearTransformation (constraintLinear i L) := by
  constructor
  · intro u v
    apply coordinateExt i <;> simp [constraintLinear,hl.1]
  · intro v c
    apply coordinateExt i <;> simp [constraintLinear,hl.2]

theorem p155_l26 (L : RowVector (n+1) → RowVector 1) (k : Fin (n+1)) :
    imageColumns (constraintLinear i L) i k = L (basisRow k) 0 ∧
      ∀ j, imageColumns (constraintLinear i L) (i.succAbove j) k =
        if i.succAbove j = k then 1 else 0 := by
  simp [imageColumns,p130_l22,constraintLinear,basisRowValue]

abbrev ConstraintMatrixRows := @p155_l26

def recoverCoordinate (L : RowVector (n+1) → RowVector 1) (v : RowVector (n+1)) :=
  v + ((v i - L v 0)/L (basisRow i) 0) • basisRow i

theorem constraintShift (L : RowVector (n+1) → RowVector 1) (v : RowVector (n+1)) :
    constraintLinear i L v = v + (L v 0-v i) • basisRow i := by
  apply coordinateExt i <;> simp [constraintLinear,basisRowValue,Fin.succAbove_ne]

theorem p155_l65 (hl : LinearTransformation L) (hn : L (basisRow i) 0 ≠ 0) :
    Bijective (constraintLinear i L) ∧
    invFun (constraintLinear i L) = recoverCoordinate i L := by
  have hr : RightInverse (recoverCoordinate i L) (constraintLinear i L) := by
    intro v
    apply coordinateExt i
    · simp only [constraintLinear,constraintValue,recoverCoordinate,hl.1,hl.2,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      rw [div_mul_cancel₀ _ hn]
      ring
    · simp [constraintLinear,recoverCoordinate,basisRowValue,Fin.succAbove_ne]
  have he : LeftInverse (recoverCoordinate i L) (constraintLinear i L) := by
    intro v
    rw [recoverCoordinate,constraintShift]
    have hu : ((v + (L v 0-v i) • basisRow i) i -
        L (v + (L v 0-v i) • basisRow i) 0) / L (basisRow i) 0 = -(L v 0-v i) := by
      simp only [hl.1,hl.2,PiLp.add_apply,PiLp.smul_apply,basisRowValue,
        if_pos,smul_eq_mul,mul_one]
      field_simp
      ring
    rw [hu,neg_smul,add_neg_cancel_right]
  exact ⟨⟨he.injective,hr.surjective⟩,funext fun t => he.injective
    (((rightInverse_invFun hr.surjective) t).trans (hr t).symm)⟩

abbrev ConstraintInvertible := @p155_l65

theorem p155_l69 (hl : LinearTransformation L) (hn : L (basisRow i) 0 ≠ 0) :
    let B := (imageColumns (constraintLinear i L))⁻¹
    (∀ j k, B (i.succAbove j) k = if i.succAbove j = k then 1 else 0) ∧
    (∀ j, B i (i.succAbove j) = -L (basisRow (i.succAbove j)) 0/L (basisRow i) 0) ∧
    B i i = 1/L (basisRow i) 0 := by
  obtain ⟨hb,he⟩ := p155_l65 i hl hn
  have hu := inverseMatrixAction (p131_l16 (constraintLinearLaws i hl)) hb
  rw [he] at hu
  intro B
  have hB : imageColumns (recoverCoordinate i L) = B := remark_6_1_15 _ hu
  rw [← hB]
  refine ⟨fun j k => ?_,fun j => ?_,?_⟩
  · simp [imageColumns,p130_l22,recoverCoordinate,basisRowValue,Fin.succAbove_ne]
  · simp [imageColumns,p130_l22,recoverCoordinate,basisRowValue,Fin.ne_succAbove]
  · simp [imageColumns,p130_l22,recoverCoordinate,basisRowValue]
    field_simp
    ring

abbrev ConstraintInverseMatrixRows := @p155_l69

end

end Tao.Analysis2.Chapter06
