import Tao.Analysis2.Chapter06.TotalDerivative

/-! Example 6.2.3, PDF 133–134. Write the argument as the base
point plus an increment. Split the remainder into two rows
supported on separate coordinates and squeeze the relative error
between zero and the norm of the increment. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

def coordinateSquares (x : RowVector 2) : RowVector 2 := !₂[x 0 ^ 2,x 1 ^ 2]
def squareBase : RowVector 2 := !₂[1,2]
def squareLinearPart (x : RowVector 2) : RowVector 2 := !₂[2*x 0,4*x 1]

theorem squareLinear : LinearTransformation squareLinearPart := by
  refine ⟨fun x y => ?_,fun x c => ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [squareLinearPart] <;> ring

theorem p133_l46 (u : RowVector 2) :
    coordinateSquares (squareBase+u) -
      (coordinateSquares squareBase + squareLinearPart u) = coordinateSquares u := by
  ext i
  fin_cases i <;> simp [coordinateSquares,squareBase,squareLinearPart] <;> ring

abbrev CoordinateSquareRemainder := p133_l46

theorem p134_l10 (u : RowVector 2) :
    ‖coordinateSquares u‖ ≤ ‖(!₂[u 0 ^ 2,0] : RowVector 2)‖ + ‖(!₂[0,u 1 ^ 2] : RowVector 2)‖ ∧
    ‖(!₂[u 0 ^ 2,0] : RowVector 2)‖ + ‖(!₂[0,u 1 ^ 2] : RowVector 2)‖ = ‖u‖^2 := by
  constructor
  · have h : coordinateSquares u = !₂[u 0 ^ 2,0] + !₂[0,u 1 ^ 2] := by
      ext i
      fin_cases i <;> simp [coordinateSquares]
    rw [h]
    exact norm_add_le _ _
  · rw [p133_l33,p133_l33,p133_l33]
    simp [Fin.sum_univ_two,Real.sqrt_sq (sq_nonneg _),Real.sq_sqrt (by positivity :
      0 ≤ u 0 ^ 2 + u 1 ^ 2)]

abbrev CoordinateSquareTriangle := p134_l10

theorem p134_l12 (v : RowVector 2) :
    0 ≤ relativeError coordinateSquares squareLinearPart squareBase v ∧
    relativeError coordinateSquares squareLinearPart squareBase v ≤ ‖v-squareBase‖ := by
  have he := p133_l46 (v-squareBase)
  rw [add_sub_cancel] at he
  rw [relativeError,he]
  refine ⟨by positivity,?_⟩
  by_cases h : v-squareBase = 0
  · simp [h]
  · rw [div_le_iff₀ (norm_pos_iff.mpr h),← sq]
    exact (p134_l10 _).1.trans_eq (p134_l10 _).2

abbrev CoordinateSquareRelativeError := p134_l12

theorem example_6_2_3 :
    HasTotalDerivative univ coordinateSquares squareBase squareLinearPart := by
  have hx : squareBase ∈ interior (univ : Set (RowVector 2)) := by simp
  refine ⟨mem_univ _,interiorAccumulation hx,squareLinear,?_⟩
  have ht : Tendsto (fun y => ‖y-squareBase‖) (𝓝 squareBase) (𝓝 0) := by
    simpa using (continuous_id.sub (continuous_const (y := squareBase))).norm.tendsto squareBase
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.mono_left nhdsWithin_le_nhds)
  · exact fun y => (p134_l12 y).1
  · exact fun y => (p134_l12 y).2

abbrev CoordinateSquareDerivative := example_6_2_3

end

end Tao.Analysis2.Chapter06
