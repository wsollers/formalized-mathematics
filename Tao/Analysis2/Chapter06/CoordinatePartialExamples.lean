import Tao.Analysis2.Chapter06.PartialDerivatives

/-! PDF 137. For partial derivatives of the pair of squares,
differentiate the two coordinates separately. On the diagonal
one must distinguish varying only the first coordinate from
varying both with the same scalar parameter. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

theorem shiftedSquare (u : ℝ) : HasDerivAt (fun t : ℝ => (u+t)^2) (2*u) 0 := by
  simpa using! (((hasDerivAt_id' (0:ℝ)).const_add u).pow 2)

theorem p137_l11 (z : RowVector 2) :
    HasPartial Set.univ coordinateSquares z 0 !₂[2*z 0,0] ∧
    HasPartial Set.univ coordinateSquares z 1 !₂[0,2*z 1] := by
  have hx : z ∈ interior Set.univ := by simp
  rw [p136_l52 hx,p136_l52 hx]
  constructor <;> intro i <;> fin_cases i <;>
    simp [coordinateSquares,basisRowValue] <;> first | exact shiftedSquare _ | exact hasDerivAt_const _ _

abbrev CoordinateSquarePartials := p137_l11

theorem p137_l17 (x : ℝ) :
    HasPartial Set.univ coordinateSquares !₂[x,x] 0 !₂[2*x,0] :=
  (p137_l11 !₂[x,x]).1

abbrev DiagonalFirstPartial := p137_l17

theorem p137_l24 (x : ℝ) :
    HasDerivAt (fun t : ℝ => coordinateSquares !₂[t,t]) !₂[2*x,2*x] x := by
  rw [rowDerivative]
  intro i
  fin_cases i <;> simpa [coordinateSquares] using! (hasDerivAt_id' x).pow 2

abbrev DiagonalTotalDerivative := p137_l24

theorem p137_l19 (x : ℝ) (hx : x ≠ 0) :
    ¬HasPartial Set.univ coordinateSquares !₂[x,x] 0 !₂[2*x,2*x] := by
  intro h
  have he := tendsto_nhds_unique h.2 (p137_l17 x).2
  have hk := congrArg (fun u : RowVector 2 => u 1) he
  simp [hx] at hk

abbrev DiagonalMislabelingFails := p137_l19

end

end Tao.Analysis2.Chapter06
