import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {ι κ : Type*}

-- PDF 81:16–17. Carry each basis vector to the same displacement at x.
def tangentBasis (basis : Module.Basis ι K X) (x : X) :
    Module.Basis ι K (attachedVectors X x) :=
  basis.map (attachVector K X x).toLinearEquiv

-- PDF 81:17–21. Compare columns using the bases attached at x and f(x).
-- This includes the printed case of real coordinate spaces of dimensions m and n.
theorem p081_l16 [Fintype ι] [DecidableEq ι] [Finite κ]
    (input : Module.Basis ι K X) (output : Module.Basis κ K Y)
    (f : continuousLinearSubspace K X Y) (x : X) :
    ∃ d : definition_10_3_1 Set.univ f.val x K,
      LinearMap.toMatrix (tangentBasis input x) (tangentBasis output (f.val x))
        (attachedLinearMap x (f.val x) (differentialAt d)).val =
      LinearMap.toMatrix input output f.val := by
  obtain ⟨d, linearPart⟩ := example_10_3_2 f x
  refine ⟨d, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change output.repr ((attachVector K Y (f.val x)).symm
    ((attachedLinearMap x (f.val x) (differentialAt d)).val
      (attachVector K X x (input j)))) i = _
  rw [p081_l07 d, LinearIsometryEquiv.symm_apply_apply, linearPart]

abbrev MatrixOfLinearTangentMapping := @p081_l16

end
end Zorich.MathematicalAnalysis2.Chapter10
