import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {X Y A B : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

-- A vector attached at a has one component, indexed by that point.
-- This keeps the base point in the type even for an affine space A.
abbrev attachedVectors (X : Type*) {A : Type*} (a : A) := ↥({a} : Set A) → X

-- PDF 81:7–15. Attach the same displacement at any point a.
-- Reading its single component recovers the original vector.
def attachVector (K : Type*) [RCLike K] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace K X] (a : A) : X ≃ₗᵢ[K] attachedVectors X a where
  toFun v _ := v
  invFun h := h ⟨a, Set.mem_singleton a⟩
  left_inv _ := rfl
  right_inv h := by
    funext i
    exact congrArg h (Subsingleton.elim _ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := pi_norm_const v

variable {K : Type*} [RCLike K] [NormedSpace K X] [NormedSpace K Y]

-- Detach at a, apply the continuous linear map, then attach at b.
def attachedLinearMap (a : A) (b : B) (L : continuousLinearSubspace K X Y) :
    continuousLinearSubspace K (attachedVectors X a) (attachedVectors Y b) :=
  let source := attachVector K X a
  let target := attachVector K Y b
  ⟨target.toLinearEquiv.toLinearMap.comp (L.val.comp source.symm.toLinearEquiv.toLinearMap),
    target.continuous.comp ((show Continuous L.val from L.property).comp source.symm.continuous)⟩

-- The tangent map in the attached spaces corresponds to f′(x) on X and Y.
theorem p081_l07 {U : Set X} {f : X → Y} {x : X} (d : definition_10_3_1 U f x K)
    (h : X) :
    (attachedLinearMap x (f x) (differentialAt d)).val (attachVector K X x h) =
      attachVector K Y (f x) ((differentialAt d).val h) := by
  change attachVector K Y (f x) ((differentialAt d).val
    ((attachVector K X x).symm (attachVector K X x h))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

abbrev TangentMappingUnderParallelTranslation := @p081_l07

end
end Zorich.MathematicalAnalysis2.Chapter10
