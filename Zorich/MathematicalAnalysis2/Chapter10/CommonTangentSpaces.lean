import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentials
import Zorich.MathematicalAnalysis2.Chapter10.TangentComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

variable (K : Type*) [RCLike K] (X Y : Type*) [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] {A B : Type*}

-- PDF 97:43–98:13. Attach each input and output vector to a fixed
-- point. The points may belong to affine spaces. Passing back to
-- free vectors is inverse to this attachment.
def attachOperator (a : A) (b : B) :
    continuousLinearSubspace K X Y ≃ₗᵢ[K]
      continuousLinearSubspace K (attachedVectors X a) (attachedVectors Y b) :=
  let source := attachVector K X a
  let target := attachVector K Y b
  { toFun := attachedLinearMap a b
    invFun := fun L =>
      ⟨target.symm.toLinearEquiv.toLinearMap.comp (L.val.comp source.toLinearEquiv.toLinearMap),
        target.symm.continuous.comp ((show Continuous L.val from L.property).comp source.continuous)⟩
    left_inv := by
      intro L
      apply Subtype.ext
      apply LinearMap.ext
      intro h
      change target.symm (target (L.val (source.symm (source h)))) = _
      rw [source.symm_apply_apply, target.symm_apply_apply]
    right_inv := by
      intro L
      apply Subtype.ext
      apply LinearMap.ext
      intro h
      change target (target.symm (L.val (source (source.symm h)))) = _
      rw [source.apply_symm_apply, target.apply_symm_apply]
    map_add' := fun L M => Subtype.ext (LinearMap.ext fun h =>
      target.map_add (L.val (source.symm h)) (M.val (source.symm h)))
    map_smul' := fun c L => Subtype.ext (LinearMap.ext fun h =>
      target.map_smul c (L.val (source.symm h)))
    norm_map' := by
      intro L
      apply congrArg ENNReal.toReal
      change linearTransformationNorm (attachedLinearMap a b L).val = linearTransformationNorm L.val
      rw [(formula_10_26 _).1, (formula_10_26 _).1]
      -- The same displacement, attached or free, gives the same ratio.
      symm
      apply source.toEquiv.iSup_congr
      intro h
      change (⨆ (_ : source h ≠ 0),
        ENNReal.ofReal (‖target (L.val (source.symm (source h)))‖ / ‖source h‖)) = _
      simp only [source.symm_apply_apply, target.norm_map, source.norm_map, map_ne_zero_iff
        source source.injective] }

-- Detach the tangent mapping at its own two base points, then
-- reattach at the common pair. The free operator is unchanged.
theorem translateAttachedOperator (a a' : A) (b b' : B)
    (L : continuousLinearSubspace K X Y) :
    attachOperator K X Y a' b'
      ((attachOperator K X Y a b).symm (attachedLinearMap a b L)) =
      attachedLinearMap a' b' L := by
  exact congrArg (attachOperator K X Y a' b') ((attachOperator K X Y a b).symm_apply_apply L)

universe u

-- For any order, including zero, translate the derivative into
-- common tangent spaces at a and b before asking for continuity.
theorem p097_l43 (K : Type*) [RCLike K] {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    (U : Set X) (f : X → Y) (n : ℕ) (a : A) (b : B) :
    let F := definition_10_5_1 K U f n
    definition_10_4_1 K F.domain F.representative ↔
      ∃ d : differentiableOnOpenSet K F.domain F.representative,
        Continuous (fun x => attachedLinearMap a b (formula_10_51 d x)) := by
  let toFixed := attachOperator K X (derivativeRange K X Y n).carrier a b
  constructor
  · rintro ⟨d, continuous⟩
    exact ⟨d, toFixed.continuous.comp continuous⟩
  rintro ⟨d, continuous⟩
  refine ⟨d, ?_⟩
  have reattach : Continuous (fun x => toFixed (formula_10_51 d x)) := continuous
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    toFixed.symm.continuous.comp reattach

abbrev HigherDifferentialsInCommonTangentSpaces := @p097_l43

end
end Zorich.MathematicalAnalysis2.Chapter10
