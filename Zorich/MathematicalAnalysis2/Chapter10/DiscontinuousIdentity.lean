import Zorich.MathematicalAnalysis2.Chapter10.IntegralEvaluationNorm
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal
open MeasureTheory

variable {a b : ℝ} (ab : a < b)

-- Pull the functions back along t ↦ a + (b-a)t. The inverse
-- changes the parameter back to the original interval.
def onUnitInterval : ScalarCurve ℝ a b ≃ₗ[ℝ] ScalarCurve ℝ 0 1 where
  toFun f := f.comp ⟨(iccHomeoI a b ab).symm, (iccHomeoI a b ab).symm.continuous⟩
  invFun g := g.comp ⟨iccHomeoI a b ab, (iccHomeoI a b ab).continuous⟩
  left_inv f := by
    ext x
    simp
  right_inv g := by
    ext x
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The first norm is the integral norm of Example 2′ on the
-- rescaled interval. The second is the usual maximum norm.
def meanInclusion :=
  unitIntervalInclusion.comp (onUnitInterval ab).toLinearMap

theorem meanInclusion_injective : Function.Injective (meanInclusion ab) :=
  unitIntervalInclusion_injective.comp (onUnitInterval ab).injective

abbrev meanNormedGroup : NormedAddCommGroup (ScalarCurve ℝ a b) :=
  NormedAddCommGroup.induced _ _ (meanInclusion ab) (meanInclusion_injective ab)

abbrev meanNormedSpace :
    @NormedSpace ℝ (ScalarCurve ℝ a b) _ (meanNormedGroup ab).toSeminormedAddCommGroup :=
  NormedSpace.induced ℝ _ _ (meanInclusion ab)

theorem meanNormFormula (f : ScalarCurve ℝ a b) :
    ‖meanInclusion ab f‖ = ∫ x : unitInterval, |f ((iccHomeoI a b ab).symm x)| :=
  unitIntervalIntegralNorm (onUnitInterval ab f)

abbrev topologyFromFunctionNorm {E : Type*} (group : NormedAddCommGroup E) :=
  group.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

-- Keep the topologies explicit because the same underlying type
-- occurs twice in the composition with two different norms.
private theorem throughTwoTopologies {X Y Z : Type*} {s : TopologicalSpace X}
    {t : TopologicalSpace Y} {u : TopologicalSpace Z} {f : X → Y} {g : Y → Z}
    (hg : @Continuous _ _ t u g) (hf : @Continuous _ _ s t f) :
    @Continuous _ _ s u (g ∘ f) := by
  letI := s
  letI := t
  letI := u
  exact hg.comp hf

-- PDF 77:14–18. If the identity were continuous, composing it
-- with evaluation in the maximum norm would give continuity of
-- endpoint evaluation for the integral norm, contrary to PDF 70:34–41.
theorem exercise_10_2_2_c :
    ¬ @Continuous _ _ (topologyFromFunctionNorm (meanNormedGroup ab))
      (topologyFromFunctionNorm (inferInstanceAs (NormedAddCommGroup (ScalarCurve ℝ a b))))
      (id : ScalarCurve ℝ a b → ScalarCurve ℝ a b) := by
  let point := (iccHomeoI a b ab).symm (1 : unitInterval)
  have evaluation : Continuous (fun f : ScalarCurve ℝ a b => f point) :=
    continuous_eval_const point
  intro identity
  have inMean := throughTwoTopologies evaluation identity
  have rescale : @Continuous _ _ (TopologicalSpace.induced unitIntervalInclusion inferInstance)
      (TopologicalSpace.induced (meanInclusion ab) inferInstance) (onUnitInterval ab).symm := by
    apply continuous_induced_rng.mpr
    have recover : meanInclusion ab ∘ (onUnitInterval ab).symm = unitIntervalInclusion := by
      funext f
      exact congrArg unitIntervalInclusion ((onUnitInterval ab).apply_symm_apply f)
    rw [recover]
    exact continuous_induced_dom
  have endpoint : @Continuous _ _ (TopologicalSpace.induced unitIntervalInclusion inferInstance)
      inferInstance (evaluationIsLinear (1 : unitInterval)).toLinearMap := by
    letI : TopologicalSpace (ScalarCurve ℝ 0 1) :=
      TopologicalSpace.induced unitIntervalInclusion inferInstance
    apply (throughTwoTopologies inMean rescale).congr
    intro f
    change f (iccHomeoI a b ab ((iccHomeoI a b ab).symm 1)) = f 1
    rw [Homeomorph.apply_symm_apply]
  letI := NormedAddCommGroup.induced _ _ unitIntervalInclusion unitIntervalInclusion_injective
  letI := NormedSpace.induced ℝ _ _ unitIntervalInclusion
  have finite : integralEvaluationNorm < ∞ :=
    (finiteLinearNorm_iff_continuous
      (evaluationIsLinear (1 : unitInterval)).toLinearMap).mpr endpoint
  exact finite.ne p070_l34

abbrev DiscontinuousIdentityFromIntegralToMaximum := @exercise_10_2_2_c

end
end Zorich.MathematicalAnalysis2.Chapter10
