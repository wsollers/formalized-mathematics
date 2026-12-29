import Zorich.MathematicalAnalysis2.Chapter10.RegularCycloidArc

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 113:15–16. The scaled arc length increases throughout the
-- first arch, including both ends of the parameter interval.
theorem cycloidArcParameterStrict :
    StrictMonoOn cycloidArcParameter (Icc 0 (2 * π)) := by
  have half {u : ℝ} (hu : u ∈ Icc 0 (2 * π)) : u / 2 ∈ Icc 0 π :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  intro u hu v hv earlier
  exact sub_lt_sub_left (strictAntiOn_cos (half hu) (half hv) (by linarith)) _

theorem cycloidArcParameterImage {T : ℝ} (early : T ∈ Ioo 0 (2 * π)) :
    0 < cycloidArcParameter T ∧
      cycloidArcParameter '' Icc 0 T = Icc 0 (cycloidArcParameter T) := by
  have start : cycloidArcParameter 0 = 0 := by simp [cycloidArcParameter]
  have increasing := cycloidArcParameterStrict.mono (Icc_subset_Icc_right early.2.le)
  have continuous : Continuous cycloidArcParameter := by unfold cycloidArcParameter; fun_prop
  have positive := increasing (left_mem_Icc.mpr early.1.le) (right_mem_Icc.mpr early.1.le) early.1
  rw [start] at positive
  refine ⟨positive, ?_⟩
  rw [continuous.continuousOn.image_Icc_of_monotoneOn early.1.le increasing.monotoneOn, start]

-- The horizontal component is strictly increasing along
-- (10.92), even after the turn. Thus the arc has no repeats.
theorem regularCycloidInjective {r T : ℝ} (radius : 0 < r) (early : T ∈ Ioo 0 (2 * π)) :
    InjOn (regularCycloidArc r) (Icc 0 (cycloidArcParameter T)) := by
  have strict : StrictMonoOn (fun t => r * (t - sin t)) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
    intro t inside
    rw [interior_Icc] at inside
    have derivative : HasDerivAt (fun u => r * (u - sin u)) (r * (1 - cos t)) t :=
      ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul r
    rw [derivative.deriv]
    exact mul_pos radius (firstArchDepthPositive ⟨inside.1, inside.2.trans early.2⟩)
  have subset : Icc 0 T ⊆ Icc 0 (2 * π) := Icc_subset_Icc_right early.2.le
  rw [← (cycloidArcParameterImage early).2]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ same
  rw [cycloidArcAgreement r (subset hu), cycloidArcAgreement r (subset hv)] at same
  exact congrArg _ (strict.injOn hu hv (congrArg Prod.snd same))

end
end Zorich.MathematicalAnalysis2.Chapter10
