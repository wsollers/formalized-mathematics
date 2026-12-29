import Zorich.MathematicalAnalysis2.Chapter10.DeepestPointGraph

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 113:10–14. The straight segment gives one finite time,
-- while the integrand of (10.85) gives a common lower bound.
def deepestPointCompetitors : Set (differentiableCurves 0 2) :=
  fixedEndpointCurves (by norm_num : (0 : ℝ) ≤ 2) 0 π

theorem deepestPointCompetitorsNonempty : deepestPointCompetitors.Nonempty := by
  let f : ScalarCurve ℝ 0 2 :=
    ⟨fun x => π / 2 * x.val, continuous_const.mul continuous_subtype_val⟩
  have slope (x : Icc (0 : ℝ) 2) :
      HasDerivWithinAt (curveIntegrand f) (π / 2) (Icc 0 2) x.val := by
    have line : HasDerivAt (fun t => π / 2 * t) (π / 2) x.val := by
      simpa using (hasDerivAt_id' x.val).const_mul (π / 2)
    exact line.hasDerivWithinAt.congr_of_mem (fun _ ht => curveIntegrandAt f ht) x.property
  refine ⟨⟨(f, ContinuousMap.const _ (π / 2)), slope⟩, ?_⟩
  change π / 2 * 0 = 0 ∧ π / 2 * 2 = π
  simp

theorem deepestPointTimeInfimum (g : ℝ) :
    IsGLB (travelTime g '' deepestPointCompetitors)
      (sInf (travelTime g '' deepestPointCompetitors)) := by
  refine isGLB_csInf (deepestPointCompetitorsNonempty.image _) ⟨0, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  unfold travelTime descentTime
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
    fun _ _ => Real.sqrt_nonneg _)

-- The graph Euler condition would force the terminal cycloid
-- angle t = 2φ to be strictly less than π. But (2,π) is reached
-- at t = π, uniquely on the first arch.
theorem deepestPointNoMinimum {g : ℝ} (gravity : 0 < g)
    {f : differentiableCurves 0 2} (fixed : f ∈ deepestPointCompetitors) :
    ¬ IsMinOn (travelTime g) deepestPointCompetitors f := by
  intro minimum
  have down : (0 : ℝ) < 2 := by norm_num
  obtain ⟨r, radius, _, endpoint, _⟩ := p111_l24 gravity down pi_pos.ne fixed
    (Or.inl minimum.localize)
  let t := 2 * descentAngle f (descentArc f 2)
  change descentCycloid r t = (2,π) at endpoint
  have before : t < π := by
    unfold t
    linarith [(descentAngleDirection f (descentArc f 2)).1.2]
  have positive : 0 < t := by
    by_contra! nonpos
    have bound : t ≤ sin t := by
      rcases nonpos.eq_or_lt with zero | negative
      · simp [zero]
      have strict := Real.sin_lt (neg_pos.mpr negative)
      rw [sin_neg] at strict
      linarith
    have horizontal : r * (t - sin t) = π := congrArg Prod.snd endpoint
    exact pi_pos.not_ge (horizontal ▸ mul_nonpos_of_nonneg_of_nonpos
      radius.le (sub_nonpos.mpr bound))
  have early : π ∈ Ioo 0 (2 * π) := ⟨pi_pos, by linarith [pi_pos]⟩
  exact before.ne (firstArchUnique down ⟨positive, before.trans early.2⟩
    early endpoint unitCycloidDeepest).2

end
end Zorich.MathematicalAnalysis2.Chapter10
