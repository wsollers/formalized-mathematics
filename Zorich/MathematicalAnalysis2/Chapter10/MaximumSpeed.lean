import Zorich.MathematicalAnalysis2.Chapter10.SmoothPathLength

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : ℝ → Y} {D : ℝ → continuousLinearSubspace ℝ ℝ Y}

-- On a one-dimensional parameter space the tangent map sends
-- h to h times the velocity. Every unit input gives the same speed.
theorem tangentNormIsSpeed (A : continuousLinearSubspace ℝ ℝ Y) :
    continuousLinearNorm ℝ ℝ Y A = ‖A.val 1‖ := by
  have norm : linearTransformationNorm A.val = ENNReal.ofReal ‖A.val 1‖ := by
    rw [(formula_10_26 A.val).1, (formula_10_26 A.val).2]
    apply le_antisymm
    · apply iSup₂_le
      intro h unit
      have action : A.val h = h • A.val 1 := by
        simpa only [smul_eq_mul, mul_one] using A.val.map_smul h (1 : ℝ)
      rw [action, norm_smul, unit, one_mul]
    exact le_iSup₂_of_le (1 : ℝ) (show ‖(1 : ℝ)‖ = 1 from norm_one) le_rfl
  rw [continuousLinearNorm, norm, ENNReal.toReal_ofReal (norm_nonneg _)]

-- PDF 96:34–35. Supplied solution. Speed is the instantaneous
-- stretching factor. Its maximum on the unit interval bounds length.
theorem exercise_10_4_2_b (smooth : continuouslyDifferentiableOnSet (Icc (0 : ℝ) 1) f D) :
    (∀ t ∈ Ioo (0 : ℝ) 1, continuousLinearNorm ℝ ℝ Y (D t) = ‖deriv f t‖) ∧
    ∃ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, continuousLinearNorm ℝ ℝ Y (D t) ≤ continuousLinearNorm ℝ ℝ Y (D s)) ∧
      smoothPathLength f ≤ continuousLinearNorm ℝ ℝ Y (D s) := by
  constructor
  · intro t member
    rw [tangentNormIsSpeed, (smoothPathVelocity smooth member).deriv]
  have speed := (smoothPathVelocityContinuous smooth).norm
  obtain ⟨s, member, maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) speed
  refine ⟨s, member, ?_, ?_⟩
  · intro t inside
    rw [tangentNormIsSpeed, tangentNormIsSpeed]
    exact maximal inside
  obtain ⟨integrable, length, _⟩ := exercise_10_4_2_a smooth
  rw [length, tangentNormIsSpeed]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, ‖(D s).val 1‖ :=
      intervalIntegral.integral_mono_on zero_le_one integrable intervalIntegrable_const
        (fun _ inside => maximal inside)
    _ = _ := by simp

abbrev SmoothPathLengthBoundByMaximumSpeed := @exercise_10_4_2_b

end
end Zorich.MathematicalAnalysis2.Chapter10
