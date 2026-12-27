import Zorich.MathematicalAnalysis2.Chapter10.MixedDirectionsAtPoint

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set DifferentialTarget

-- PDF 103:17–21. Take f(x,y) = x|x|. Its first derivative in
-- the horizontal direction is 2|x|, including at the origin.
def signedSquare (z : ℝ × ℝ) : ℝ := z.1 * |z.1|

private theorem signedSquareHorizontal (z : ℝ × ℝ) :
    definition_10_5_2 univ signedSquare z (1, 0) (2 * |z.1|) := by
  refine ⟨isOpen_univ, mem_univ _, ?_⟩
  have parameter : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simp only [signedSquare, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
  rcases lt_trichotomy z.1 0 with negative | zero | positive
  · have shifted : Tendsto (fun t => z.1 + t) (𝓝[≠] 0) (𝓝 z.1) := by
      simpa only [add_zero] using parameter.const_add z.1
    have limit : Tendsto (fun t => 2 * |z.1| - t) (𝓝[≠] 0) (𝓝 (2 * |z.1|)) := by
      simpa only [sub_zero] using parameter.const_sub (2 * |z.1|)
    apply limit.congr'
    filter_upwards [shifted.eventually (gt_mem_nhds negative), self_mem_nhdsWithin] with t sign away
    have nonzero : t ≠ 0 := away
    rw [abs_of_neg negative, abs_of_neg sign]
    field_simp
    ring
  · rw [zero]
    simp only [zero_add, sub_zero, abs_zero, mul_zero]
    apply (show Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) by
      simpa only [abs_zero] using parameter.abs).congr'
    filter_upwards [self_mem_nhdsWithin] with t away
    exact (inv_mul_cancel_left₀ (show t ≠ 0 from away) |t|).symm
  have shifted : Tendsto (fun t => z.1 + t) (𝓝[≠] 0) (𝓝 z.1) := by
    simpa only [add_zero] using parameter.const_add z.1
  have limit : Tendsto (fun t => 2 * |z.1| + t) (𝓝[≠] 0) (𝓝 (2 * |z.1|)) := by
    simpa only [add_zero] using parameter.const_add (2 * |z.1|)
  apply limit.congr'
  filter_upwards [shifted.eventually (lt_mem_nhds positive), self_mem_nhdsWithin] with t sign away
  have nonzero : t ≠ 0 := away
  rw [abs_of_pos positive, abs_of_pos sign]
  field_simp
  ring

-- A function of x alone has zero derivative on every vertical line.
private theorem verticalDerivativeOfFirstCoordinate (g : ℝ → ℝ) (z : ℝ × ℝ) :
    definition_10_5_2 univ (fun w => g w.1) z (0, 1) 0 := by
  refine ⟨isOpen_univ, mem_univ _, ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, sub_self]
  exact tendsto_const_nhds

-- A second differential would give a common two-sided limit for
-- the four-point quotient with both directions horizontal. The
-- numerator is f(2t,0) − 2f(t,0) = 2t|t|.
theorem signedSquareNoSecondDifferential :
    (0 : ℝ × ℝ) ∉ (definition_10_5_1 ℝ univ signedSquare 2).domain := by
  intro twice
  have limit := p100_l44_corrected ℝ twice (1, 0) (1, 0)
  let q := fun t : ℝ => (t ^ 2)⁻¹ • mixedIncrement ℝ signedSquare 0 (1, 0) (1, 0) t
  have numerator (t : ℝ) : mixedIncrement ℝ signedSquare 0 (1, 0) (1, 0) t = 2 * t * |t| := by
    simp only [mixedIncrement, signedSquare, RCLike.ofReal_real_eq_id, id_eq, zero_add,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero, zero_mul, add_zero,
      one_add_one_eq_two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have right : Tendsto q (𝓝[>] 0) (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t member
    have positive : 0 < t := member
    have nonzero := positive.ne'
    unfold q
    rw [numerator, abs_of_pos positive, smul_eq_mul]
    field_simp
  have left : Tendsto q (𝓝[<] 0) (𝓝 (-2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t member
    have negative : t < 0 := member
    have nonzero := negative.ne
    unfold q
    rw [numerator, abs_of_neg negative, smul_eq_mul]
    field_simp
  have fromRight := tendsto_nhds_unique right (limit.mono_left (nhdsGT_le_nhdsNE _))
  have fromLeft := tendsto_nhds_unique left (limit.mono_left (nhdsLT_le_nhdsNE _))
  have impossible := fromRight.trans fromLeft.symm
  norm_num at impossible

-- Both mixed derivatives exist and vanish on the entire plane.
-- They are therefore continuous even though the second differential
-- fails to exist at the point in question.
theorem exercise_10_5_3_b :
    (∀ z : ℝ × ℝ,
      continuousMixedDirection univ univ signedSquare (fun _ => 0) (fun _ => 0) z (1, 0) (0, 1) ∧
      continuousMixedDirection univ univ signedSquare (fun w => 2 * |w.1|) (fun _ => 0)
        z (0, 1) (1, 0)) ∧
    (0 : ℝ × ℝ) ∉ (definition_10_5_1 ℝ univ signedSquare 2).domain := by
  refine ⟨fun z => ?_, signedSquareNoSecondDifferential⟩
  constructor
  · refine ⟨Eventually.of_forall fun w => ⟨verticalDerivativeOfFirstCoordinate
      (fun t => t * |t|) w, ?_⟩, continuousAt_const⟩
    refine ⟨isOpen_univ, mem_univ _, ?_⟩
    simp only [sub_self, smul_zero]
    exact tendsto_const_nhds
  exact ⟨Eventually.of_forall fun w => ⟨signedSquareHorizontal w,
    verticalDerivativeOfFirstCoordinate (fun t => 2 * |t|) w⟩, continuousAt_const⟩

abbrev ContinuousMixedPartialsWithoutSecondDifferential := exercise_10_5_3_b

end
end Zorich.MathematicalAnalysis2.Chapter10
