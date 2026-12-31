import Tao.Analysis2.Chapter05.ContinuousFourierDerivative
import Tao.Analysis2.Chapter05.ContinuousPlancherel
import Tao.Analysis2.Chapter05.ContinuousAbsoluteFourier
import Mathlib.Analysis.PSeries

/-! Remark 5.5.2, PDF 121. Supplied proof for continuously
differentiable functions. Control nonzero frequencies by the
coefficient energy of the derivative and reciprocal squares. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Chapter04 Complex Filter

/-- For each nonzero frequency use 2π > 1, then bound a product
by a sum of squares. -/
theorem derivativeCoefficientBound {f g : ContinuousPeriodicFunction} {n : ℤ}
    (nonzero : n ≠ 0) (formula : ContinuousFourierTransform g n =
      angularFactor n * ContinuousFourierTransform f n) :
    ‖ContinuousFourierTransform f n‖ ≤ ‖ContinuousFourierTransform g n‖ ^ 2 + 1 / (n:ℝ)^2 := by
  have positive : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr nonzero)
  have comparison : ‖ContinuousFourierTransform f n‖ ≤
      ‖ContinuousFourierTransform g n‖ * (1 / |(n : ℝ)|) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ positive, formula,
      angularFactor, norm_mul, norm_mul, norm_I, one_mul, norm_mul, norm_mul,
      norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos p104_l06.1, norm_real,
      Real.norm_eq_abs, mul_comm ‖ContinuousFourierTransform f n‖]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left positive.le (by linarith [exercise_4_7_9_bounds.1])) (norm_nonneg _)
  have square := sq_nonneg (‖ContinuousFourierTransform g n‖ - 1 / |(n : ℝ)|)
  rw [sub_sq, div_pow, one_pow, sq_abs] at square
  nlinarith [norm_nonneg (ContinuousFourierTransform f n)]

/-- The derivative is continuous and periodic. Apply Plancherel
to it, then Theorem 5.5.3 to the original function. -/
theorem remark_5_5_2_uniform (f : ContinuousPeriodicFunction) {g : ℝ → ℂ}
    (derivative : ∀ x, HasDerivAt f.val (g x) x) (continuous : Continuous g) :
    UniformLimitIn dist (fun N => continuousFourierSum N f) f.val := by
  obtain ⟨periodic, formula⟩ := exercise_5_5_4 f.property derivative continuous
  have energy := (theorem_5_5_4 ⟨g, periodic⟩).1.summable
  have reciprocalSquares := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by decide)
  apply theorem_5_5_3 f
  apply Summable.of_norm_bounded_eventually (energy.add reciprocalSquares)
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n nonzero
  rw [norm_norm]
  exact derivativeCoefficientBound nonzero (formula n)

abbrev ContinuouslyDifferentiableFourierUniform := @remark_5_5_2_uniform

end

end Tao.Analysis2.Chapter05
