import Tao.Analysis2.Chapter05.RescaledFourierSums
import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Exercise 5.5.6(c), PDF 125. Apply Plancherel to t ↦ f(Lt).
The substitution x = Lt leaves the average squared modulus
unchanged when the period is reduced to one. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {L : ℝ} {f : ℝ → ℂ}

theorem exercise_5_5_6_c (periodic : Periodic L f) (continuous : Continuous f) :
    HasSum (fun n => ‖periodCoefficient L f n‖ ^ 2)
      ((1/L) * ∫ x in (0:ℝ)..L, ‖f x‖ ^ 2) := by
  have plancherel := (theorem_5_5_4 (unitPeriodInput periodic continuous)).1
  rw [(p111_l33 (unitPeriodInput periodic continuous).property).2.1, squareIntegral] at plancherel
  have squared : Continuous (fun x => ‖f x‖ ^ 2) := continuous.norm.pow 2
  rw [dilateRealIntegral periodic.1 squared, one_div, inv_mul_cancel_left₀ periodic.1.ne']
  simp_rw [periodCoefficientFormula periodic continuous]
  exact plancherel

abbrev GeneralPeriodPlancherel := @exercise_5_5_6_c

end

end Tao.Analysis2.Chapter05
