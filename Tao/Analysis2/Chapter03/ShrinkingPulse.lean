import Tao.Analysis2.Chapter03.StepArea

/-! Example 3.2.6. Shrinking rectangles on [0,1] (PDF 57, lines 36–59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Filter Set Topology

def shrinkingPulse (n : ℕ) : ℝ → ℝ :=
  (Icc (1 / (2 * n : ℝ)) (1 / n)).indicator (fun _ => 2 * n)

theorem pulseIntegral (n : ℕ) (positive : 0 < n) : RiemannArea (shrinkingPulse n) 0 1 1 := by
  have atLeastOne : (1 : ℝ) ≤ n := by exact_mod_cast positive
  have nPositive : (0 : ℝ) < n := by positivity
  have width : (1 : ℝ) / (2 * n) ≤ 1 / n := one_div_le_one_div_of_le nPositive (by linarith)
  have right : (1 : ℝ) / n ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one atLeastOne
  have rectangle := RiemannArea.rectangle (a := 0) (by positivity) width right (2 * n)
  rw [show (2 * n : ℝ) * (1 / n - 1 / (2 * n)) = 1 by field_simp; ring] at rectangle
  exact rectangle

theorem example_3_2_6 :
    PointwiseIn RealDistance (fun n (x : UnitSegment) => shrinkingPulse n x) (fun _ => 0) ∧
    (∀ n : ℕ, 0 < n → RiemannArea (shrinkingPulse n) 0 1 1) ∧
    RiemannArea (fun _ => 0) 0 1 0 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨fun x => convergenceBridge.mpr ?_, pulseIntegral, RiemannArea.zero zero_le_one,
    one_ne_zero⟩
  apply tendsto_const_nhds.congr'
  rcases x.property.1.eq_or_lt with atZero | positive
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n nPositive
    have left : 0 < (1 : ℝ) / (2 * n) := by positivity
    exact (indicator_of_notMem (fun member => left.not_ge (member.1.trans atZero.ge)) _).symm
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually
      (gt_mem_nhds positive)] with n right
    exact (indicator_of_notMem (fun member => right.not_ge member.2) _).symm

abbrev ShrinkingPulseLosesArea := example_3_2_6

end
end Tao.Analysis2.Chapter03
