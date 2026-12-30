import Zorich.MathematicalAnalysis2.Chapter10.ImplicitContraction
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCenterEstimate

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 115:50–52. The last strict sign fails on the boundary.
-- On the real line take the point ε in the closed ball of radius ε.
theorem p115_l52_obstruction {ε : ℝ} (positive : 0 < ε) :
    ε ∈ closedBall (0 : ℝ) ε ∧ ¬ (1 / 2 : ℝ) * ‖ε‖ + (1 / 2 : ℝ) * ε < ε := by
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos positive]
  exact ⟨le_rfl, by linarith⟩

-- The middle inequality is already strict by (10.98).
-- Hence the weak comparison at the right suffices on the closed ball.
theorem p115_l52_corrected {g : Y → Y} {ε : ℝ} {y : Y} (inside : y ∈ closedBall 0 ε)
    (increment : ‖g y - g 0‖ ≤ (1 / 2 : ℝ) * ‖y - 0‖)
    (center : ‖g 0‖ < (1 / 2 : ℝ) * ε) :
    ‖g y‖ ≤ ‖g y - g 0‖ + ‖g 0‖ ∧
      ‖g y - g 0‖ + ‖g 0‖ < (1 / 2 : ℝ) * ‖y‖ + (1 / 2 : ℝ) * ε ∧
      (1 / 2 : ℝ) * ‖y‖ + (1 / 2 : ℝ) * ε ≤ ε := by
  rw [mem_closedBall, dist_zero_right] at inside
  rw [sub_zero] at increment
  refine ⟨?_, add_lt_add_of_le_of_lt increment center, by linarith⟩
  simpa only [sub_add_cancel] using norm_add_le (g y - g 0) (g 0)

-- PDF 115:33–42, 50–55. Keep γ from (10.97) fixed while varying
-- the smaller ball. Each gₓ carries its closed ball into the open
-- ball of the same radius, so also into the closed ball itself.
theorem formula_10_99 (data : ImplicitIterationData α β F D) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min α β ∧
      (∀ x ∈ ball (0 : X) γ, ∀ y₁ ∈ ball (0 : Y) γ, ∀ y₂ ∈ ball (0 : Y) γ,
        ‖implicitIteration data x y₁ - implicitIteration data x y₂‖ ≤
          (1 / 2 : ℝ) * ‖y₁ - y₂‖) ∧
      ∀ ε ∈ Ioo (0 : ℝ) γ, ∃ δ ∈ Ioo (0 : ℝ) γ, ∀ x ∈ ball (0 : X) δ,
        MapsTo (implicitIteration data x) (closedBall 0 ε) (ball 0 ε) ∧
        MapsTo (implicitIteration data x) (closedBall 0 ε) (closedBall 0 ε) := by
  obtain ⟨γ, positive, small, estimate⟩ := formula_10_97_corrected data
  have contraction (x : X) (hx : x ∈ ball (0 : X) γ)
      (y₁ : Y) (first : y₁ ∈ ball (0 : Y) γ) (y₂ : Y) (second : y₂ ∈ ball (0 : Y) γ) :
      ‖implicitIteration data x y₁ - implicitIteration data x y₂‖ ≤
        (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    obtain ⟨_, _, increment, bound, _⟩ := estimate x hx y₁ first y₂ second
    exact increment.trans bound
  refine ⟨γ, positive, small, contraction, ?_⟩
  intro ε radius
  obtain ⟨δ, range, center⟩ := formula_10_98 data ε radius
  refine ⟨δ, range, ?_⟩
  intro x hx
  obtain ⟨value, bound, strict⟩ := center x hx
  have displacement := value.trans_lt (bound.trans_lt strict)
  have into : MapsTo (implicitIteration data x) (closedBall 0 ε) (ball 0 ε) := by
    intro y inside
    have increment := contraction x (ball_subset_ball range.2.le hx) y
      (closedBall_subset_ball radius.2 inside) 0 (mem_ball_self positive)
    obtain ⟨triangle, middle, last⟩ := p115_l52_corrected inside increment displacement
    rw [mem_ball, dist_zero_right]
    exact triangle.trans_lt (middle.trans_le last)
  exact ⟨into, fun _ inside => ball_subset_closedBall (into inside)⟩

abbrev StrictHalfSumFailsOnBoundary := @p115_l52_obstruction
abbrev ClosedBallDisplacementEstimate := @p115_l52_corrected
abbrev InvariantBallForImplicitIteration := @formula_10_99

end Zorich.MathematicalAnalysis2.Chapter10
