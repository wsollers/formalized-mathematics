import Zorich.MathematicalAnalysis2.Chapter10.RisingCycloidEndpoint

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

-- PDF 113:23–24. At fixed B the scale r = B / (t − sin t)
-- varies with the terminal parameter. The time per unit angle
-- has zero first derivative at 2π.
def cycloidTimeFactor (g B t : ℝ) := √(B / (t - sin t) / g)

def risingArchTime (g B t : ℝ) := t * cycloidTimeFactor g B t

def risingDropTime (g B t : ℝ) := 2 * sin (t / 2) * cycloidTimeFactor g B t

variable {g B X : ℝ}

theorem risingTimeFormulas (gravity : 0 < g) (across : 0 < B) (down : 0 < X) :
    let t := risingEndpointAngle across X
    risingArchTime g B t = brachistochroneDistance g X B ∧
    risingDropTime g B t = √(2 * X / g) := by
  intro t
  obtain ⟨early, r, radius, finish⟩ := risingAngleSpec across down
  have horizontal : r * (t - sin t) = B := congrArg Prod.snd finish
  have factor : cycloidTimeFactor g B t = √(r / g) := by
    have nonzero : t - sin t ≠ 0 := (sub_pos.mpr (Real.sin_lt early.1)).ne'
    rw [cycloidTimeFactor, ← horizontal, mul_div_cancel_right₀ _ nonzero]
  constructor
  · rw [risingArchTime, factor]
    exact (firstArchDistance gravity radius (Ioo_subset_Ioc_self early) finish).symm
  have positive := sin_pos_of_pos_of_lt_pi
    (show 0 < t / 2 by unfold t; linarith [early.1])
    (by unfold t; linarith [early.2])
  have depth : 2 * r * sin (t / 2) ^ 2 = X := by
    have value := firstArchCoordinates r (t / 2)
    rw [show 2 * (t / 2) = t by ring, show descentCycloid r t = (X,B) from finish] at value
    exact congrArg Prod.fst value.symm
  rw [risingDropTime, factor]
  have square : (2 * sin (t / 2) * √(r / g)) ^ 2 = 2 * X / g := by
    rw [mul_pow, sq_sqrt (by positivity), ← depth]
    ring
  rw [← square, sqrt_sq (by positivity)]

theorem factorDerivative (gravity : 0 < g) (across : 0 < B) :
    HasDerivAt (cycloidTimeFactor g B) 0 (2 * π) := by
  have nonzero : 2 * π - sin (2 * π) ≠ 0 := by rw [sin_two_pi, sub_zero]; positivity
  have positive : 0 < B / (2 * π - sin (2 * π)) / g := by
    rw [sin_two_pi, sub_zero]
    positivity
  have slope := (hasDerivAt_id' (2 * π)).sub (hasDerivAt_sin (2 * π))
  have rate := (((hasDerivAt_const (2 * π) B).div slope nonzero).div_const g).sqrt positive.ne'
  unfold cycloidTimeFactor
  simpa [cos_two_pi, Pi.sub_apply] using rate

theorem risingTimeDerivatives (gravity : 0 < g) (across : 0 < B) :
    HasDerivAt (risingArchTime g B) (cycloidTimeFactor g B (2 * π)) (2 * π) ∧
    HasDerivAt (risingDropTime g B) (-cycloidTimeFactor g B (2 * π)) (2 * π) := by
  have factor := factorDerivative gravity across
  have depth := (((hasDerivAt_id' (2 * π)).div_const 2).sin.const_mul 2).mul factor
  have slope := (hasDerivAt_id' (2 * π)).mul factor
  constructor
  · rw [mul_zero, add_zero, one_mul] at slope
    exact slope
  · rw [mul_zero, add_zero, show 2 * π / 2 = π by ring, cos_pi] at depth
    norm_num at depth
    exact depth

end
end Zorich.MathematicalAnalysis2.Chapter10
