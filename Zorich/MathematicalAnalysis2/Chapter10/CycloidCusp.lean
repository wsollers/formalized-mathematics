import Zorich.MathematicalAnalysis2.Chapter10.CycloidSecants

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

-- PDF 111:23–24. A wheel of radius a rolls along x = 0. After
-- rotation by t its center has advanced by the signed length a·t,
-- and the radius vector originally pointing to the origin is
-- (−a cos t, −a sin t).
theorem descentCycloidRolling (a t : ℝ) :
    descentCycloid a t = (a, a * t) + (-a * Real.cos t, -a * Real.sin t) ∧
    (-a * Real.cos t) ^ 2 + (-a * Real.sin t) ^ 2 = a ^ 2 := by
  constructor
  · ext <;> simp only [descentCycloid, Prod.fst_add, Prod.snd_add] <;> ring
  rw [mul_pow, mul_pow, neg_sq, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

-- The ordinary cusp criterion is zero velocity with linearly
-- independent second and third derivatives. In our coordinates
-- verticality means that horizontal over vertical displacement
-- tends to zero along secants through the origin.
def ordinaryVerticalCusp (r : ℝ → ℝ × ℝ) : Prop :=
  r 0 = (0, 0) ∧ HasDerivAt r 0 0 ∧
    (∃ u v : ℝ × ℝ, HasDerivAt (deriv r) u 0 ∧ HasDerivAt (deriv (deriv r)) v 0 ∧
      u.1 * v.2 - u.2 * v.1 ≠ 0) ∧
    Tendsto (fun t => (r t).2 / (r t).1) (𝓝[≠] (0 : ℝ)) (𝓝 0)

theorem descentCycloidCusp {a : ℝ} (scale : 0 < a) :
    ordinaryVerticalCusp (descentCycloid a) := by
  let velocity := fun t => (a * Real.sin t, a * (1 - Real.cos t))
  let acceleration := fun t => (a * Real.cos t, a * Real.sin t)
  have first (t : ℝ) : HasDerivAt (descentCycloid a) (velocity t) t := by
    have depth := ((Real.hasDerivAt_cos t).const_sub 1).const_mul a
    rw [neg_neg] at depth
    exact depth.prodMk (((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)).const_mul a)
  have second (t : ℝ) : HasDerivAt velocity (acceleration t) t := by
    have horizontal := ((Real.hasDerivAt_cos t).const_sub 1).const_mul a
    rw [neg_neg] at horizontal
    exact ((Real.hasDerivAt_sin t).const_mul a).prodMk horizontal
  have third : HasDerivAt acceleration (0, a) 0 := by
    have value := ((Real.hasDerivAt_cos 0).const_mul a).prodMk
      ((Real.hasDerivAt_sin 0).const_mul a)
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, mul_one] using value
  have zero : velocity 0 = 0 := by simp [velocity]
  refine ⟨by simp [descentCycloid], zero ▸ first 0, ?_, cycloidVerticalSecants scale⟩
  rw [show deriv (descentCycloid a) = velocity from funext fun t => (first t).deriv,
    show deriv velocity = acceleration from funext fun t => (second t).deriv]
  refine ⟨acceleration 0, (0, a), second 0, third, ?_⟩
  simp [acceleration, scale.ne']

-- The actual descent is a portion of this cycloid. The cusp
-- concerns its two-sided extension through the release point.
theorem p111_l23 {x₁ g B : ℝ} {f : differentiableCurves 0 x₁}
    (gravity : 0 < g) (down : 0 < x₁) (separate : 0 ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le 0 B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le 0 B) f) :
    ∃ a : ℝ, 0 < a ∧ ordinaryVerticalCusp (descentCycloid a) ∧
      2 * descentAngle f 0 = 0 ∧ ∀ s ∈ arcInterval f,
        (depthByArc f s, horizontalByArc f s) = descentCycloid a (2 * descentAngle f s) := by
  obtain ⟨a, scale, initial, coordinates⟩ := formula_10_92 gravity down separate fixed extremum
  exact ⟨a, scale, descentCycloidCusp scale, initial, coordinates⟩

abbrev VerticalCuspAtRelease := @p111_l23

end
end Zorich.MathematicalAnalysis2.Chapter10
