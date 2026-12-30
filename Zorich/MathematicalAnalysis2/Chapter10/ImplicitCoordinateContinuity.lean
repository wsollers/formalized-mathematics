import Zorich.MathematicalAnalysis2.Chapter10.CoordinateImplicitFunctionTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology Set Metric

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- PDF 120:45–48, order zero. Compare the two fixed points as
-- in the base case of the general proposition, using the estimate
-- on coordinate segments established for (10.104).
theorem coordinateContinuityOnSmallBall {p : E m × E n} {F : E m × E n → E n}
    {B : E m × E n → E n →L[ℝ] E n} {W : Set (E m × E n)}
    {U : Set (E m)} {f : E m → E n}
    (domain : IsOpen W) (base : p ∈ W) (continuous : ContinuousOn F W)
    (axes : scalarPartialsNear p F B) (columns : ContinuousAt B p)
    (invertible : B p ∈ invertibleOperators ℝ (E n) (E n))
    (first : U ∈ 𝓝 p.1) (zeros : ∀ x ∈ U, F (x,f x) = 0)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) :
    ∃ r > 0, ball p.1 r ⊆ U ∧ ContinuousOn f (ball p.1 r) := by
  obtain ⟨C, left, _⟩ := invertible
  obtain ⟨s, positive, contraction⟩ := coordinateContraction axes columns left
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  have near : ∀ᶠ x in 𝓝 p.1, x ∈ U ∧ (x,f x) ∈ W ∧
      x ∈ ball p.1 s ∧ f x ∈ closedBall p.2 s := by
    filter_upwards [first, along (domain.mem_nhds base), ball_mem_nhds _ positive,
      into (closedBall_mem_nhds _ positive)] with x member point parameter image
    exact ⟨member, point, parameter, image⟩
  obtain ⟨r, radius, points⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r, radius, fun _ hx => (points hx).1, ?_⟩
  intro x hx
  obtain ⟨member, interiorPoint, _, inside⟩ := points hx
  -- Hold f(x) fixed. The error of this trial point at parameter t
  -- tends to zero, and bounds half the distance between the fixed points.
  have slice : ContinuousAt (fun t => F (t,f x)) x :=
    (continuous.continuousAt (domain.mem_nhds interiorPoint)).comp
      (f := fun t => (t,f x)) (continuousAt_id.prodMk continuousAt_const)
  have small : Tendsto (fun t => ‖C (F (t, f x))‖) (𝓝 x) (𝓝 0) := by
    have tends := (C.continuous.continuousAt.comp (f := fun t => F (t,f x)) slice).norm.tendsto
    simpa only [Function.comp_apply, zeros x member, map_zero, norm_zero] using tends
  apply Metric.continuousWithinAt_iff.mpr
  intro ε pos
  obtain ⟨δ, valid, error⟩ := Metric.tendsto_nhds_nhds.mp small (ε / 2) (half_pos pos)
  refine ⟨δ, valid, ?_⟩
  intro t ht close
  obtain ⟨admissible, _, parameter, image⟩ := points ht
  have estimate := contraction t parameter _ inside _ image
  rw [zeros t admissible, map_zero, sub_zero] at estimate
  have triangle := dist_triangle (f t) (f x - C (F (t,f x))) (f x)
  rw [dist_eq_norm (f x - C (F (t,f x))), sub_right_comm, sub_self, zero_sub, norm_neg] at triangle
  have tiny := error close
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at tiny
  linarith

end Zorich.MathematicalAnalysis2.Chapter10
