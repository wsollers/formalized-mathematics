import Zorich.MathematicalAnalysis2.Chapter09.GlobalContinuity
import Zorich.MathematicalAnalysis1.AppendixB.Roots
import Zorich.MathematicalAnalysis1.AppendixB.Rates

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Function
open Zorich.MathematicalAnalysis1 Zorich.MathematicalAnalysis1.AppendixB

variable {f : ℝ → ℝ} {a b r x : ℝ}

-- PDF 55:23–29. Bisection finds a zero, and positive derivative
-- makes it unique. Record the midpoint error at the same time.
theorem p055_l26 (order : a ≤ b) (positive : ∀ t ∈ Icc a b, 0 < deriv f t)
    (opposite : f a * f b < 0) :
    let intervals := fun n : ℕ => (Chapter04.halve f)^[n] (a,b)
    ∃ r ∈ Icc a b, f r = 0 ∧ (∀ y ∈ Icc a b, f y = 0 → y = r) ∧
      ∀ n, |((intervals n).1 + (intervals n).2)/2 - r| ≤ (b-a)/2 * (1/2:ℝ)^n := by
  intro intervals
  have continuous : ContinuousOn f (Icc a b) := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (positive t ht).ne').continuousAt.continuousWithinAt
  obtain ⟨r, inside, zero, error⟩ := p588_l34 order continuous opposite
  have increasing := strictMonoOn_of_deriv_pos (convex_Icc a b) continuous
    (fun t ht => positive t (interior_subset ht))
  exact ⟨r, inside, zero, fun y hy value => increasing.injOn hy inside
    (value.trans zero.symm), error⟩

-- PDF 55:30–37. The abscissa where the tangent meets the axis.
theorem p055_l31 (positive : 0 < deriv f x) (y : ℝ) :
    f x + deriv f x * (y-x) = 0 ↔ y = NewtonStep f x :=
  p588_l43 positive.ne' y

-- PDF 55:38–42 and PDF 56:4–7. Recurrence (9.25).
theorem p055_l38 (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    let u := fun i : ℕ => (NewtonStep f)^[i] x
    u (n+1) = u n - (deriv f (u n))⁻¹ * f (u n) := by
  intro u
  change (NewtonStep f)^[n+1] x = _
  rw [iterate_succ_apply']
  simp only [u, NewtonStep, p588_l45, div_eq_mul_inv, mul_comm]

-- PDF 55:43–44. On [1/4,2] use the indicated convex quadratic.
-- At its first escaping iterate, the tangent to a second branch
-- sends us directly back to the initial point.
def cyclingExample (x : ℝ) := if x < 33/16 then x^2 - 1 else x - 1/4

theorem example_9_7_3_obstruction :
    let f := cyclingExample
    let u := fun n : ℕ => (NewtonStep f)^[n] (1/4)
    ConvexOn ℝ (Icc (1/4) 2) f ∧ (∀ t ∈ Icc (1/4) 2, 0 < deriv f t) ∧
      f (1/4) * f 2 < 0 ∧ f 1 = 0 ∧ (1/4 : ℝ) ∈ Icc (1/4 : ℝ) 2 ∧
      u 1 ∉ Icc (1/4) 2 ∧ ¬ Monotone u ∧ ¬ Antitone u ∧ ¬ ∃ z, Tendsto u atTop (𝓝 z) := by
  intro f u
  have derivative (t : ℝ) (small : t < 33/16) : deriv f t = 2*t := by
    have rate : HasDerivAt (fun y : ℝ => y^2 - 1) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    apply HasDerivAt.deriv (rate.congr_of_eventuallyEq _)
    filter_upwards [gt_mem_nhds small] with x hx
    exact if_pos hx
  have outside : deriv f (17/8) = 1 := by
    apply HasDerivAt.deriv (((hasDerivAt_id' ((17:ℝ)/8)).sub_const (1/4)).congr_of_eventuallyEq _)
    filter_upwards [lt_mem_nhds (show (33:ℝ)/16 < 17/8 by norm_num)] with x hx
    exact if_neg (not_lt.mpr hx.le)
  have first : NewtonStep f (1/4) = 17/8 := by
    unfold NewtonStep p588_l45
    rw [derivative _ (by norm_num)]
    norm_num [f, cyclingExample]
  have next : NewtonStep f (17/8) = 1/4 := by
    unfold NewtonStep p588_l45
    rw [outside]
    norm_num [f, cyclingExample]
  have cycle (n : ℕ) : u (n+1) = NewtonStep f (u n) := iterate_succ_apply' _ n _
  have alternating (n : ℕ) : u (2*n) = 1/4 ∧ u (2*n+1) = 17/8 := by
    induction n with
    | zero => exact ⟨rfl, first⟩
    | succ n previous =>
      have even : u (2*(n+1)) = 1/4 := by
        rw [show 2*(n+1) = (2*n+1)+1 by omega, cycle, previous.2, next]
      exact ⟨even, by rw [cycle, even, first]⟩
  have second : u 2 = 1/4 := (alternating 1).1
  refine ⟨?_, ?_, by norm_num [f, cyclingExample], by norm_num [f, cyclingExample],
    by norm_num, ?_, ?_, ?_, ?_⟩
  · have square : ConvexOn ℝ univ (fun t : ℝ => t^2) := Even.convexOn_pow even_two
    apply ((square.subset (subset_univ _) (convex_Icc _ _)).sub (concaveOn_const 1
      (convex_Icc _ _))).congr
    intro t inside
    exact (if_pos (show t < 33/16 by linarith [inside.2])).symm
  · intro t inside
    rw [derivative t (by linarith [inside.2])]
    linarith [inside.1]
  · rw [show u 1 = 17/8 from first]
    norm_num
  · intro increasing
    have impossible := increasing (show 1 ≤ (2:ℕ) by decide)
    rw [show u 1 = 17/8 from first, second] at impossible
    norm_num at impossible
  · intro decreasing
    have impossible := decreasing (show 0 ≤ (1:ℕ) by decide)
    rw [show u 1 = 17/8 from first, show u 0 = 1/4 from rfl] at impossible
    norm_num at impossible
  rintro ⟨z, limit⟩
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by dsimp; omega) tendsto_id
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp even
  have left := limit.comp even
  have right := limit.comp odd
  simp only [comp_def, fun n => (alternating n).1] at left
  simp only [comp_def, fun n => (alternating n).2] at right
  have firstValue : (1/4 : ℝ) = z := tendsto_nhds_unique tendsto_const_nhds left
  have otherValue : (17/8 : ℝ) = z := tendsto_nhds_unique tendsto_const_nhds right
  linarith

-- PDF 55:31–44. Start on the right of the root as in Fig. 9.3.
theorem example_9_7_3_corrected (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (root : r ∈ Icc a b)
    (zero : f r = 0) (start : x ∈ Icc r b) :
    let u := fun n : ℕ => (NewtonStep f)^[n] x
    (∀ n, u n ∈ Icc r x ∧ 0 < deriv f (u n) ∧ u (n+1) ≤ u n) ∧
      Tendsto u atTop (𝓝 r) := by
  have inside : Icc r x ⊆ Icc a b := Icc_subset_Icc root.1 start.2
  exact p588_l37_corrected start.1 zero (positive r root)
    (convex.subset inside (convex_Icc _ _))
    (fun t ht => differentiableAt_of_deriv_ne_zero (positive t (inside ht)).ne')

-- PDF 56:3. The first two tangent intercepts in the figure.
theorem figure_9_3 (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (root : r ∈ Icc a b)
    (zero : f r = 0) (start : x ∈ Icc r b) :
    let x₁ := NewtonStep f x
    let x₂ := NewtonStep f x₁
    r ≤ x₂ ∧ x₂ ≤ x₁ ∧ x₁ ≤ x ∧ f x + deriv f x * (x₁-x) = 0 ∧
      f x₁ + deriv f x₁ * (x₂-x₁) = 0 := by
  intro x₁ x₂
  have steps := (example_9_7_3_corrected convex positive root zero start).1
  exact ⟨(steps 2).1.1, (steps 1).2.2, (steps 0).2.2,
    (p055_l31 (steps 0).2.1 _).mpr rfl, (p055_l31 (steps 1).2.1 _).mpr rfl⟩

-- PDF 55:45–49. With a positive start the power iteration stays
-- positive and converges even if it starts below the radical.
theorem p055_l45 (k : ℕ) (hk : 0 < k) (ha : 0 < a) (hx : 0 < x) :
    let u := fun n : ℕ => (NewtonStep (fun z => z^k - a))^[n] x
    (∀ n, 0 < u n ∧ u (n+1) = u n - ((u n)^k - a) / (k * (u n)^(k-1))) ∧
      Tendsto u atTop (𝓝 (a^((k:ℝ)⁻¹))) := by
  intro u
  obtain ⟨steps, limit⟩ := p589_l05 k hk ha hx
  refine ⟨fun n => ⟨(steps n).1, ?_⟩, limit⟩
  have rate : HasDerivAt (fun z : ℝ => z^k - a) (k * (u n)^(k-1)) (u n) :=
    (hasDerivAt_pow k (u n)).sub_const a
  change (NewtonStep (fun z => z^k - a))^[n+1] x = _
  rw [iterate_succ_apply']
  change u n - ((u n)^k - a) / deriv (fun z => z^k - a) (u n) = _
  rw [rate.deriv]

-- PDF 55:50–52. The square-root iteration.
theorem p055_l50 (ha : 0 < a) (hx : 0 < x) :
    let u := fun n : ℕ => (NewtonStep (fun z => z^2 - a))^[n] x
    (∀ n, u (n+1) = (1/2) * (u n + a/u n)) ∧ Tendsto u atTop (𝓝 (Real.sqrt a)) := by
  obtain ⟨steps, limit⟩ := p589_l05 2 (by decide) ha hx
  exact ⟨fun n => by simpa [show (2 : ℝ)-1 = 1 by norm_num] using (steps n).2,
    by simpa [Real.sqrt_eq_rpow, one_div] using limit⟩

abbrev UniqueZeroByBisection := @p055_l26
abbrev TangentMeetsAxis := @p055_l31
abbrev NewtonRecursion := p055_l38
abbrev NewtonTwoCycle := example_9_7_3_obstruction
abbrev NewtonFromRightOfRoot := @example_9_7_3_corrected
abbrev FirstTwoNewtonTangents := @figure_9_3
abbrev NewtonPowerIteration := @p055_l45
abbrev NewtonSquareRootIteration := @p055_l50

end
end Zorich.MathematicalAnalysis2.Chapter09
