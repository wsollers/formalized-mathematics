import Zorich.MathematicalAnalysis2.Chapter10.TaylorCoefficientUniqueness
import Mathlib.Topology.Instances.Irrational

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

-- The error coefficient is |h| at rational points and zero elsewhere.
def rationalError (h : ℝ) : ℝ := by
  classical
  exact if Irrational h then 0 else |h|

def rationalRemainder (n : ℕ) (h : ℝ) : ℝ :=
  ‖h‖ ^ n * rationalError h

private theorem rationalErrorLimit : Tendsto rationalError (𝓝 0) (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) positive] with h near
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at near
  by_cases irrational : Irrational h
  · simpa [rationalError, irrational] using positive
  simpa [rationalError, irrational, Real.dist_eq] using near

-- The value at a positive rational is nonzero, whereas the limit
-- through irrational points is zero.
private theorem rationalJump (n : ℕ) (q : ℚ) (positive : 0 < (q : ℝ)) :
    ¬ ContinuousAt (rationalRemainder n) (q : ℝ) := by
  classical
  intro regular
  let S := {x : ℝ | Irrational x}
  haveI : NeBot (𝓝[S] (q : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp (dense_irrational _)
  have through : Tendsto (rationalRemainder n) (𝓝[S] (q : ℝ)) (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have irrational : Irrational x := hx
    simp [rationalRemainder, rationalError, irrational]
  have zero := tendsto_nhds_unique (regular.tendsto.mono_left nhdsWithin_le_nhds) through
  have rational : ¬ Irrational (q : ℝ) := fun irrational => irrational.ne_rat q rfl
  rw [rationalRemainder, rationalError, if_neg rational, Real.norm_eq_abs, abs_of_pos positive] at zero
  exact (mul_pos (pow_pos positive n) positive).ne' zero

-- PDF 112:16–19. Supplied solution to §10.6.4 Problem 2(c).
-- An nth differential with n > 1 would require the first differential
-- on a whole neighborhood. The expansion only tests the center.
theorem exercise_10_6_2_c (n : ℕ) (order : 1 < n) :
    ∃ (f α : ℝ → ℝ), Tendsto α (𝓝 0) (𝓝 0) ∧
      (∀ h : ℝ, f (0 + h) = coefficientPolynomial
        (fun i => (0 : MultilinearMap ℝ (fun _ : Fin i => ℝ) ℝ)) n h + ‖h‖ ^ n * α h) ∧
      (0 : ℝ) ∉ (definition_10_5_1 ℝ univ f n).domain := by
  refine ⟨rationalRemainder n, rationalError, rationalErrorLimit, ?_, ?_⟩
  · intro h
    simp [coefficientPolynomial, rationalRemainder]
  intro top
  let F := definition_10_5_1 ℝ univ (rationalRemainder n)
  have lower (j : ℕ) (hj : j ≤ n) : 0 ∈ (F j).domain := by
    induction hj using Nat.decreasingInduction with
    | self => exact top
    | of_succ j _ next =>
      exact interior_subset (derivativeDomainInterior ℝ univ (rationalRemainder n) j next)
  have near := derivativeDomainInterior ℝ univ (rationalRemainder n) 1 (lower 2 order)
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp near)
  obtain ⟨q, lowerBound, upperBound⟩ := exists_rat_btwn positive
  have member : (q : ℝ) ∈ Metric.ball (0 : ℝ) r := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos lowerBound]
  have first : definition_10_3_1 univ (rationalRemainder n) (q : ℝ) ℝ := inside member
  exact rationalJump n q lowerBound (p079_l24 first)

abbrev TaylorExpansionDoesNotImplyHigherDifferentiability := exercise_10_6_2_c

end
end Zorich.MathematicalAnalysis2.Chapter10
