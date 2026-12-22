import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology

private def bent (x : ℝ) := x * |x|

private theorem firstSlope (x : ℝ) : HasDerivAt bent (2 * |x|) x := by
  rcases lt_trichotomy x 0 with negative | rfl | positive
  · rw [show 2 * |x| = 1 * |x| + x * (-1) by rw [abs_of_neg negative]; ring]
    exact (hasDerivAt_id' x).mul (hasDerivAt_abs_neg negative)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have limit : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) :=
      by simpa using (continuous_id.abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    apply limit.congr'
    filter_upwards [self_mem_nhdsWithin] with t nonzero
    simp [bent, smul_eq_mul, ← mul_assoc, show t ≠ 0 from nonzero]
  · rw [show 2 * |x| = 1 * |x| + x * 1 by rw [abs_of_pos positive]; ring]
    exact (hasDerivAt_id' x).mul (hasDerivAt_abs_pos positive)

private theorem secondSlope {x : ℝ} (away : x ≠ 0) :
    HasDerivAt (deriv bent) (2 * (SignType.sign x : ℝ)) x := by
  rw [show deriv bent = _ from funext fun y => (firstSlope y).deriv]
  exact (hasDerivAt_abs away).const_mul 2

theorem problem_9_3_109 :
    (∀ x, HasDerivAt bent 0 x ∨ (DifferentiableAt ℝ bent x ∧
      DifferentiableAt ℝ (deriv bent) x ∧ HasDerivAt (deriv (deriv bent)) 0 x)) ∧
    ¬ ∃ polynomial : Polynomial ℝ, ∀ x, polynomial.eval x = bent x := by
  constructor
  · intro x
    by_cases zero : x = 0
    · left; subst x; simpa using firstSlope 0
    right
    refine ⟨(firstSlope x).differentiableAt, (secondSlope zero).differentiableAt, ?_⟩
    apply (hasDerivAt_const x (2 * (SignType.sign x : ℝ))).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne zero with negative | positive
    · filter_upwards [gt_mem_nhds negative] with y below
      simp [(secondSlope below.ne).deriv, below, negative]
    · filter_upwards [lt_mem_nhds positive] with y above
      simp [(secondSlope above.ne').deriv, above, positive]
  · rintro ⟨polynomial, represents⟩
    have forced : polynomial = Polynomial.X ^ 2 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Ioi_infinite (0:ℝ)).mono
      intro x positive
      change polynomial.eval x = (Polynomial.X ^ 2 : Polynomial ℝ).eval x
      rw [represents, bent, abs_of_pos (show 0 < x from positive), Polynomial.eval_pow,
        Polynomial.eval_X, pow_two]
    have contradiction := represents (-1)
    norm_num [forced, bent] at contradiction
abbrev PointwiseVanishingAtExistingOrdersDoesNotImplyPolynomial := problem_9_3_109

end Wilansky.TopologyForAnalysis.Chapter09
