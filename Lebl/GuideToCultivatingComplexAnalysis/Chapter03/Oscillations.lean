import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Real Filter Set
open scoped Topology ContDiff

/-- At zero, the difference quotient is bounded by |x| independently
of the phase. No regularity is required of the oscillating factor. -/
lemma sineSqueeze (u : ℝ → ℝ) :
    HasDerivAt (fun x => x^2 * sin (u x)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have small : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).abs
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ small
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ne : x ≠ 0 := hx
  rw [slope_def_field, Real.norm_eq_abs]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  rw [show x ^ 2 * sin (u x) / x = x * sin (u x) by field_simp, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

private lemma reciprocalSineDerivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => sin (1/y)) (cos (1/x) * (-(1/x^2))) x := by
  simpa [neg_div] using (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx).sin)

private def phaseSample (θ : ℝ) (n : ℕ) : ℝ := (θ + n * (2 * π))⁻¹

private lemma phaseSample_limit (θ : ℝ) : Tendsto (phaseSample θ) atTop (𝓝 0) := by
  have growing : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  exact (tendsto_atTop_add_const_left atTop θ growing).inv_tendsto_atTop

def firstWave (x : ℝ) := x^2 * sin (1/x)
def fasterWave (x : ℝ) := x^2 * sin (1/x^2)

/-- The derivative vanishes at zero. At the positive points where the
phase is 2π(n+1), its value is constantly −1. -/
theorem exercise_3_3_8_a :
    Differentiable ℝ firstWave ∧ ¬ContinuousAt (deriv firstWave) 0 := by
  have z : HasDerivAt firstWave 0 0 := sineSqueeze (fun x => 1/x)
  have d (x : ℝ) (hx : x ≠ 0) : HasDerivAt firstWave
      (2*x*sin (1/x) - cos (1/x)) x := by
    apply (((hasDerivAt_id' x).fun_pow 2).fun_mul (reciprocalSineDerivative hx)).congr_deriv
    simp; field_simp; ring
  constructor
  · intro x
    by_cases h : x = 0
    · exact h.symm ▸ z.differentiableAt
    exact (d x h).differentiableAt
  intro C
  have limit := C.tendsto.comp (phaseSample_limit (2*π))
  have values : deriv firstWave ∘ phaseSample (2*π) = fun _ => -1 := by
    funext n
    have p : 0 < phaseSample (2*π) n := by unfold phaseSample; positivity
    rw [Function.comp_apply,(d _ p.ne').deriv]
    simp [phaseSample, sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  rw [z.deriv, values] at limit
  have k : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds limit
  norm_num at k
abbrev DiscontinuousDerivative := exercise_3_3_8_a

theorem exercise_3_3_8_b :
    Differentiable ℝ fasterWave ∧ ∀ M : ℝ, ∃ x, M < |deriv fasterWave x| := by
  have d (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt fasterWave (2*x*sin (1/x^2) - 2/x*cos (1/x^2)) x := by
    have D := (hasDerivAt_id' x).fun_pow 2
    apply (D.fun_mul ((reciprocalSineDerivative (pow_ne_zero 2 hx)).comp (h := fun y : ℝ => y^2) x D)).congr_deriv
    simp; field_simp; ring
  constructor
  · intro x
    by_cases h : x = 0
    · subst x
      exact (sineSqueeze (fun y => 1/y^2)).differentiableAt
    exact (d _ h).differentiableAt
  intro M
  have t := (phaseSample_limit (2*π)).sqrt
  rw [Real.sqrt_zero] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (show 0 < 1/(|M|+1) by positivity))).exists
  let x := √(phaseSample (2*π) n)
  have p : 0 < phaseSample (2*π) n := by unfold phaseSample; positivity
  have q : 0 < x := sqrt_pos.mpr p
  have e : x^2 = phaseSample (2*π) n := sq_sqrt p.le
  have v := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp (show x < 1/(|M|+1) from hn)
  refine ⟨x,?_⟩
  rw [(d x q.ne').deriv,e]
  have s : sin (1/phaseSample (2*π) n) = 0 := by simp [phaseSample, sin_add_nat_mul_two_pi]
  have c : cos (1/phaseSample (2*π) n) = 1 := by simp [phaseSample, cos_add_nat_mul_two_pi]
  rw [s,c,mul_zero,mul_one,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2/x),
    lt_div_iff₀ q]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) q.le]
abbrev UnboundedDerivative := exercise_3_3_8_b

def rippleFamily (x t : ℝ) := t * sin (x/t)

theorem exercise_3_3_12 :
    Continuous (Function.uncurry rippleFamily) ∧
    (∀ t, ContDiff ℝ ∞ (fun x => rippleFamily x t)) ∧
    ¬ContinuousAt (fun p : ℝ × ℝ => deriv (fun x => rippleFamily x p.2) p.1) (0,0) := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,fun t => ?_,?_⟩
  · rintro ⟨x,t⟩
    by_cases h : t = 0
    · subst t
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε,hε,fun p hp => ?_⟩
      simp only [Function.uncurry,rippleFamily,zero_mul,Real.dist_eq,sub_zero,abs_mul]
      rw [Prod.dist_eq] at hp
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
        (by simpa [Real.dist_eq] using (max_lt_iff.mp hp).2)
    exact continuousAt_snd.mul (Real.continuous_sin.continuousAt.comp (continuousAt_fst.div continuousAt_snd h))
  · unfold rippleFamily
    simp only [div_eq_mul_inv]
    fun_prop
  intro c
  have D (t : ℝ) : deriv (fun x => rippleFamily x t) 0 = t*t⁻¹ := by
    simpa [rippleFamily,one_div] using
      ((((hasDerivAt_id' (0:ℝ)).div_const t).sin).const_mul t).deriv
  have t : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l := c.tendsto.comp ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds t)
  have j : Tendsto (fun t => deriv (fun x => rippleFamily x t) 0) (𝓝[≠] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [D,mul_inv_cancel₀ (show t ≠ 0 from ht)]
  have k : deriv (fun x => rippleFamily x 0) 0 = 1 := tendsto_nhds_unique l j
  simp [D] at k
abbrev JointContinuityWithoutJointPartial := exercise_3_3_12

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
