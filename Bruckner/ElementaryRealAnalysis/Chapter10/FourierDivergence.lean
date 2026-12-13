import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierConvolution
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierKernels
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierOrthogonal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! §§10.8.2–10.8.3. The obstruction is not a jump at the seam. On the
circle, bounded test functions give arbitrarily large partial sums at a
prescribed point. Baire first imposes this at every rational point for
one function; continuity of its partial sums gives residual divergence.
Here “large” refers to category, not to positive measure. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Real Set Chapter08
open scoped Topology

private def pulse (n : ℕ) (t : ℝ) : ℝ :=
  2 * |sin (t / 2)| * DirichletKernel n t

private theorem pulseContinuous (n : ℕ) : Continuous (pulse n) :=
  (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const (2 : ℝ))).abs).mul (exercise_10_8_6_a n).1

private theorem pulsePeriodic (n : ℕ) : Function.Periodic (pulse n) (2 * π) := by
  intro t
  unfold pulse
  rw [show (t + 2 * π) / 2 = t / 2 + π by ring, sin_add_pi, abs_neg,
    (exercise_10_8_6_a n).2 t]

private theorem pulseEven (n : ℕ) : Function.Even (pulse n) := by
  intro t
  unfold pulse
  rw [neg_div, sin_neg, abs_neg, exercise_10_8_6_b n t]

private theorem pulseBound (n : ℕ) (t : ℝ) : |pulse n t| ≤ 1 := by
  unfold pulse
  rw [exercise_10_8_6_d]
  by_cases h : sin (t / 2) = 0
  · simp [h]
  rw [if_neg h, abs_mul, abs_mul, abs_abs, abs_div, abs_mul,
    mul_div_cancel₀ _ (mul_ne_zero (abs_pos.mpr two_ne_zero).ne' (abs_pos.mpr h).ne')]
  exact abs_sin_le_one _

/-- Multiplication by the test function produces half-integer sine modes
on the positive half-period. Their integrals have no cancellation. -/
private theorem pulseModes (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    (pulse n t + pulse n (-t)) * DirichletKernel n t =
      ∑ j ∈ Finset.range (2 * n + 1), sin (((j : ℝ) + 1 / 2) * t) := by
  have hs : 0 < sin (t / 2) :=
    sin_pos_of_pos_of_lt_pi (half_pos ht.1) ((half_lt_self ht.1).trans ht.2)
  have hd : 2 * sin (t / 2) * DirichletKernel n t = sin (((n : ℝ) + 1 / 2) * t) := by
    rw [exercise_10_8_6_d, if_neg hs.ne', mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs.ne')]
  have he : pulse n t = sin (((n : ℝ) + 1 / 2) * t) := by
    unfold pulse
    rw [abs_of_pos hs, hd]
  rw [pulseEven n t, he]
  apply mul_left_cancel₀ (show 2 * sin (t / 2) ≠ 0 by positivity)
  calc
    _ = 2 * sin (((n : ℝ) + 1 / 2) * t) * (2 * sin (t / 2) * DirichletKernel n t) := by ring
    _ = 1 - cos (((2 * n + 1 : ℕ) : ℝ) * t) := by
      rw [hd, two_mul_sin_mul_sin, sub_self, cos_zero,
        show ((n : ℝ) + 1 / 2) * t + ((n : ℝ) + 1 / 2) * t =
          ((2 * n + 1 : ℕ) : ℝ) * t by push_cast; ring]
    _ = ∑ j ∈ Finset.range (2 * n + 1),
        (cos ((j : ℝ) * t) - cos (((j + 1 : ℕ) : ℝ) * t)) := by
      rw [Finset.sum_range_sub' (fun j : ℕ => cos (j * t)), Nat.cast_zero, zero_mul, cos_zero]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [two_mul_sin_mul_sin, Nat.cast_succ,
        show t / 2 - ((j : ℝ) + 1 / 2) * t = -(j * t) by ring,
        show t / 2 + ((j : ℝ) + 1 / 2) * t = ((j : ℝ) + 1) * t by ring, cos_neg]

private theorem pulseIntegral (n : ℕ) :
    (∫ t in (0 : ℝ)..π, (pulse n t + pulse n (-t)) * DirichletKernel n t) =
      ∑ j ∈ Finset.range (2 * n + 1), (1 / ((j : ℝ) + 1 / 2)) := by
  let w (j : ℕ) (t : ℝ) := sin (((j : ℝ) + 1 / 2) * t)
  have hw (j : ℕ) : Continuous (w j) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  calc
    _ = ∫ t in (0 : ℝ)..π, ∑ j ∈ Finset.range (2 * n + 1), w j t :=
      intervalIntegral.integral_congr_Ioo_of_le pi_pos.le (fun _ ht => pulseModes n ht)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (f := w) (fun j _ => (hw j).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold w
      rw [intervalIntegral.integral_comp_mul_left sin (show (j : ℝ) + 1 / 2 ≠ 0 by positivity),
        integral_sin, mul_zero, cos_zero,
        show ((j : ℝ) + 1 / 2) * π = j * π + π / 2 by ring,
        cos_add_pi_div_two, sin_nat_mul_pi, neg_zero, sub_zero, smul_eq_mul, mul_one]
      simp only [one_div]

private theorem largePulse (M : ℝ) :
    ∃ n : ℕ, π * M < ∫ t in (0 : ℝ)..π,
      (pulse n t + pulse n (-t)) * DirichletKernel n t := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (π * M)))
  refine ⟨n, ?_⟩
  rw [pulseIntegral]
  refine (hn (2 * n + 1) (by omega)).trans_le (Finset.sum_le_sum fun j _ => ?_)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private abbrev CircleData := C(AddCircle (2 * π), ℝ)

private def onLine (g : CircleData) (t : ℝ) : ℝ := g (t : AddCircle (2 * π))

private theorem lineContinuous (g : CircleData) : Continuous (onLine g) :=
  g.continuous.comp (AddCircle.continuous_mk' (2 * π))

private theorem linePeriodic (g : CircleData) : Function.Periodic (onLine g) (2 * π) :=
  fun t => congrArg g (AddCircle.coe_add_period (2 * π) t)

private def integrand (x : ℝ) (n : ℕ) (g : CircleData) (t : ℝ) : ℝ :=
  (onLine g (x + t) + onLine g (x - t)) * DirichletKernel n t

private theorem integrandContinuous (x : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (integrand x n)) := by
  have hc : Continuous (fun t : ℝ => (t : AddCircle (2 * π))) :=
    AddCircle.continuous_mk' _
  have he : Continuous (fun p : CircleData × ℝ => p.1) := continuous_fst
  have ha : Continuous (fun p : CircleData × ℝ => x + p.2) := continuous_const.add continuous_snd
  have hs : Continuous (fun p : CircleData × ℝ => x - p.2) := continuous_const.sub continuous_snd
  exact ((he.eval (hc.comp ha)).add (he.eval (hc.comp hs))).mul
      ((exercise_10_8_6_a n).1.comp continuous_snd)

private theorem projectionIntegral (g : CircleData) (n : ℕ) (x : ℝ) :
    π * FourierPartial (onLine g) n x = ∫ t in (0 : ℝ)..π, integrand x n g t :=
  (theorem_8_17_value (dirichletRiemannIntegrals
    (p533_l42 (neg_lt_self pi_pos) (lineContinuous g).continuousOn) (linePeriodic g) n x).2).2

private theorem projectionContinuous (x : ℝ) (n : ℕ) :
    Continuous (fun g : CircleData => FourierPartial (onLine g) n x) := by
  have he (g : CircleData) :
      FourierPartial (onLine g) n x = (1 / π) * ∫ t in (0 : ℝ)..π, integrand x n g t :=
    (exercise_10_8_5 (p533_l42 (neg_lt_self pi_pos) (lineContinuous g).continuousOn)
      (linePeriodic g) n x).2
  simp_rw [he]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := integrand x n) (integrandContinuous x n) 0 π)

private theorem projectionAdd (g h : CircleData) (r x : ℝ) (n : ℕ) :
    FourierPartial (onLine (g + r • h)) n x =
      FourierPartial (onLine g) n x + r * FourierPartial (onLine h) n x := by
  have he : integrand x n (g + r • h) =
      fun t => integrand x n g t + r * integrand x n h t := by
    funext t
    simp only [integrand, onLine, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hc (u : CircleData) : Continuous (integrand x n u) :=
    (integrandContinuous x n).uncurry_left u
  apply mul_left_cancel₀ pi_ne_zero
  rw [mul_add π (FourierPartial (onLine g) n x), mul_left_comm π r, projectionIntegral, projectionIntegral, projectionIntegral,
    he, intervalIntegral.integral_add (f := integrand x n g) (g := fun t => r * integrand x n h t) ((hc g).intervalIntegrable _ _)
      ((continuous_const.mul (hc h)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]

private theorem largeProjection (x M : ℝ) :
    ∃ (g : CircleData) (n : ℕ), ‖g‖ ≤ 1 ∧ M < FourierPartial (onLine g) n x := by
  obtain ⟨n, hn⟩ := largePulse M
  have hp : Function.Periodic (fun t => pulse n (t - x)) (2 * π) := by
    intro t
    change pulse n (t + 2 * π - x) = pulse n (t - x)
    rw [show t + 2 * π - x = t - x + 2 * π by ring, pulsePeriodic n (t - x)]
  have hc : Continuous (fun t : ℝ => pulse n (t - x)) :=
    (pulseContinuous n).comp (continuous_id.sub continuous_const)
  let g : CircleData := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have hg (t : ℝ) : onLine g t = pulse n (t - x) := hp.lift_coe t
  refine ⟨g, n, (g.norm_le zero_le_one).mpr ?_, (mul_lt_mul_iff_right₀ pi_pos).mp ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    change ‖onLine g t‖ ≤ 1
    rw [hg, Real.norm_eq_abs]
    exact pulseBound n _
  · rw [projectionIntegral]
    have he : integrand x n g =
        fun t => (pulse n t + pulse n (-t)) * DirichletKernel n t := by
      funext t
      unfold integrand
      rw [hg, hg, add_sub_cancel_left, show x - t - x = -t by ring]
    rwa [he]

private abbrev exceeding (x : ℝ) (k : ℕ) : Set CircleData :=
  ⋃ n : ℕ, {g | (k : ℝ) < |FourierPartial (onLine g) n x|}

private theorem exceedingOpen (x : ℝ) (k : ℕ) : IsOpen (exceeding x k) :=
  isOpen_iUnion fun n => isOpen_lt continuous_const (projectionContinuous x n).abs

private theorem exceedingDense (x : ℝ) (k : ℕ) : Dense (exceeding x k) := by
  refine Metric.dense_iff.mpr fun g ε hε => ?_
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨h, n, hb, hn⟩ := largeProjection x (2 * (k : ℝ) / r)
  by_cases hg : (k : ℝ) < |FourierPartial (onLine g) n x|
  · exact ⟨g, Metric.mem_ball_self hε, mem_iUnion.mpr ⟨n, hg⟩⟩
  refine ⟨g + r • h, ?_, mem_iUnion.mpr ⟨n, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hb).trans_lt (half_lt_self hε)
  · change (k : ℝ) < |FourierPartial (onLine (g + r • h)) n x|
    rw [projectionAdd]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    have h₁ := (abs_le.mp (le_of_not_gt hg)).1
    have h₂ := (div_lt_iff₀ hr).mp hn
    linarith

theorem p655_l31 :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2 * π) ∧ f (-π) = f π ∧
      ∀ᶠ x in residual ℝ, (∀ M : ℝ, ∃ n : ℕ, M < |FourierPartial f n x|) ∧
        ∀ l : ℝ, ¬ Tendsto (fun n => FourierPartial f n x) atTop (𝓝 l) := by
  let U (i : ℚ × ℕ) := exceeding (i.1 : ℝ) i.2
  obtain ⟨g, hg⟩ := (dense_iInter_of_isOpen (f := U)
    (fun i => exceedingOpen _ _) (fun i => exceedingDense _ _)).nonempty
  let f := onLine g
  have hp : Function.Periodic f (2 * π) := linePeriodic g
  have he : f (-π) = f π := by
    simpa only [show -π + 2 * π = π by ring] using (hp (-π)).symm
  let V (k : ℕ) := ⋃ n : ℕ, {x : ℝ | (k : ℝ) < |FourierPartial f n x|}
  have ho (k : ℕ) : IsOpen (V k) :=
    isOpen_iUnion fun n => isOpen_lt continuous_const
      (p653_l26 (CosineCoeff f) (SineCoeff f) n).abs
  have hd (k : ℕ) : Dense (V k) := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
    rintro _ ⟨q, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hg (q, k))
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hV : (⋂ k, V k) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun k => residual_of_dense_open (ho k) (hd k)
  refine ⟨f, lineContinuous g, hp, he, ?_⟩
  filter_upwards [hV] with x hx
  have hu (M : ℝ) : ∃ n : ℕ, M < |FourierPartial f n x| := by
    obtain ⟨k, hk⟩ := exists_nat_gt M
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    exact ⟨n, hk.trans hn⟩
  refine ⟨hu, fun l hl => ?_⟩
  obtain ⟨B, hB⟩ := hl.abs.bddAbove_range
  obtain ⟨n, hn⟩ := hu B
  exact (not_lt_of_ge (hB (mem_range_self n))) hn

abbrev ContinuousPeriodicFourierSumsDivergeOnAResidualSet := p655_l31

theorem p654_l34 :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2 * π) ∧ f (-π) = f π ∧
      (∃ x ∈ Ioo (-π) π, ∀ l : ℝ, ¬ Tendsto (fun n => FourierPartial f n x) atTop (𝓝 l)) ∧
      (∀ g, ¬ Chapter09.PointwiseLimitOn (FourierPartial f) g (Icc (-π) π)) ∧
      (∀ g, ¬ Chapter09.UniformLimitOn (FourierPartial f) g (Icc (-π) π)) := by
  obtain ⟨f, hc, hp, he, hd⟩ := p655_l31
  have hd' : {x | ∀ l : ℝ, ¬ Tendsto (fun n => FourierPartial f n x) atTop (𝓝 l)} ∈ residual ℝ :=
    hd.mono fun _ h => h.2
  obtain ⟨x, hx, hdiv⟩ := (dense_of_mem_residual hd').inter_open_nonempty
    (Ioo (-π) π) isOpen_Ioo (Set.nonempty_Ioo.mpr (neg_lt_self pi_pos))
  have hx' : x ∈ Icc (-π) π := Ioo_subset_Icc_self hx
  exact ⟨f, hc, hp, he, ⟨x, hx, hdiv⟩, fun g hg => hdiv (g x) (hg x hx'),
    fun g hg => hdiv (g x) (hg.tendsto_at hx')⟩

abbrev FourierAssociationNeedNotBePointwiseOrUniformEquality := p654_l34

end Bruckner.ElementaryRealAnalysis.Chapter10
