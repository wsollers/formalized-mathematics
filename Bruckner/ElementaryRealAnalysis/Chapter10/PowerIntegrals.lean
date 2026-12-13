import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegralExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.ConvergenceIntervals
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.UniformPowers

/-! §10.4.1–2. Integrate on the segment joining the center to the
evaluation point. Reverse the value, not the order of the series, when
the point is to the left. The endpoint in 10.12 is a conditional sum. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter Chapter08
open Chapter03 (OrderedSum)
open scoped Topology

variable {a : ℕ → ℝ} {c x : ℝ} {f : ℝ → ℝ}

theorem p629_l23 (a : ℕ → ℝ) (c x : ℝ) (k : ℕ) :
    (∫ t in c..x, CenteredTerms a c k t) = a k / (k + 1) * (x - c) ^ (k + 1) := by
  change (∫ t in c..x, a k * (t - c) ^ k) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ k) c, sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

abbrev IntegrateASingleCenteredPower := p629_l23

private theorem reverseOrderedIntegral {G : ℕ → ℝ → ℝ}
    (h : OrderedSum (fun k => ∫ t in x..c, G k t) (∫ t in x..c, f t)) :
    OrderedSum (fun k => ∫ t in c..x, G k t) (∫ t in c..x, f t) := by
  have he : (fun k => ∫ t in c..x, G k t) = fun k => (-1 : ℝ) * (∫ t in x..c, G k t) := by
    funext k
    rw [intervalIntegral.integral_symm x c, neg_one_mul]
  rw [he, intervalIntegral.integral_symm x c]
  simpa only [neg_one_mul] using Chapter03.theorem_3_9 h (-1)

theorem theorem_10_13 (hf : RepresentsOn a c f (ConvergenceSet a c))
    (hx : x ∈ ConvergenceSet a c) :
    OrientedRiemannIntegral f c x (∫ t in c..x, f t) ∧
      OrderedSum (fun k => a k / (k + 1) * (x - c) ^ (k + 1)) (∫ t in c..x, f t) := by
  have hs := (p619_l35 a c).uIcc_subset (p616_l28 a c).2 hx
  obtain ⟨g, hg⟩ := uniformSegment hx
  have hu : Chapter09.UniformSeriesOn (CenteredTerms a c) f (uIcc c x) :=
    hg.congr_right fun y hy => tendsto_nhds_unique (hg.tendsto_at hy) (hf y (hs hy))
  have hc := p628_l18 a c
  have he : (fun k => a k / (k + 1) * (x - c) ^ (k + 1)) =
      fun k => ∫ t in c..x, CenteredTerms a c k t := funext fun k => (p629_l23 a c x k).symm
  rw [he, OrientedRiemannIntegral, p492_l15]
  rcases lt_trichotomy c x with h | h | h
  · rw [uIcc_of_le h.le] at hu
    obtain ⟨hi, hv⟩ := Chapter09.corollary_9_30 h
      (fun k => p533_l42 h (hc k).continuousOn) hu
    rw [if_pos h]
    exact ⟨(riemannIntegral_iff hi).mpr rfl, hv⟩
  · subst x
    simp [OrderedSum, Chapter03.definition_3_6]
  · rw [uIcc_of_ge h.le] at hu
    obtain ⟨hi, hv⟩ := Chapter09.corollary_9_30 h
      (fun k => p533_l42 h (hc k).continuousOn) hu
    rw [if_neg h.not_gt, if_pos h]
    exact ⟨(riemannIntegral_iff hi).mpr (intervalIntegral.integral_symm c x).symm,
      reverseOrderedIntegral (G := CenteredTerms a c) (f := f) hv⟩

abbrev IntegrateAPowerSeriesThroughAnyConvergentEndpoint := @theorem_10_13

theorem example_10_14 :
    SeriesRadius (fun _ => 1) = 1 ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, (∫ t in (0 : ℝ)..x, 1 / (1 - t)) = -Real.log (1 - x) ∧
        OrderedSum (fun k => 1 / ((k : ℝ) + 1) * x ^ (k + 1)) (-Real.log (1 - x)) := by
  refine ⟨Chapter03.exercise_3_6_25_d.2.2.1, fun x hx => ?_⟩
  have hg : RepresentsOn (fun _ => 1) 0 (fun t => 1 / (1 - t))
      (ConvergenceSet (fun _ => 1) 0) := by
    rw [example_10_3]
    intro t ht
    change OrderedSum (fun k => 1 * (t - 0) ^ k) _
    simp only [one_mul, sub_zero]
    exact Chapter09.p591_l06 t ht
  have hm : x ∈ ConvergenceSet (fun _ => 1) 0 := by rwa [example_10_3]
  have hi := (Chapter09.p591_l14 hx).1
  refine ⟨hi, ?_⟩
  simpa only [sub_zero, hi] using (theorem_10_13 hg hm).2

abbrev TermwiseGeometricIntegralOnTheOpenInterval := example_10_14

theorem p628_l40_corrected :
    OrderedSum (fun k => (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log 2) :=
  (harmonicPowerTail _ _).mp example_10_4_endpoints.1

abbrev AlternatingLogarithmSeriesBeginsWithNegativeOne := p628_l40_corrected

theorem p628_l40_counterexample :
    ¬ OrderedSum (fun k => (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) (Real.log 2) := by
  intro h
  linarith [Chapter03.theorem_3_7 h p628_l40_corrected, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

abbrev PositiveLogTwoIsNotThePrintedEndpointSum := p628_l40_counterexample

theorem p628_l32_corrected (hx : x ∈ Ioo (-1 : ℝ) 1) :
    OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) :=
  (Chapter09.p591_l14 hx).2

abbrev PositiveCoefficientLogarithmSeriesHasNegativeLogSign := @p628_l32_corrected

theorem p628_l32_counterexample :
    ∃ x ∈ Ioo (-1 : ℝ) 1, ¬ OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1))
        (Real.log (1 - x)) := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨_, hx, fun h => ?_⟩
  have hn : Real.log (1 - 1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith [Chapter03.theorem_3_7 h (p628_l32_corrected hx)]

abbrev HalfRefutesThePrintedLogarithmIdentity := p628_l32_counterexample

theorem example_10_12 :
    ContinuousOn (fun x : ℝ => -Real.log (1 - x)) (Ico (-1) 1) ∧
    ∀ x ∈ Ico (-1 : ℝ) 1, OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1))
      (-Real.log (1 - x)) := by
  have hs (x : ℝ) (hx : x ∈ Ico (-1 : ℝ) 1) :
      OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) := by
    rcases hx.1.eq_or_lt with e | h
    · subst x
      simpa only [sub_neg_eq_add, one_add_one_eq_two] using p628_l40_corrected
    exact p628_l32_corrected ⟨h, hx.2⟩
  refine ⟨?_, hs⟩
  rw [← example_10_4.1]
  apply theorem_10_11
  intro x hx
  rw [example_10_4.1] at hx
  change OrderedSum (Chapter03.PowerSeriesTerms (RadiusExamples.InversePower 1) (x - 0)) _
  rw [sub_zero, harmonicPowerTail]
  exact hs x hx

abbrev LogarithmSeriesContinuousIncludingTheLeftEndpoint := example_10_12

theorem p630_l04 (hx : x ∈ Ico (-1 : ℝ) 1) :
    OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1)) (∫ t in (0 : ℝ)..x, 1 / (1 - t)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => 1 / t) 1, sub_zero,
    integral_one_div_of_pos (sub_pos.mpr hx.2) zero_lt_one, one_div, Real.log_inv]
  exact example_10_12.2 x hx

abbrev IntegratedGeometricIdentityExtendsThroughMinusOne := @p630_l04

end Bruckner.ElementaryRealAnalysis.Chapter10
