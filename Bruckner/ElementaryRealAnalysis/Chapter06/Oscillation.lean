import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter06.OscillationCoreExample
import Mathlib.Topology.Instances.EReal.Lemmas

/-! §6.7–6.7.1. The point itself contributes to the oscillation, unlike
the deleted-neighborhood limits of §5.3. Exercises 6.7.3–4 are separate. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter OscillationBounds
open Chapter04 (GloballyBoundedOn)
open Chapter05 (RealCharacteristic)
open scoped ENNReal Topology

noncomputable section

theorem p400_l12 {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hf : Chapter05.MonotonicOn f I) (hx : x ∈ interior I) :
    0 < OscillationWithin f I x ↔ Chapter05.JumpAt f I x :=
  pos_iff_ne_zero.trans ((theorem_6_25 (f := f) (interior_subset hx)).not.symm.trans
    (Chapter05.p357_l25_corrected hf hx).2.2)

abbrev PositiveOscillationDetectsMonotonicInteriorJumps := @p400_l12

/-- Theorem 6.25 cannot use the values of an arbitrary extension outside `I`. -/
theorem theorem_6_25_endpoint :
    ∃ f : ℝ → ℝ, ContinuousWithinAt f (Icc 0 1) 0 ∧ OscillationWithin f univ 0 ≠ 0 := by
  let f := RealCharacteristic (Iio 0)
  have hz : f 0 = 0 := indicator_of_notMem (show (0 : ℝ) ∉ Iio 0 from fun h => lt_irrefl _ (mem_Iio.mp h)) _
  refine ⟨f, ?_, ?_⟩
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_ hz
    exact fun y hy => indicator_of_notMem (show y ∉ Iio 0 from hy.1.not_gt) _
  · intro hw
    have hc := (theorem_6_25 (f := f) (mem_univ (0 : ℝ))).mpr hw
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
    obtain ⟨y, hl, hr⟩ := exists_between (neg_neg_of_pos hδ)
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hr]
      linarith
    have hy : f y = 1 := indicator_of_mem (show y ∈ Iio 0 from hr) _
    have h := hb (mem_univ y) hd
    rw [hy, hz, Real.dist_eq, sub_zero, abs_one] at h
    exact lt_irrefl _ h

abbrev EndpointContinuityIgnoresOutsideExtension := theorem_6_25_endpoint

theorem exercise_6_7_1 {f : ℝ → ℝ} {I : Set ℝ} (h : GloballyBoundedOn f I) :
    OscillationOn f I = ENNReal.ofReal (sSup (f '' I) - sInf (f '' I)) := by
  obtain ⟨M, hM⟩ := h
  apply Real.ediam_eq
  apply (Metric.isBounded_Icc (-M) M).subset
  rintro _ ⟨x, hx, rfl⟩
  exact abs_le.mp (hM x hx)

abbrev BoundedOscillationIsSupremumMinusInfimum := @exercise_6_7_1

private abbrev spike := RealCharacteristic {0}

private theorem spike_range (y : ℝ) : spike y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : y ∈ ({0} : Set ℝ)
  · have he : spike y = 1 := indicator_of_mem h _
    rw [he]
    exact ⟨zero_le_one, le_rfl⟩
  · have he : spike y = 0 := indicator_of_notMem h _
    rw [he]
    exact ⟨le_rfl, zero_le_one⟩

private theorem spike_bound (I : Set ℝ) : OscillationOn spike I ≤ 1 := by
  have hs : spike '' I ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨y, _, rfl⟩
    exact spike_range y
  simpa only [Real.ediam_Icc, sub_zero, ENNReal.ofReal_one] using Metric.ediam_mono hs

private theorem spike_at_zero : OscillationWithin spike univ 0 = 1 := by
  refine le_antisymm ((le_interval spike univ 0 zero_lt_one).trans (spike_bound _)) ?_
  refine le_iInf₂ fun δ hδ => ?_
  obtain ⟨y, hy, hlt⟩ := exists_between hδ
  have h₀ : (0 : ℝ) ∈ univ ∩ Ioo (0 - δ) (0 + δ) := ⟨mem_univ _, center_mem 0 hδ⟩
  have hym : y ∈ univ ∩ Ioo (0 - δ) (0 + δ) := ⟨mem_univ _, by linarith, by linarith⟩
  have hb := pair_le spike h₀ hym
  have hz : spike 0 = 1 := indicator_of_mem (mem_singleton (0 : ℝ)) _
  have he : spike y = 0 := indicator_of_notMem (show y ∉ ({0} : Set ℝ) from hy.ne') _
  rwa [hz, he, edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one] at hb

/-- A unit spike at zero is invisible in both deleted limits. -/
theorem exercise_6_7_2 :
    ∃ f : ℝ → ℝ, GloballyBoundedOn f univ ∧ OscillationWithin f univ 0 = 1 ∧
      limsup (fun y => (f y : EReal)) (𝓝[≠] (0 : ℝ)) = 0 ∧
      liminf (fun y => (f y : EReal)) (𝓝[≠] (0 : ℝ)) = 0 ∧
      (OscillationWithin f univ 0 : EReal) ≠
        limsup (fun y => (f y : EReal)) (𝓝[≠] (0 : ℝ)) -
        liminf (fun y => (f y : EReal)) (𝓝[≠] (0 : ℝ)) := by
  haveI : NeBot (𝓝[≠] (0 : ℝ)) := neBot_of_le (nhdsLT_le_nhdsNE (0 : ℝ))
  have ht : Tendsto spike (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    exact (indicator_of_notMem (show y ∉ ({0} : Set ℝ) from hy) _).symm
  have he : Tendsto (fun y => (spike y : EReal)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    EReal.tendsto_coe.mpr ht
  refine ⟨spike, ⟨1, fun y _ => ?_⟩, spike_at_zero, he.limsup_eq, he.liminf_eq, ?_⟩
  · rw [abs_of_nonneg (spike_range y).1]
    exact (spike_range y).2
  · rw [spike_at_zero, EReal.coe_ennreal_one, he.limsup_eq, he.liminf_eq,
      EReal.sub_self EReal.zero_ne_top EReal.zero_ne_bot]
    exact one_ne_zero

abbrev PuncturedExtremeLimitsMissBoundedSpike := exercise_6_7_2

/-- If the proof keeps only the weak pair bound with β = γ, another
point of the same interval may have oscillation exactly γ. -/
theorem exercise_6_7_5_weak :
    ∃ (f : ℝ → ℝ) (x δ : ℝ), 0 < δ ∧ OscillationWithin f univ x < 1 ∧
      (∀ u ∈ Ioo (x - δ) (x + δ), ∀ v ∈ Ioo (x - δ) (x + δ), |f u - f v| ≤ 1) ∧
      ∃ y ∈ Ioo (x - δ) (x + δ), OscillationWithin f univ y = 1 := by
  refine ⟨spike, 1, 2, zero_lt_two, ?_, ?_, 0, by norm_num [mem_Ioo], spike_at_zero⟩
  · have hc : ContinuousAt spike 1 := by
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      exact (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)).mono fun y hy =>
        indicator_of_notMem (show y ∉ ({0} : Set ℝ) from hy) _
    exact (p400_l20 (I := univ) hc.continuousWithinAt).trans_lt zero_lt_one
  · intro u _ v _
    obtain ⟨hu, hu'⟩ := spike_range u
    obtain ⟨hv, hv'⟩ := spike_range v
    exact abs_le.mpr ⟨by linarith, by linarith⟩

abbrev WeakPairBoundAllowsThresholdEquality := exercise_6_7_5_weak

/-- β provides slack after taking a supremum. It can be omitted if
one chooses the interval with its *diameter* strictly below γ. -/
theorem exercise_6_7_5 {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {γ : ℝ≥0∞}
    (h : OscillationWithin f I x < γ) :
    ∃ δ : ℝ, 0 < δ ∧ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) < γ ∧
      ∀ y ∈ Ioo (x - δ) (x + δ), OscillationWithin f I y < γ := by
  obtain ⟨δ, hδ, hb⟩ := interval_lt_iff.mp h
  refine ⟨δ, hδ, hb, fun y hy => ?_⟩
  obtain ⟨_, _, _, _, h₁, h₂⟩ := p402_l24 f I hδ hy
  exact (h₁.trans h₂).trans_lt hb

abbrev StrictLocalDiameterNeedsNoIntermediateThreshold := @exercise_6_7_5

end

end Bruckner.ElementaryRealAnalysis.Chapter06
