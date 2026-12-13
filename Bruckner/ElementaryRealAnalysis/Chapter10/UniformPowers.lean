import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Bruckner.ElementaryRealAnalysis.Chapter10.ConvergenceIntervals
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformExercisesAbel
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTests
import Mathlib.Topology.Order.Compact

/-! §§10.3–10.4.1. Absolute majorization works strictly inside the radius.
At a merely convergent endpoint, apply the uniform Abel test to ordered
prefixes, with the segment parameter running from zero to one on either side. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (PowerAbsolutely)
open Chapter09 (UniformSeriesOn FunctionPartialSum)
open scoped ENNReal Topology

variable {a : ℕ → ℝ} {c x y r ρ ρ₀ : ℝ} {D : Set ℝ}

abbrev AbsolutelyUniformOn (a : ℕ → ℝ) (c : ℝ) (D : Set ℝ) : Prop :=
  (∃ g, UniformSeriesOn (CenteredTerms a c) g D) ∧
  (∃ g, UniformSeriesOn (fun k x => |CenteredTerms a c k x|) g D) ∧
  ∀ x ∈ D, PowerAbsolutely a (x - c)

theorem p624_l18 (hr : 0 < SeriesRadius a) (hD : IsCompact D)
    (hi : ∀ x ∈ D, ENNReal.ofReal |x - c| < SeriesRadius a) :
    ∃ ρ ρ₀ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ ENNReal.ofReal ρ₀ < SeriesRadius a ∧
      ∀ x ∈ D, |x - c| < ρ := by
  have hm : ∃ M : ℝ, 0 ≤ M ∧ ENNReal.ofReal M < SeriesRadius a ∧ ∀ x ∈ D, |x - c| ≤ M := by
    rcases D.eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, by rwa [ENNReal.ofReal_zero], ?_⟩
      simp [h]
    · have hc : Continuous (fun x : ℝ => |x - c|) := (continuous_id.sub continuous_const).abs
      obtain ⟨x, hx, hmax⟩ := hD.exists_isMaxOn h hc.continuousOn
      exact ⟨|x - c|, abs_nonneg _, hi x hx, isMaxOn_iff.mp hmax⟩
  obtain ⟨M, hM, hMr, hb⟩ := hm
  obtain ⟨ρ, hρ, hlo, hhi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hMr
  obtain ⟨ρ₀, _, hlo', hhi'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hhi
  have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mp hlo
  exact ⟨ρ, ρ₀, hM.trans_lt hlt, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ).mp hlo',
    hhi', fun x hx => (hb x hx).trans_lt hlt⟩

abbrev TwoInteriorRadiiAroundACompactSet := @p624_l18

theorem p624_l20 (h₀ : 0 < ρ₀) (hr : ENNReal.ofReal ρ₀ < SeriesRadius a) :
    RootGrowth a = (SeriesRadius a)⁻¹ ∧ RootGrowth a < (ENNReal.ofReal ρ₀)⁻¹ ∧
      ∀ᶠ k : ℕ in atTop, |a k| ^ (1 / (k : ℝ)) < 1 / ρ₀ := by
  have he : RootGrowth a = (SeriesRadius a)⁻¹ := by
    rw [(definition_10_7_iff a).1, inv_inv]
  have hl : RootGrowth a < (ENNReal.ofReal ρ₀)⁻¹ := by
    rw [he]
    exact ENNReal.inv_lt_inv.mpr hr
  refine ⟨he, hl, ?_⟩
  rw [← ENNReal.ofReal_inv_of_pos h₀, ← one_div] at hl
  unfold RootGrowth p619_l09 at hl
  simpa only [ENNReal.coe_lt_ofReal, NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs] using
    eventually_lt_of_limsup_lt hl

abbrev CoefficientRootsEventuallyBelowReciprocalRadius := @p624_l20

theorem p624_l33 (hρ : 0 < ρ) (h₀ : ρ < ρ₀) (hr : ENNReal.ofReal ρ₀ < SeriesRadius a)
    (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x - c| ≤ ρ →
      |CenteredTerms a c k x| ≤ |a k| * ρ ^ k ∧ |a k| * ρ ^ k < (ρ / ρ₀) ^ k := by
  filter_upwards [(p624_l20 (hρ.trans h₀) hr).2.2, eventually_gt_atTop (0 : ℕ)] with k hk hn
  intro x hx
  change |a k * (x - c) ^ k| ≤ _ ∧ _
  rw [abs_mul, abs_pow]
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (abs_nonneg _), ?_⟩
  have hp := pow_lt_pow_left₀ hk (Real.rpow_nonneg (abs_nonneg _) _) hn.ne'
  simp only [one_div, Real.rpow_inv_natCast_pow (abs_nonneg (a k)) hn.ne'] at hp
  have hm := mul_lt_mul_of_pos_right hp (pow_pos hρ k)
  rwa [← mul_pow, mul_comm ρ₀⁻¹, ← div_eq_mul_inv] at hm

abbrev GeometricMajorantBeyondOneThreshold := @p624_l33

theorem p625_l04 (hρ : 0 < ρ) (h₀ : ρ < ρ₀) (hr : ENNReal.ofReal ρ₀ < SeriesRadius a) :
    Summable (fun k : ℕ => (ρ / ρ₀) ^ k) ∧ Summable (fun k => |a k| * ρ ^ k) := by
  have hg := summable_geometric_of_lt_one (div_nonneg hρ.le (hρ.trans h₀).le)
    ((div_lt_one₀ (hρ.trans h₀)).mpr h₀)
  refine ⟨hg, Summable.of_norm_bounded_eventually_nat hg ?_⟩
  filter_upwards [p624_l33 hρ h₀ hr 0] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le k))]
  exact (hk 0 (by simpa using hρ.le)).2.le

abbrev GeometricComparisonSummableIncludingInitialTerms := @p625_l04

private theorem uniformMajorant (hs : Summable (fun k => |a k| * r ^ k))
    (hb : ∀ x ∈ D, |x - c| ≤ r) : AbsolutelyUniformOn a c D := by
  have bound (k : ℕ) (x : ℝ) (hx : x ∈ D) : |CenteredTerms a c k x| ≤ |a k| * r ^ k := by
    change |a k * (x - c) ^ k| ≤ _
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb x hx) k) (abs_nonneg _)
  obtain ⟨hu, hv, _⟩ := Chapter09.p577_l36 (F := CenteredTerms a c) bound hs
  refine ⟨⟨_, hu⟩, ⟨_, hv⟩, fun x hx => ?_⟩
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => bound k x hx) hs

theorem p625_l12 (hρ : 0 < ρ) (h₀ : ρ < ρ₀) (hr : ENNReal.ofReal ρ₀ < SeriesRadius a)
    (hD : ∀ x ∈ D, |x - c| ≤ ρ) : AbsolutelyUniformOn a c D :=
  uniformMajorant (p625_l04 hρ h₀ hr).2 hD

abbrev UniformAbsoluteConvergenceThroughoutInteriorSubdisks := @p625_l12

theorem uniformCompactInterior (hr : 0 < SeriesRadius a) (hD : IsCompact D)
    (hi : ∀ x ∈ D, ENNReal.ofReal |x - c| < SeriesRadius a) :
    AbsolutelyUniformOn a c D := by
  obtain ⟨_, _, hρ, h₀, hlt, hb⟩ := p624_l18 hr hD hi
  exact p625_l12 hρ h₀ hlt fun x hx => (hb x hx).le

theorem theorem_10_9 (a : ℕ → ℝ) (c : ℝ) :
    (SeriesRadius a = 0 → ConvergenceSet a c = {c}) ∧
    (SeriesRadius a = ⊤ → ∀ u v : ℝ, AbsolutelyUniformOn a c (Icc u v)) ∧
    (∀ r : ℝ, 0 < r → SeriesRadius a = ENNReal.ofReal r →
      ∀ u v : ℝ, Icc u v ⊆ Ioo (c - r) (c + r) → AbsolutelyUniformOn a c (Icc u v)) := by
  refine ⟨(theorem_10_8 a c).1, ?_, ?_⟩
  · intro he u v
    exact uniformCompactInterior (a := a) (by rw [he]; exact ENNReal.zero_lt_top) isCompact_Icc
      fun _ _ => by rw [he]; exact ENNReal.ofReal_lt_top
  · intro r hr he u v h
    refine uniformCompactInterior (a := a) (by rw [he]; exact ENNReal.ofReal_pos.mpr hr)
      isCompact_Icc ?_
    intro x hx
    rw [he, ENNReal.ofReal_lt_ofReal_iff hr, abs_lt]
    exact ⟨by linarith [(h hx).1], by linarith [(h hx).2]⟩

abbrev RadiusTrichotomyWithUniformAbsoluteConvergence := theorem_10_9

theorem p625_l22 (hr : 0 ≤ r) (h : PowerAbsolutely a r ∨ PowerAbsolutely a (-r)) (c : ℝ) :
    AbsolutelyUniformOn a c (Icc (c - r) (c + r)) := by
  have hs := p621_l19 h r ⟨by linarith, le_rfl⟩
  simp only [PowerAbsolutely, Chapter03.PowerSeriesTerms, Chapter03.p193_l22,
    abs_mul, abs_pow, abs_of_nonneg hr] at hs
  refine uniformMajorant hs fun x hx => abs_le.mpr ?_
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

abbrev OneAbsoluteEndpointControlsTheFullClosedInterval := @p625_l22

theorem p626_l30 (a : ℕ → ℝ) (hy : y ∈ uIcc c x) :
    (y - c) / (x - c) ∈ Icc (0 : ℝ) 1 ∧
    ∀ k, CenteredTerms a c k y = CenteredTerms a c k x * ((y - c) / (x - c)) ^ k := by
  constructor
  · rcases mem_uIcc.mp hy with h | h
    · have hx := sub_nonneg.mpr (h.1.trans h.2)
      exact ⟨div_nonneg (sub_nonneg.mpr h.1) hx, div_le_one_of_le₀ (sub_le_sub_right h.2 c) hx⟩
    · have hx := sub_nonpos.mpr (h.1.trans h.2)
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h.2) hx,
        div_le_one_of_ge (sub_le_sub_right h.1 c) hx⟩
  · have he : (x - c) * ((y - c) / (x - c)) = y - c := by
      apply mul_div_cancel_of_imp'
      intro h
      rw [sub_eq_zero.mp h, uIcc_self, mem_singleton_iff] at hy
      exact sub_eq_zero.mpr hy
    intro k
    change a k * (y - c) ^ k = a k * (x - c) ^ k * _
    rw [mul_assoc, ← mul_pow, he]

abbrev RescaleEitherConvergenceSegmentToUnitPowers := @p626_l30

theorem p626_l33 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Antitone (fun k : ℕ => t ^ k) ∧ (∀ k : ℕ, |t ^ k| ≤ 1) ∧
      Tendsto (fun k : ℕ => t ^ k) atTop (𝓝 (if t = 1 then 1 else 0)) := by
  refine ⟨fun _ _ h => pow_le_pow_of_le_one ht.1 ht.2 h, fun k => ?_, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg ht.1 k)]
    exact pow_le_one₀ ht.1 ht.2
  · rcases ht.2.eq_or_lt with h | h
    · subst t
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [if_neg h.ne]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 h

abbrev UnitPowersAreBoundedAndDecreaseToTheirPointwiseLimit := @p626_l33

theorem p626_l31 (hx : x ∈ ConvergenceSet a c) :
    ∃ g, UniformSeriesOn (fun k t => CenteredTerms a c k x * t ^ k) g (Icc 0 1) := by
  obtain ⟨s, hs⟩ := hx
  have hu : UniformSeriesOn (fun k _ => CenteredTerms a c k x) (fun _ => s) (Icc 0 1) := by
    refine (Chapter09.definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hs ε hε)
    exact ⟨N, fun n hn _ _ => by simpa only [Real.dist_eq] using hN n hn⟩
  exact Chapter09.exercise_9_3_26 (B := fun k t => t ^ k) (M := 1) hu
    (fun t ht => Or.inr (p626_l33 ht).1) (fun k t ht => (p626_l33 ht).2.1 k)

abbrev UniformAbelConvergenceOnNormalizedSegment := @p626_l31

theorem p626_l34 (hx : x ∈ ConvergenceSet a c) :
    ∃ g, UniformSeriesOn (CenteredTerms a c) g (uIcc c x) := by
  obtain ⟨g, hg⟩ := p626_l31 hx
  let t := fun y : ℝ => (y - c) / (x - c)
  have hs : uIcc c x ⊆ t ⁻¹' Icc 0 1 := fun _ hy => (p626_l30 a hy).1
  have ht := (TendstoUniformlyOn.comp hg t).mono hs
  refine ⟨g ∘ t, TendstoUniformlyOn.congr ht (Eventually.of_forall fun n y hy => ?_)⟩
  change (∑ k ∈ Finset.range n, CenteredTerms a c k x * t y ^ k) =
    ∑ k ∈ Finset.range n, CenteredTerms a c k y
  exact Finset.sum_congr rfl fun k _ => ((p626_l30 a hy).2 k).symm

abbrev UniformConvergenceFromCenterToAnyConvergentPoint := @p626_l34

theorem uniformSegment {a : ℕ → ℝ} {c x : ℝ} (hx : x ∈ ConvergenceSet a c) :
    ∃ g, Chapter09.UniformSeriesOn (CenteredTerms a c) g (Set.uIcc c x) :=
  p626_l34 hx

theorem p626_l36 {u v : ℝ} (hu : u ∈ ConvergenceSet a c) (hv : v ∈ ConvergenceSet a c) :
    ∃ g, UniformSeriesOn (CenteredTerms a c) g (Icc u v) := by
  refine (Chapter09.theorem_9_14 ..).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (Chapter09.theorem_9_14 ..).mp (uniformSegment hu) ε hε
  obtain ⟨M, hM⟩ := (Chapter09.theorem_9_14 ..).mp (uniformSegment hv) ε hε
  refine ⟨max N M, fun m hm n hn y hy => ?_⟩
  rcases le_total y c with h | h
  · exact hN m ((le_max_left N M).trans hm) n hn y (mem_uIcc_of_ge hy.1 h)
  · exact hM m ((le_max_right N M).trans hm) n hn y (mem_uIcc_of_le h hy.2)

abbrev UniformBetweenConvergentEndpoints := @p626_l36

theorem theorem_10_10 (hr : 0 < r) (he : SeriesRadius a = ENNReal.ofReal r) (c : ℝ) :
    (ConvergenceSet a c = Icc (c - r) (c + r) →
      ∃ g, UniformSeriesOn (CenteredTerms a c) g (Icc (c - r) (c + r))) ∧
    (ConvergenceSet a c = Ioc (c - r) (c + r) → ∀ u ∈ Ioo (c - r) (c + r),
      ∃ g, UniformSeriesOn (CenteredTerms a c) g (Icc u (c + r))) ∧
    (ConvergenceSet a c = Ico (c - r) (c + r) → ∀ v ∈ Ioo (c - r) (c + r),
      ∃ g, UniformSeriesOn (CenteredTerms a c) g (Icc (c - r) v)) ∧
    (ConvergenceSet a c = Ioo (c - r) (c + r) → ∀ u v : ℝ,
      c - r < u → u < v → v < c + r → AbsolutelyUniformOn a c (Icc u v)) := by
  have hlt : c - r < c + r := by linarith
  refine ⟨fun h => p626_l36 ?_ ?_, fun h u hu => p626_l36 ?_ ?_,
    fun h v hv => p626_l36 ?_ ?_, ?_⟩
  · rw [h]; exact ⟨le_rfl, hlt.le⟩
  · rw [h]; exact ⟨hlt.le, le_rfl⟩
  · rw [h]; exact ⟨hu.1, hu.2.le⟩
  · rw [h]; exact ⟨hlt, le_rfl⟩
  · rw [h]; exact ⟨le_rfl, hlt⟩
  · rw [h]; exact ⟨hv.1.le, hv.2⟩
  · intro _ u v hl _ hu
    exact (theorem_10_9 a c).2.2 r hr he u v fun _ hx =>
      ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩

abbrev UniformConvergenceForAllFourEndpointPatterns := @theorem_10_10

theorem p627_l27 (hr : 0 < r) (he : SeriesRadius a = ENNReal.ofReal r) (c : ℝ) :
    ∃ f, RepresentsOn a c f (ConvergenceSet a c) ∧
      (c - r ∈ ConvergenceSet a c → RepresentsOn a c f (Ico (c - r) (c + r))) ∧
      (c + r ∈ ConvergenceSet a c → RepresentsOn a c f (Ioc (c - r) (c + r))) ∧
      (c - r ∈ ConvergenceSet a c → c + r ∈ ConvergenceSet a c →
        RepresentsOn a c f (Icc (c - r) (c + r))) := by
  obtain ⟨f, hf, _⟩ := p627_l19 a c
  have hi : Ioo (c - r) (c + r) ⊆ ConvergenceSet a c :=
    fun x hx => Chapter03.PowerAbsolutely.converges ((p619_l23 hr he c).1 x hx)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro hl x hx
    apply hf x
    rcases hx.1.eq_or_lt with h | h
    · rwa [← h]
    · exact hi ⟨h, hx.2⟩
  · intro hu x hx
    apply hf x
    rcases hx.2.eq_or_lt with h | h
    · rwa [h]
    · exact hi ⟨hx.1, h⟩
  · intro hl hu x hx
    exact hf x ((p619_l35 a c).out hl hu hx)

abbrev OneRepresentedFunctionIncludesEveryConvergentEndpoint := @p627_l27

theorem p628_l18 (a : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    Continuous (CenteredTerms a c k) :=
  continuous_const.mul ((continuous_id.sub continuous_const).pow k)

abbrev CenteredMonomialsAreContinuous := p628_l18

private theorem relativeInterval {D : Set ℝ} (hx : x ∈ D) :
    ∃ u ∈ D, ∃ v ∈ D, x ∈ Icc u v ∧ Icc u v ∈ 𝓝[D] x := by
  have hl : ∃ u ∈ D, u ≤ x ∧ Ici u ∈ 𝓝[D] x := by
    by_cases h : ∃ u ∈ D, u < x
    · obtain ⟨u, hu, hux⟩ := h
      exact ⟨u, hu, hux.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hux)⟩
    · exact ⟨x, hx, le_rfl, mem_of_superset self_mem_nhdsWithin fun y hy =>
        le_of_not_gt fun hyx => h ⟨y, hy, hyx⟩⟩
  have hu : ∃ v ∈ D, x ≤ v ∧ Iic v ∈ 𝓝[D] x := by
    by_cases h : ∃ v ∈ D, x < v
    · obtain ⟨v, hv, hxv⟩ := h
      exact ⟨v, hv, hxv.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxv)⟩
    · exact ⟨x, hx, le_rfl, mem_of_superset self_mem_nhdsWithin fun y hy =>
        le_of_not_gt fun hxy => h ⟨y, hy, hxy⟩⟩
  obtain ⟨u, hu', hux, hlu⟩ := hl
  obtain ⟨v, hv, hxv, huv⟩ := hu
  exact ⟨u, hu', v, hv, ⟨hux, hxv⟩, inter_mem hlu huv⟩

theorem theorem_10_11 {a : ℕ → ℝ} {c : ℝ} {f : ℝ → ℝ}
    (hf : RepresentsOn a c f (ConvergenceSet a c)) : ContinuousOn f (ConvergenceSet a c) := by
  intro x hx
  obtain ⟨u, hu, v, hv, hx', hnear⟩ := relativeInterval hx
  obtain ⟨g, hg⟩ := p626_l36 hu hv
  have h : UniformSeriesOn (CenteredTerms a c) f (Icc u v) := by
    refine TendstoUniformlyOn.congr_right hg fun y hy => ?_
    have hy' := hg.tendsto_at hy
    exact tendsto_nhds_unique hy' (hf y ⟨g y, hy'⟩)
  have hc := Chapter09.corollary_9_23 h fun k => (p628_l18 a c k).continuousOn
  exact (hc x hx').mono_of_mem_nhdsWithin hnear

abbrev RepresentedFunctionContinuousOnEntireConvergenceSet := @theorem_10_11

end Bruckner.ElementaryRealAnalysis.Chapter10
