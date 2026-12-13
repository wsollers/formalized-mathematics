import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyProperties
import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyInequalities
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! §8.3, Properties 8.8–8.9. The indefinite integral starts at zero;
only strictly increasing endpoints use Definition 8.2. Reversed increments
are negatives of forward ones. The derivative at each endpoint is inward. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Filter Set
open scoped Topology

noncomputable section

variable {a b x y h : ℝ} {f F D : ℝ → ℝ}

abbrev p521_l44 (f : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, f t

abbrev IndefiniteIntegral := p521_l44

theorem p521_l44_value (hf : ContinuousOn f (Icc a b)) :
    IndefiniteIntegral f a a = 0 ∧
    ∀ x ∈ Ioc a b, HasCauchyIntegral f a x (IndefiniteIntegral f a x) :=
  ⟨intervalIntegral.integral_same, fun _ hx =>
    p518_l23 hx.1 (hf.mono (Icc_subset_Icc le_rfl hx.2))⟩

abbrev IndefiniteIntegralValuesAndInitialZero := @p521_l44_value

private theorem forwardIncrement (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    IndefiniteIntegral f a y - IndefiniteIntegral f a x = ∫ t in x..y, f t := by
  rcases hxy.eq_or_lt with rfl | hxy
  · rw [sub_self, intervalIntegral.integral_same]
  rcases hx.1.eq_or_lt with rfl | hax
  · simp only [IndefiniteIntegral, p521_l44, intervalIntegral.integral_same, sub_zero]
  exact sub_eq_of_eq_add' (theorem_8_4 hax hxy (hf.mono (Icc_subset_Icc le_rfl hy.2))).symm

private theorem orientedIncrement (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IndefiniteIntegral f a y - IndefiniteIntegral f a x = ∫ t in x..y, f t := by
  rcases le_total x y with hxy | hyx
  · exact forwardIncrement hf hx hy hxy
  rw [intervalIntegral.integral_symm y x, ← forwardIncrement hf hy hx hyx, neg_sub]

theorem p521_l51 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b)
    (hy : x + h ∈ Icc a b) :
    IndefiniteIntegral f a (x + h) - IndefiniteIntegral f a x - h * f x =
      ∫ t in x..x + h, f t - f x := by
  rw [orientedIncrement hf hx hy, intervalIntegral.integral_sub
    (hf.mono (uIcc_subset_Icc hx hy)).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]

abbrev IndefiniteIntegralIncrementErrorIdentity := @p521_l51

theorem p522_l05_max (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IsGreatest ((fun t => |f t - f x|) '' uIcc x y)
      (sSup ((fun t => |f t - f x|) '' uIcc x y)) := by
  have hc : ContinuousOn (fun t => |f t - f x|) (uIcc x y) :=
    ((hf.mono (uIcc_subset_Icc hx hy)).sub continuousOn_const).abs
  exact (isCompact_uIcc.image_of_continuousOn hc).isGreatest_sSup (nonempty_uIcc.image _)

abbrev MaximumDeviationOnTheIncrementIsAttained := @p522_l05_max

private theorem signedErrorBound (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b)
    (hy : x + h ∈ Icc a b) :
    |IndefiniteIntegral f a (x + h) - IndefiniteIntegral f a x - h * f x| ≤
      sSup ((fun t => |f t - f x|) '' uIcc x (x + h)) * |h| := by
  have hm := p522_l05_max hf hx hy
  have hc : ContinuousOn (fun t => f t - f x) (uIcc x (x + h)) :=
    (hf.mono (uIcc_subset_Icc hx hy)).sub continuousOn_const
  rw [p521_l51 hf hx hy]
  rcases lt_trichotomy x (x + h) with hxy | he | hyx
  · rw [uIcc_of_le hxy.le] at hc hm ⊢
    have he := exercise_8_3_1 hxy hc hm
    rw [add_sub_cancel_left] at he
    rwa [abs_of_pos (show 0 < h by linarith)]
  · simp [show h = 0 by linarith]
  · rw [uIcc_of_ge hyx.le] at hc hm ⊢
    have he := exercise_8_3_1 hyx hc hm
    rw [show x - (x + h) = -h by ring] at he
    rwa [intervalIntegral.integral_symm (x + h) x, abs_neg, abs_of_neg (show h < 0 by linarith)]

theorem p522_l05 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ico a b)
    (hh : 0 < h) (hb : x + h ≤ b) :
    |IndefiniteIntegral f a (x + h) - IndefiniteIntegral f a x - h * f x| ≤
      h * sSup ((fun t => |f t - f x|) '' Icc x (x + h)) := by
  have hxy : x ≤ x + h := le_add_of_nonneg_right hh.le
  have he := signedErrorBound (h := h) hf (Ico_subset_Icc_self hx) ⟨hx.1.trans hxy, hb⟩
  rwa [uIcc_of_le hxy, abs_of_pos hh, mul_comm _ h] at he

abbrev RightIncrementBoundByLengthTimesMaximum := @p522_l05

theorem p522_l12 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ico a b)
    (hh : 0 < h) (hb : x + h ≤ b) :
    |(IndefiniteIntegral f a (x + h) - IndefiniteIntegral f a x) / h - f x| ≤
      sSup ((fun t => |f t - f x|) '' Icc x (x + h)) := by
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr hh.ne')).mp
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hh.ne', mul_comm (f x),
    abs_of_pos hh, mul_comm _ h]
  exact p522_l05 hf hx hh hb

abbrev RightQuotientBoundByMaximumDeviation := @p522_l12

theorem p522_l21_within (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    Tendsto (fun y => sSup ((fun t => |f t - f x|) '' uIcc x y)) (𝓝[Icc a b] x) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf x hx).tendsto ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyδ
  obtain ⟨t, ht, he⟩ := (p522_l05_max hf hx hy).1
  have htx : dist t x < δ := by
    rw [dist_comm t x]
    exact (Real.dist_left_le_of_mem_uIcc ht).trans_lt ((dist_comm x y).trans_lt hyδ)
  change dist (sSup ((fun t => |f t - f x|) '' uIcc x y)) 0 < ε
  rw [← he, Real.dist_eq, sub_zero, abs_abs, ← Real.dist_eq]
  exact hd (uIcc_subset_Icc hx hy ht) htx

abbrev MaximumDeviationVanishesWithinTheInterval := @p522_l21_within

theorem p522_l21 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ico a b) :
    Tendsto (fun h => sSup ((fun t => |f t - f x|) '' Icc x (x + h))) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (p522_l21_within hf (Ico_subset_Icc_self hx)) ε hε
  refine ⟨min δ (b - x), lt_min hδ (sub_pos.mpr hx.2), ?_⟩
  intro h hh hdist
  have hh' : 0 < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh', lt_min_iff] at hdist
  have hxy : x ≤ x + h := le_add_of_nonneg_right hh'.le
  have hy : x + h ∈ Icc a b := ⟨hx.1.trans hxy, by linarith [hdist.2]⟩
  change dist (sSup ((fun t => |f t - f x|) '' Icc x (x + h))) 0 < ε
  rw [← uIcc_of_le hxy]
  exact hd hy (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh']; exact hdist.1)

abbrev RightIncrementMaximumDeviationTendsToZero := @p522_l21

theorem p522_l22 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ico a b) :
    HasDerivWithinAt (IndefiniteIntegral f a) (f x) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (p522_l21 hf hx) ε hε
  filter_upwards [Ioo_mem_nhdsGT hx.2, Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ)] with y hy hyδ
  have hh : 0 < y - x := sub_pos.mpr hy.1
  have he := p522_l12 hf hx hh (by rw [add_sub_cancel]; exact hy.2.le)
  have hm := hd (show y - x ∈ Ioi 0 from hh) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]
    linarith [hyδ.2])
  change dist (sSup ((fun t => |f t - f x|) '' Icc x (x + (y - x)))) 0 < ε at hm
  rw [Real.dist_eq, sub_zero] at hm
  rw [Real.dist_eq, slope_def_field]
  rw [add_sub_cancel] at he hm
  exact he.trans_lt ((le_abs_self _).trans_lt hm)

abbrev RightDerivativeOfTheIndefiniteIntegral := @p522_l22

theorem p522_l23 (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioc a b) :
    HasDerivWithinAt (IndefiniteIntegral f a) (f x) (Iio x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx' := Ioc_subset_Icc_self hx
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (p522_l21_within hf hx') ε hε
  filter_upwards [Ioo_mem_nhdsLT hx.1, Ioo_mem_nhdsLT (sub_lt_self x hδ)] with y hy hyδ
  have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2.le.trans hx.2⟩
  have hm := hd hy' (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy.2)]
    linarith [hyδ.1])
  rw [Real.dist_eq, sub_zero] at hm
  have he := signedErrorBound (h := y - x) hf hx' (by rw [add_sub_cancel]; exact hy')
  rw [add_sub_cancel] at he
  refine lt_of_le_of_lt ?_ ((le_abs_self _).trans_lt hm)
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne))).mp
  rw [Real.dist_eq, ← abs_mul, slope_def_field, sub_mul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hy.2.ne), mul_comm (f x)]
  exact he

abbrev LeftDerivativeOfTheIndefiniteIntegral := @p522_l23

theorem theorem_8_8 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (IndefiniteIntegral f a) (f x) (Icc a b) x := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hax
  · exact (p522_l22 hf ⟨le_rfl, hab⟩).Ici_of_Ioi.mono Icc_subset_Ici_self
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact (p522_l23 hf ⟨hab, le_rfl⟩).Iic_of_Iio.mono Icc_subset_Iic_self
  have hl := (p522_l23 hf ⟨hax, hxb.le⟩).Iic_of_Iio
  have hr := (p522_l22 hf ⟨hax.le, hxb⟩).Ici_of_Ioi
  exact (hl.union hr).mono fun y _ => le_total y x

abbrev DifferentiationOfTheIndefiniteIntegral := @theorem_8_8

section IntegralOfDerivative

variable {n : ℕ} {u t : ℕ → ℝ}

theorem p522_l31 (hab : a < b) (hc : ContinuousOn D (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (u t : ℕ → ℝ), IntervalPartition a b n u →
      MeshBelow n u δ → TagsOn n u t →
        |TaggedSum D n u t - (∫ x in a..b, D x)| < ε :=
  (continuous_hasRiemannIntegral hab hc).2 ε hε

abbrev AllFineDerivativeSumsApproximateTheIntegral := @p522_l31

theorem p522_l36 (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x)
    (hp : IntervalPartition a b n u) :
    ∃ t : ℕ → ℝ, TagsOn n u t ∧ ∀ i < n,
      t i ∈ Ioo (u i) (u (i + 1)) ∧ F (u (i + 1)) - F (u i) = D (t i) * (u (i + 1) - u i) := by
  have cell (i : ℕ) (hi : i < n) :
      ∃ z ∈ Ioo (u i) (u (i + 1)), F (u (i + 1)) - F (u i) = D z * (u (i + 1) - u i) := by
    have hs := cellSubset hp hi
    have hc : ContinuousOn F (Icc (u i) (u (i + 1))) :=
      fun z hz => ((hd z (hs hz)).mono hs).continuousWithinAt
    have hd' (z : ℝ) (hz : z ∈ Ioo (u i) (u (i + 1))) : HasDerivAt F (D z) z :=
      ((hd z (hs (Ioo_subset_Icc_self hz))).mono hs).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
    obtain ⟨z, hz, he⟩ := Chapter07.theorem_7_20 (hp.2.2.2 i hi) hc
      (fun z hz => (hd' z hz).differentiableAt.differentiableWithinAt)
    rw [(hd' z hz).deriv] at he
    exact ⟨z, hz, ((eq_div_iff (sub_ne_zero.mpr (hp.2.2.2 i hi).ne')).mp he).symm⟩
  choose! t ht he using cell
  exact ⟨t, fun i hi => Ioo_subset_Icc_self (ht i hi), fun i hi => ⟨ht i hi, he i hi⟩⟩

abbrev MeanValueTagsForEveryCell := @p522_l36

theorem p522_l40 (hp : IntervalPartition a b n u)
    (he : ∀ i < n, F (u (i + 1)) - F (u i) = D (t i) * (u (i + 1) - u i)) :
    F b - F a = (∑ i ∈ Finset.range n, (F (u (i + 1)) - F (u i))) ∧
      (∑ i ∈ Finset.range n, (F (u (i + 1)) - F (u i))) = TaggedSum D n u t := by
  constructor
  · rw [Finset.sum_range_sub (fun i => F (u i)), hp.2.2.1, hp.2.1]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [he i (Finset.mem_range.mp hi), mul_comm]

abbrev EndpointChangeTelescopesToTheDerivativeSum := @p522_l40

theorem p523_l04 (hab : a < b) (hc : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x) {ε : ℝ} (hε : 0 < ε) :
    |F b - F a - (∫ x in a..b, D x)| < ε := by
  obtain ⟨δ, hδ, h⟩ := p522_l31 hab hc hε
  obtain ⟨r, v, hp, hm⟩ := Chapter05.p344_l24 hab hδ
  obtain ⟨s, ht, he⟩ := p522_l36 hd hp
  obtain ⟨h₁, h₂⟩ := p522_l40 (F := F) (D := D) (t := s) hp (fun i hi => (he i hi).2)
  rw [h₁, h₂]
  exact h r v s hp hm ht

abbrev EndpointChangeWithinEveryPositiveTolerance := @p523_l04

theorem theorem_8_9 (hab : a < b) (hc : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x) :
    (∫ x in a..b, D x) = F b - F a := by
  by_contra hne
  exact (lt_irrefl _) (p523_l04 hab hc hd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))

abbrev IntegralOfAContinuousDerivative := @theorem_8_9

end IntegralOfDerivative

theorem p521_l42 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    {n : ℕ → ℕ} {u t : ℕ → ℕ → ℝ} (hp : ∀ k, IntervalPartition a b (n k) (u k))
    (hm : ∀ k, MeshBelow (n k) (u k) (1 / ((k : ℝ) + 1)))
    (ht : ∀ k, TagsOn (n k) (u k) (t k)) :
    Tendsto (fun k => TaggedSum f (n k) (u k) (t k)) atTop (𝓝 (F b - F a)) := by
  rw [← theorem_8_9 hab hf hd]
  exact p519_l05 hab hf hp hm ht

abbrev EvaluateTaggedSumLimitsByAnAntiderivative := @p521_l42

end

end Bruckner.ElementaryRealAnalysis.Chapter08
