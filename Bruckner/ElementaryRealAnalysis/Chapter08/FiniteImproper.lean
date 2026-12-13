import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! §8.4. Only proper truncations are evaluated by the interval integral.
The limit relation also makes sense at a bounded endpoint (Exercise 8.4.6).
Definition 8.10 separately imposes the book's unboundedness hypothesis. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

def p527_l13 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ContinuousOn f (Ioc a b) ∧ a < b ∧
    Tendsto (fun t => ∫ x in t..b, f x) (𝓝[>] a) (𝓝 I)

abbrev HasCauchyLeftImproper := p527_l13

def p527_l07 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ x ∈ Ioo a (a + δ), M < |f x|

abbrev UnboundedFromRight := p527_l07

def definition_8_10 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  UnboundedFromRight f a ∧ HasCauchyLeftImproper f a b I

abbrev HasSingularLeftIntegral := definition_8_10

def p526_l36 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I, HasCauchyLeftImproper f a b I

abbrev CauchyLeftConverges := p526_l36

def p526_l39 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn f (Ioc a b) ∧ a < b ∧ ¬ CauchyLeftConverges f a b

abbrev CauchyLeftDiverges := p526_l39

def definition_8_10_absolute (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  CauchyLeftConverges f a b ∧ CauchyLeftConverges (fun x => |f x|) a b

abbrev CauchyLeftAbsolutelyConverges := definition_8_10_absolute

def exercise_8_4_1_limit (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ContinuousOn f (Ico a b) ∧ a < b ∧
    Tendsto (fun t => ∫ x in a..t, f x) (𝓝[<] b) (𝓝 I)

abbrev HasCauchyRightImproper := exercise_8_4_1_limit

def exercise_8_4_1_definition (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ x ∈ Ioo (b - δ) b, M < |f x|) ∧
    HasCauchyRightImproper f a b I

abbrev HasSingularRightIntegral := exercise_8_4_1_definition

def p527_l04 (f : ℝ → ℝ) (a c b I : ℝ) : Prop :=
  ∃ L R, HasCauchyRightImproper f a c L ∧ HasCauchyLeftImproper f c b R ∧ I = L + R

abbrev HasCauchyInteriorImproper := p527_l04

def exercise_8_4_2_definition (f : ℝ → ℝ) (a c b I : ℝ) : Prop :=
  (∀ u v : ℝ, u < c → c < v → ∀ M : ℝ,
    ∃ x ∈ Ioo u v, x ∈ Icc a b ∧ x ≠ c ∧ M < |f x|) ∧ HasCauchyInteriorImproper f a c b I

abbrev HasSingularInteriorIntegral := exercise_8_4_2_definition

def p527_l05 (f : ℝ → ℝ) (a c b I : ℝ) : Prop :=
  ∃ L R, HasCauchyLeftImproper f a c L ∧ HasCauchyRightImproper f c b R ∧ I = L + R

abbrev HasCauchyBothEndpoints := p527_l05

variable {f g : ℝ → ℝ} {a b c I J : ℝ}

theorem leftTruncation (hf : ContinuousOn f (Ioc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasCauchyIntegral f t b (∫ x in t..b, f x) :=
  (definition_8_2_iff ht.2
    (hf.mono fun _ hx => ⟨ht.1.trans_le hx.1, hx.2⟩)).2 rfl

theorem rightTruncation (hf : ContinuousOn f (Ico a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasCauchyIntegral f a t (∫ x in a..t, f x) :=
  (definition_8_2_iff ht.1
    (hf.mono fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩)).2 rfl

theorem definition_8_10_iff :
    HasSingularLeftIntegral f a b I ↔ UnboundedFromRight f a ∧ ContinuousOn f (Ioc a b) ∧
      a < b ∧ Tendsto (fun δ => ∫ x in (a + δ)..b, f x) (𝓝[>] 0) (𝓝 I) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    have ht : Tendsto (fun δ : ℝ => a + δ) (𝓝[>] 0) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [add_zero] using
          (tendsto_const_nhds (x := a)).add
            (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
              tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact lt_add_of_pos_right _ (mem_Ioi.mp hδ)
    exact h.comp ht
  · intro h
    have ht : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [sub_self] using
          (show Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) from
            tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (mem_Ioi.mp ht)
    simpa only [Function.comp_def, show ∀ t : ℝ, a + (t - a) = t by intro t; ring] using h.comp ht

abbrev CauchyLeftLimitByPositiveOffsets := @definition_8_10_iff

theorem leftPiece (hf : ContinuousOn f (Ioc a b)) {s t : ℝ}
    (hs : a < s) (hst : s ≤ t) (ht : t ≤ b) : IntervalIntegrable f volume s t :=
  ContinuousOn.intervalIntegrable_of_Icc hst
    (hf.mono fun _ hx => ⟨hs.trans_le hx.1, hx.2.trans ht⟩)

theorem leftLimitCongr (h : HasCauchyLeftImproper f a b I) (he : EqOn f g (Ioc a b)) :
    HasCauchyLeftImproper g a b I := by
  refine ⟨h.1.congr he.symm, h.2.1, h.2.2.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.2.1] with t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.2.le]
  exact fun _ hx => he ⟨ht.1.trans_le hx.1, hx.2⟩

theorem rightLimitCongr (h : HasCauchyRightImproper f a b I) (he : EqOn f g (Ico a b)) :
    HasCauchyRightImproper g a b I := by
  refine ⟨h.1.congr he.symm, h.2.1, h.2.2.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT h.2.1] with t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1.le]
  exact fun _ hx => he ⟨hx.1, hx.2.trans_lt ht.2⟩

theorem reflectLeftLimit (h : HasCauchyLeftImproper (fun x => f (-x)) (-b) (-a) I) :
    HasCauchyRightImproper f a b I := by
  have hc := h.1.comp (continuous_neg.continuousOn : ContinuousOn (fun x : ℝ => -x) (Ico a b))
    (show MapsTo (fun x => -x) (Ico a b) (Ioc (-b) (-a)) from
      fun _ hx => ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩)
  refine ⟨by simpa only [Function.comp_def, neg_neg] using hc, neg_lt_neg_iff.mp h.2.1, ?_⟩
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[<] b) (𝓝[>] (-b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto b).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_lt_neg (mem_Iio.mp ht)
  simpa only [Function.comp_def, intervalIntegral.integral_comp_neg f, neg_neg] using h.2.2.comp ht

theorem exercise_8_4_8_add (h : HasCauchyLeftImproper f a b I) (hc : c ∈ Ioo a b) :
    HasCauchyLeftImproper f a c (I - ∫ x in c..b, f x) ∧
      HasCauchyIntegral f c b (∫ x in c..b, f x) := by
  refine ⟨⟨h.1.mono (fun _ hx => ⟨hx.1, hx.2.trans hc.2.le⟩), hc.1,
    (h.2.2.sub_const (∫ x in c..b, f x)).congr' ?_⟩, leftTruncation h.1 hc⟩
  filter_upwards [Ioo_mem_nhdsGT hc.1] with t ht
  exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
    (leftPiece h.1 ht.1 ht.2.le hc.2.le) (leftPiece h.1 hc.1 hc.2.le le_rfl)).symm

abbrev ImproperAdditivityAtAnInteriorCut := @exercise_8_4_8_add

theorem p527_l05_cut (hf : ContinuousOn f (Ioo a b)) {d : ℝ} (hd : d ∈ Ioo a b)
    (h : HasCauchyBothEndpoints f a c b I) : HasCauchyBothEndpoints f a d b I := by
  obtain ⟨L, R, hL, hR, hI⟩ := h
  have hc : c ∈ Ioo a b := ⟨hL.2.1, hR.2.1⟩
  have hi {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
      IntervalIntegrable f volume u v :=
    (hf.mono (ordConnected_Ioo.uIcc_subset hu hv)).intervalIntegrable
  refine ⟨L + (∫ x in c..d, f x), (∫ x in d..c, f x) + R,
    ⟨hf.mono (fun _ hx => ⟨hx.1, hx.2.trans_lt hd.2⟩), hd.1, ?_⟩,
    ⟨hf.mono (fun _ hx => ⟨hd.1.trans_le hx.1, hx.2⟩), hd.2, ?_⟩, ?_⟩
  · apply (hL.2.2.add_const (∫ x in c..d, f x)).congr'
    filter_upwards [Ioo_mem_nhdsGT (hd.1.trans hd.2)] with t ht
    exact intervalIntegral.integral_add_adjacent_intervals (hi ht hc) (hi hc hd)
  · apply ((tendsto_const_nhds (x := ∫ x in d..c, f x)).add hR.2.2).congr'
    filter_upwards [Ioo_mem_nhdsLT (hd.1.trans hd.2)] with t ht
    exact intervalIntegral.integral_add_adjacent_intervals (hi hd hc) (hi hc ht)
  · rw [hI, intervalIntegral.integral_symm c d]
    ring

abbrev ImproperTotalIndependentOfTheRegularCut := @p527_l05_cut

theorem exercise_8_4_8_linear (hf : HasCauchyLeftImproper f a b I)
    (hg : HasCauchyLeftImproper g a b J) (α β : ℝ) :
    HasCauchyLeftImproper (fun x => α * f x + β * g x) a b (α * I + β * J) := by
  refine ⟨(continuousOn_const.mul hf.1).add (continuousOn_const.mul hg.1), hf.2.1,
    ((hf.2.2.const_mul α).add (hg.2.2.const_mul β)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hf.2.1] with t ht
  rw [intervalIntegral.integral_add ((leftPiece hf.1 ht.1 ht.2.le le_rfl).const_mul α)
    ((leftPiece hg.1 ht.1 ht.2.le le_rfl).const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

abbrev ImproperIntegralLinearity := @exercise_8_4_8_linear

theorem exercise_8_4_8_mono (hf : HasCauchyLeftImproper f a b I)
    (hg : HasCauchyLeftImproper g a b J) (hle : ∀ x ∈ Ioc a b, f x ≤ g x) : I ≤ J := by
  apply le_of_tendsto_of_tendsto hf.2.2 hg.2.2
  filter_upwards [Ioo_mem_nhdsGT hf.2.1] with t ht
  exact intervalIntegral.integral_mono_on ht.2.le (leftPiece hf.1 ht.1 ht.2.le le_rfl)
    (leftPiece hg.1 ht.1 ht.2.le le_rfl) fun x hx => hle x ⟨ht.1.trans_le hx.1, hx.2⟩

abbrev ImproperIntegralMonotonicity := @exercise_8_4_8_mono

theorem exercise_8_4_8_abs (hf : HasCauchyLeftImproper f a b I)
    (ha : HasCauchyLeftImproper (fun x => |f x|) a b J) : |I| ≤ J := by
  apply le_of_tendsto_of_tendsto hf.2.2.abs ha.2.2
  filter_upwards [Ioo_mem_nhdsGT hf.2.1] with t ht
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) ht.2.le)

abbrev AbsoluteBoundForAbsolutelyConvergentIntegral := @exercise_8_4_8_abs

theorem exercise_8_4_8_primitive (hab : a < b) (hf : ContinuousOn f (Ioc a b))
    {F : ℝ → ℝ} (hF : ContinuousOn F (Ioc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hL : Tendsto F (𝓝[>] a) (𝓝 I)) :
    HasCauchyLeftImproper f a b (F b - I) := by
  refine ⟨hf, hab, (tendsto_const_nhds.sub hL).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
    (hF.mono fun _ hx => ⟨ht.1.trans_le hx.1, hx.2⟩)
    (fun x hx => hd x ⟨ht.1.trans hx.1, hx.2⟩) (leftPiece hf ht.1 ht.2.le le_rfl)).symm

abbrev ImproperIntegralOfADerivative := @exercise_8_4_8_primitive

private theorem limitByDomination (hf : ContinuousOn f (Ioc a b))
    (hg : HasCauchyLeftImproper g a b J) (hle : ∀ x ∈ Ioc a b, |f x| ≤ g x) :
    CauchyLeftConverges f a b := by
  let F := fun t => ∫ x in t..b, f x
  let G := fun t => ∫ x in t..b, g x
  have hdist (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      dist (F s) (F t) ≤ dist (G s) (G t) := by
    have hsub (u : ℝ → ℝ) (hu : ContinuousOn u (Ioc a b)) :
        (∫ x in s..b, u x) - (∫ x in t..b, u x) = ∫ x in s..t, u x :=
      sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
        (leftPiece hu hs.1 hst ht.2.le) (leftPiece hu ht.1 ht.2.le le_rfl)).symm
    dsimp only [F, G]
    rw [Real.dist_eq, Real.dist_eq, hsub f hf, hsub g hg.1]
    apply le_trans _ (le_abs_self _)
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hst
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (intervalIntegral.integral_mono_on hst
      (leftPiece hf.abs hs.1 hst ht.2.le) (leftPiece hg.1 hs.1 hst ht.2.le)
      (fun x hx => hle x ⟨hs.1.trans_le hx.1, hx.2.trans ht.2.le⟩))
  have hc : Cauchy ((𝓝[>] a).map F) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let S := {s : ℝ | s ∈ Ioo a b ∧ dist (G s) J < ε / 2}
    have hm : S ∈ 𝓝[>] a := inter_mem (Ioo_mem_nhdsGT hg.2.1)
      (Metric.tendsto_nhds.mp hg.2.2 _ (half_pos hε))
    refine ⟨F '' S, image_mem_map hm, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h : dist (G s) (G t) < ε := by
      linarith [hs.2, ht.2, dist_triangle_right (G s) (G t) J]
    rcases le_total s t with hst | hst
    · exact (hdist s t hs.1 ht.1 hst).trans_lt h
    · rw [dist_comm] at h ⊢
      exact (hdist t s ht.1 hs.1 hst).trans_lt h
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact ⟨L, hf, hg.2.1, hL⟩

theorem exercise_8_4_4 (hf : ContinuousOn f (Ioc a b)) (hg : CauchyLeftAbsolutelyConverges g a b)
    (hle : ∀ x ∈ Ioc a b, |f x| ≤ |g x|) : CauchyLeftAbsolutelyConverges f a b := by
  obtain ⟨J, hJ⟩ := hg.2
  exact ⟨limitByDomination hf hJ hle, limitByDomination hf.abs hJ
    (fun x hx => by simpa only [abs_abs] using hle x hx)⟩

abbrev ComparisonOfAbsolutelyConvergentImproperIntegrals := @exercise_8_4_4

theorem p527_l28 (hf : ContinuousOn f (Ioc a b)) (hg : CauchyLeftAbsolutelyConverges g a b)
    {M : ℝ} (hb : ∀ x ∈ Ioc a b, |f x| ≤ M) :
    CauchyLeftAbsolutelyConverges (fun x => f x * g x) a b := by
  obtain ⟨I, hI⟩ := hg.1
  obtain ⟨J, hJ⟩ := hg.2
  have hs : HasCauchyLeftImproper (fun x => M * |g x|) a b (M * J) := by
    simpa only [zero_mul, add_zero] using exercise_8_4_8_linear hJ hJ M 0
  have hd (x : ℝ) (hx : x ∈ Ioc a b) : |f x * g x| ≤ M * |g x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)
  exact ⟨limitByDomination (hf.mul hI.1) hs hd,
    limitByDomination (hf.mul hI.1).abs hs (fun x hx => by simpa only [abs_abs] using hd x hx)⟩

abbrev AbsoluteConvergenceSurvivesBoundedContinuousMultipliers := @p527_l28

theorem p527_l29 (h : HasCauchyLeftImproper f a b I) (hp : ∀ x ∈ Ioc a b, 0 ≤ f x) :
    CauchyLeftAbsolutelyConverges f a b :=
  ⟨⟨I, h⟩, ⟨I, leftLimitCongr h fun x hx => (abs_of_nonneg (hp x hx)).symm⟩⟩

abbrev NonnegativeConvergentIntegralsConvergeAbsolutely := @p527_l29

end

end Bruckner.ElementaryRealAnalysis.Chapter08
