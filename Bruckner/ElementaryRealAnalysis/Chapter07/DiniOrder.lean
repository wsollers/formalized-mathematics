import Bruckner.ElementaryRealAnalysis.Chapter07.Dini
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr

/-! §7.8. The last crossing of a level in a descent has nonpositive
upper right Dini derivative. In the countable-exception version the
level, not just a point of its fibre, must avoid the exceptional values. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {a b x : ℝ} {f : ℝ → ℝ}

private theorem upperRightDini_nonpos_of_eventually (h : ∀ᶠ z in 𝓝[>] x, f z ≤ f x) :
    UpperRightDini f x ≤ 0 := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h, self_mem_nhdsWithin] with z hz hzx
  rw [EReal.coe_nonpos, slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr (mem_Ioi.mp hzx).le)

theorem p463_l35 (hn : ¬ MonotoneOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, c < d ∧ f d < f c := by
  by_contra h
  apply hn
  intro c hc d hd hcd
  rcases hcd.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_not_gt fun hdc => h ⟨c, hc, d, hd, hlt, hdc⟩

abbrev FailureOfNondecreaseGivesADescent := @p463_l35

/-- Close the fibre only on `[c,d]`, where continuity is known. A second
application of the intermediate value theorem excludes any later rise to `y`. -/
theorem p464_l04 {c d y : ℝ} (hcd : c < d) (hc : ContinuousOn f (Icc c d))
    (hy : y ∈ Ioo (f d) (f c)) :
    let S := Icc c d ∩ f ⁻¹' {y}
    S.Nonempty ∧ BddAbove S ∧ IsClosed S ∧ sSup S ∈ Ioo c d ∧ f (sSup S) = y ∧
      (∀ z ∈ Ioc (sSup S) d, f z < y) ∧ UpperRightDini f (sSup S) ≤ 0 := by
  let S := Icc c d ∩ f ⁻¹' {y}
  obtain ⟨t, ht, hty⟩ := intermediate_value_Ioo' hcd.le hc hy
  have htS : t ∈ S := ⟨Ioo_subset_Icc_self ht, hty⟩
  have hne : S.Nonempty := ⟨t, htS⟩
  have hb : BddAbove S := ⟨d, fun _ hz => hz.1.2⟩
  have hclosed : IsClosed S :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hs : sSup S ∈ S := hclosed.csSup_mem hne hb
  have he : f (sSup S) = y := hs.2
  have hcs : c < sSup S := ht.1.trans_le (le_csSup hb htS)
  have hsd : sSup S < d :=
    hs.1.2.lt_of_ne fun e => hy.1.ne ((congrArg f e.symm).trans he)
  have hbelow (z : ℝ) (hz : z ∈ Ioc (sSup S) d) : f z < y := by
    refine lt_of_not_ge fun hzy => ?_
    have hcz := (hcs.trans hz.1).le
    obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc' hz.2
      (hc.mono (Icc_subset_Icc hcz le_rfl)) (show y ∈ Icc (f d) (f z) from ⟨hy.1.le, hzy⟩)
    have hwS : w ∈ S := ⟨⟨hcz.trans hw.1, hw.2⟩, hwy⟩
    exact (hz.1.trans_le hw.1).not_ge (le_csSup hb hwS)
  refine ⟨hne, hb, hclosed, ⟨hcs, hsd⟩, he, hbelow, upperRightDini_nonpos_of_eventually ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsd)]
    with z hz hzd
  exact (hbelow z ⟨hz, (mem_Iio.mp hzd).le⟩).le.trans_eq he.symm

abbrev LastLevelCrossingHasNonpositiveUpperRightDini := @p464_l04

theorem p464_l12 (hc : ContinuousOn f (Icc a b)) (h : ∀ x ∈ Ico a b, 0 < UpperRightDini f x) :
    MonotoneOn f (Icc a b) := by
  by_contra hn
  obtain ⟨c, hca, d, hdb, hcd, hdc⟩ := p463_l35 hn
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hdc
  obtain ⟨_, _, _, hx, _, _, hD⟩ := p464_l04 hcd (hc.mono (Icc_subset_Icc hca.1 hdb.2)) hy
  exact (h _ ⟨hca.1.trans hx.1.le, hx.2.trans_le hdb.2⟩).not_ge hD

abbrev PositiveUpperRightDiniRulesOutDescent := @p464_l12

theorem p464_l14 (hm : MonotoneOn f (Icc a b)) (hn : ¬ StrictMonoOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, c < d ∧ (∀ z ∈ Icc c d, f z = f c) ∧
      ∀ x ∈ Ioo c d, HasDerivAt f 0 x ∧ UpperRightDini f x = 0 := by
  have hp : ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, c < d ∧ f d ≤ f c := by
    by_contra h
    apply hn
    intro c hc d hd hcd
    exact lt_of_not_ge fun hdc => h ⟨c, hc, d, hd, hcd, hdc⟩
  obtain ⟨c, hc, d, hd, hcd, hdc⟩ := hp
  have hflat (z : ℝ) (hz : z ∈ Icc c d) : f z = f c := by
    have hz' := Icc_subset_Icc hc.1 hd.2 hz
    exact le_antisymm ((hm hz' hd hz.2).trans hdc) (hm hc hz' hz.1)
  refine ⟨c, hc, d, hd, hcd, hflat, ?_⟩
  intro x hx
  have hzero : HasDerivAt f 0 x := by
    apply (hasDerivAt_const x (f c)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz using hflat z hz
  have hr := (hasDerivAt_iff_tendsto_slope_left_right.mp hzero).2
  exact ⟨hzero, (EReal.tendsto_coe.mpr hr).limsup_eq.trans EReal.coe_zero⟩

abbrev NonStrictNondecreaseGivesAFlatInterval := @p464_l14

theorem theorem_7_30 (hc : ContinuousOn f (Icc a b)) (h : ∀ x ∈ Ico a b, 0 < UpperRightDini f x) :
    StrictMonoOn f (Icc a b) := by
  by_contra hn
  obtain ⟨c, hc', d, hd, hcd, _, hflat⟩ := p464_l14 (p464_l12 hc h) hn
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hcd
  exact (h x ⟨hc'.1.trans hx.1.le, hx.2.trans_le hd.2⟩).ne (hflat x hx).2.symm

abbrev PositiveUpperRightDiniGivesStrictIncrease := @theorem_7_30

theorem exercise_7_8_5 (hm : IsLocalMax f x) :
    UpperRightDini f x ≤ 0 ∧ 0 ≤ LowerLeftDini f x := by
  have h : ∀ᶠ z in 𝓝 x, f z ≤ f x := hm
  refine ⟨upperRightDini_nonpos_of_eventually (h.filter_mono nhdsWithin_le_nhds),
    le_liminf_of_le (h := ?_)⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzx
  rw [EReal.coe_nonneg, slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hz) (sub_nonpos.mpr (mem_Iio.mp hzx).le)

abbrev DiniSignsAtALocalMaximum := @exercise_7_8_5

theorem exercise_7_8_5_example :
    IsLocalMax (fun t : ℝ => -|t|) 0 ∧ ¬ DifferentiableAt ℝ (fun t : ℝ => -|t|) 0 ∧
      UpperRightDini (fun t => -|t|) 0 ≤ 0 ∧ 0 ≤ LowerLeftDini (fun t => -|t|) 0 := by
  have hm : IsLocalMax (fun t : ℝ => -|t|) 0 :=
    Eventually.of_forall fun t => neg_le_neg (by simpa only [abs_zero] using abs_nonneg t)
  refine ⟨hm, ?_, exercise_7_8_5 hm⟩
  intro hd
  exact example_7_4.2.2 (differentiableAt_fun_neg_iff.mp hd)

abbrev NegativeAbsoluteValueHasANondifferentiableMaximum := exercise_7_8_5_example

theorem exercise_7_8_6 {S : Set ℝ} (hc : ContinuousOn f (Icc a b)) (hS : S.Countable)
    (h : ∀ x ∈ Ico a b, x ∉ S → 0 < UpperRightDini f x) :
    StrictMonoOn f (Icc a b) := by
  have hm : MonotoneOn f (Icc a b) := by
    by_contra hn
    obtain ⟨c, hca, d, hdb, hcd, hdc⟩ := p463_l35 hn
    obtain ⟨y, hy, hyS⟩ := ((hS.image f).dense_compl ℝ).inter_open_nonempty
      (Ioo (f d) (f c)) isOpen_Ioo (nonempty_Ioo.mpr hdc)
    obtain ⟨_, _, _, hx, hxy, _, hD⟩ :=
      p464_l04 hcd (hc.mono (Icc_subset_Icc hca.1 hdb.2)) hy
    exact (h _ ⟨hca.1.trans hx.1.le, hx.2.trans_le hdb.2⟩
      (fun hxS => hyS ⟨_, hxS, hxy⟩)).not_ge hD
  by_contra hn
  obtain ⟨c, hca, d, hdb, hcd, _, hflat⟩ := p464_l14 hm hn
  obtain ⟨x, hx, hxS⟩ := (hS.dense_compl ℝ).inter_open_nonempty
    (Ioo c d) isOpen_Ioo (nonempty_Ioo.mpr hcd)
  exact (h x ⟨hca.1.trans hx.1.le, hx.2.trans_le hdb.2⟩ hxS).ne (hflat x hx).2.symm

abbrev StrictIncreaseDespiteCountablyManyDiniExceptions := @exercise_7_8_6

/-- Note 200. The slope increment is exactly `ε` away from the centre.
Only the lower bound on the new limsup is needed, including at `+∞`. -/
theorem note_200 {ε : ℝ} (hε : 0 < ε) (h : 0 ≤ UpperRightDini f x) :
    0 < UpperRightDini (fun t => f t + ε * t) x := by
  have hsum := EReal.le_limsup_add (f := 𝓝[>] x)
    (u := fun y => (slope f x y : EReal)) (v := fun _ => (ε : EReal))
  rw [liminf_const] at hsum
  calc
    (0 : EReal) < (ε : EReal) := EReal.coe_pos.mpr hε
    _ = 0 + (ε : EReal) := (zero_add _).symm
    _ ≤ UpperRightDini f x + (ε : EReal) := add_le_add h le_rfl
    _ ≤ limsup ((fun y => (slope f x y : EReal)) + fun _ => (ε : EReal)) (𝓝[>] x) := hsum
    _ = UpperRightDini (fun t => f t + ε * t) x := by
      apply limsup_congr
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (mem_Ioi.mp hy).ne'
      rw [Pi.add_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff, slope_def_field, slope_def_field]
      apply (eq_div_iff hne).mpr
      rw [add_mul, div_mul_cancel₀ _ hne]
      ring

abbrev PositiveLinearTiltMakesUpperRightDiniPositive := @note_200

theorem exercise_7_8_7 {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ico a b, 0 ≤ UpperRightDini f x) : MonotoneOn f (Icc a b) := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim (z : ℝ) : Tendsto (fun ε : ℝ => f z + ε * z) (𝓝[>] 0) (𝓝 (f z)) := by
    have ht : Tendsto (fun ε : ℝ => f z + ε * z) (𝓝[>] 0) (𝓝 (f z + 0 * z)) :=
      tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    simpa only [zero_mul, add_zero] using ht
  intro c hc' d hd hcd
  refine le_of_tendsto_of_tendsto (hlim c) (hlim d) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcont : ContinuousOn (fun t => f t + ε * t) (Icc a b) :=
    hc.add (continuous_const.mul continuous_id).continuousOn
  exact (theorem_7_30 hcont (fun x hx => note_200 (mem_Ioi.mp hε) (h x hx))).monotoneOn
    hc' hd hcd

abbrev NonnegativeUpperRightDiniGivesNondecrease := @exercise_7_8_7

/-- Both 7.8.6 and 7.8.8 print the same strict upper-right hypothesis. -/
theorem exercise_7_8_8 {S : Set ℝ} (hc : ContinuousOn f (Icc a b)) (hS : S.Countable)
    (h : ∀ x ∈ Ico a b, x ∉ S → 0 < UpperRightDini f x) :
    StrictMonoOn f (Icc a b) :=
  exercise_7_8_6 hc hS h

abbrev CountablyExceptionalPositiveUpperRightDiniCriterion := @exercise_7_8_8

end Bruckner.ElementaryRealAnalysis.Chapter07
