import Bruckner.ElementaryRealAnalysis.Chapter07.Convexity
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuity
import Mathlib.Analysis.Convex.Deriv

/-! §7.10. From the three slopes to finite one-sided derivatives and continuity.
The limits use the two open rays at an interior point. Only chords with both
endpoints in the given interval enter the infimum and supremum. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {f : ℝ → ℝ} {x y h : ℝ}

private theorem slope_increment (f : ℝ → ℝ) (x h : ℝ) :
    slope f x (x + h) = (f (x + h) - f x) / h := by
  rw [slope_def_field, add_sub_cancel_left]

theorem p472_l18 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    ∃ δ > 0, (∀ h ∈ Ioo 0 δ, x + h ∈ I) ∧
      MonotoneOn (fun h => (f (x + h) - f x) / h) (Ioo 0 δ) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have hm : ∀ h ∈ Ioo 0 (b - x), x + h ∈ I := by
    rintro h ⟨hp, hq⟩
    exact hs ⟨by linarith, by linarith⟩
  refine ⟨b - x, sub_pos.mpr hb, hm, ?_⟩
  intro u hu v hv huv
  change (f (x + u) - f x) / u ≤ (f (x + v) - f x) / v
  rw [← slope_increment f x u, ← slope_increment f x v]
  exact hf.monotoneOn_slope_gt hx ⟨hm u hu, lt_add_of_pos_right _ hu.1⟩
    ⟨hm v hv, lt_add_of_pos_right _ hv.1⟩ (by linarith)

abbrev PositiveIncrementQuotientsAreLocallyNondecreasing := @p472_l18

theorem p472_l29 (hf : ConvexOn ℝ I f) (hy : y ∈ I) (hyx : y < x)
    (hh : 0 < h) (hxh : x + h ∈ I) :
    (f y - f x) / (y - x) ≤ (f (x + h) - f x) / h := by
  obtain ⟨_, hl, hr⟩ := figure_7_11 hf hy hxh hyx (lt_add_of_pos_right _ hh)
  rw [← slope_def_field f x y, slope_comm f x y, ← slope_increment f x h]
  exact hl.trans hr

abbrev AnyLeftChordBoundsAllRightQuotientsBelow := @p472_l29

theorem p472_l32 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    IsGLB (slope f x '' {y ∈ I | x < y}) (derivWithin f (Ioi x) x) ∧
      HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := by
  have hi := mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hx)
  obtain ⟨u, hu, huI⟩ : ∃ u, u < x ∧ u ∈ I := Eventually.exists_lt (ho.mem_nhds hx)
  obtain ⟨v, hv, hvI⟩ : ∃ v, x < v ∧ v ∈ I := Eventually.exists_gt (ho.mem_nhds hx)
  have hb : BddBelow (slope f x '' {y ∈ I | x < y}) := by
    refine ⟨(f u - f x) / (u - x), ?_⟩
    rintro _ ⟨y, ⟨hy, hxy⟩, rfl⟩
    have e : x + (y - x) = y := by ring
    have h := p472_l29 hf huI hu (sub_pos.mpr hxy) (by rwa [e])
    rw [e] at h
    rwa [slope_def_field]
  rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hi]
  exact ⟨isGLB_csInf ⟨_, v, ⟨hvI, hv⟩, rfl⟩ hb,
    hf.hasDerivWithinAt_sInf_slope_of_mem_interior hi⟩

abbrev RightDerivativeIsFiniteInfimumOfAdmissibleSlopes := @p472_l32

private theorem translate_right (x : ℝ) :
    Tendsto (fun h => x + h) (𝓝[>] 0) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ => x + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right _ (mem_Ioi.mp hh)

theorem p472_l21 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi x) x)) ∧
    IsGLB ((fun h => (f (x + h) - f x) / h) '' {h | 0 < h ∧ x + h ∈ I})
      (derivWithin f (Ioi x) x) := by
  obtain ⟨hb, hd⟩ := p472_l32 ho hf hx
  constructor
  · have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
    simpa only [Function.comp_def, slope_increment] using ht.comp (translate_right x)
  · have he : (fun h => (f (x + h) - f x) / h) '' {h | 0 < h ∧ x + h ∈ I} =
        slope f x '' {y ∈ I | x < y} := by
      ext t
      constructor
      · rintro ⟨h, ⟨hh, hm⟩, rfl⟩
        exact ⟨x + h, ⟨hm, lt_add_of_pos_right _ hh⟩, slope_increment f x h⟩
      · rintro ⟨y, ⟨hy, hxy⟩, rfl⟩
        have e : x + (y - x) = y := by ring
        refine ⟨y - x, ⟨sub_pos.mpr hxy, by rwa [e]⟩, ?_⟩
        change (f (x + (y - x)) - f x) / (y - x) = slope f x y
        rw [e, slope_def_field]
    rwa [he]

abbrev RightQuotientLimitIsTheAdmissibleInfimum := @p472_l21

theorem p472_l34 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    IsLUB (slope f x '' {y ∈ I | y < x}) (derivWithin f (Iio x) x) ∧
      HasDerivWithinAt f (derivWithin f (Iio x) x) (Iio x) x := by
  have hi := mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hx)
  obtain ⟨u, hu, huI⟩ : ∃ u, u < x ∧ u ∈ I := Eventually.exists_lt (ho.mem_nhds hx)
  rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior hi]
  exact ⟨isLUB_csSup ⟨_, u, ⟨huI, hu⟩, rfl⟩ (bddAbove_slope_gt_of_mem_interior hf hi),
    hf.hasDerivWithinAt_sSup_slope_of_mem_interior hi⟩

abbrev LeftDerivativeIsFiniteSupremumOfAdmissibleSlopes := @p472_l34

theorem p473_l09 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x < y) (hh : 0 < h) (hxh : x + h ∈ I) (hyh : y + h ∈ I) :
    (f (x + h) - f x) / h ≤ (f (y + h) - f y) / h := by
  rw [← slope_increment f x h, ← slope_increment f y h]
  have h₁ := hf.monotoneOn_slope_gt hx ⟨hxh, lt_add_of_pos_right _ hh⟩
    ⟨hyh, hxy.trans (lt_add_of_pos_right _ hh)⟩ (by linarith)
  have h₂ := (figure_7_11 hf hx hyh hxy (lt_add_of_pos_right _ hh)).2.2
  exact h₁.trans h₂

abbrev ComparingEqualPositiveIncrementsEvenWhenOverlapping := @p473_l09

theorem p473_l04 (ho : IsOpen I) (hf : ConvexOn ℝ I f) :
    MonotoneOn (fun x => derivWithin f (Ioi x) x) I ∧
    MonotoneOn (fun x => derivWithin f (Iio x) x) I := by
  refine ⟨monotoneOn_iff_forall_lt.mpr ?_, by simpa only [ho.interior_eq] using hf.monotoneOn_leftDeriv⟩
  intro x hx y hy hxy
  refine le_of_tendsto_of_tendsto (p472_l21 ho hf hx).1 (p472_l21 ho hf hy).1 ?_
  have hm (z : ℝ) (hz : z ∈ I) : ∀ᶠ h in 𝓝[>] (0 : ℝ), z + h ∈ I :=
    (translate_right z).eventually
      (show ∀ᶠ t in 𝓝[>] z, t ∈ I from mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz))
  filter_upwards [self_mem_nhdsWithin, hm x hx, hm y hy] with h hh hxh hyh
  exact p473_l09 hf hx hy hxy hh hxh hyh

abbrev BothConvexSideDerivativesAreNondecreasing := @p473_l04

theorem equation_7_15 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x := by
  apply (p472_l34 ho hf hx).1.2
  rintro _ ⟨u, ⟨hu, hux⟩, rfl⟩
  apply (p472_l32 ho hf hx).1.2
  rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
  obtain ⟨_, hl, hr⟩ := figure_7_11 hf hu hv hux hxv
  rw [slope_comm f x u]
  exact hl.trans hr

abbrev LeftDerivativeAtMostRightDerivative := @equation_7_15

theorem p473_l19 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I) :
    ContinuousAt f x :=
  exercise_7_2_17 (p472_l34 ho hf hx).2 (p472_l32 ho hf hx).2

abbrev ConvexContinuityFromBothFiniteSideDerivatives := @p473_l19

theorem theorem_7_34_i (ho : IsOpen I) (hf : ConvexOn ℝ I f) :
    (∀ x ∈ I, HasDerivWithinAt f (derivWithin f (Iio x) x) (Iio x) x ∧
      HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x) ∧
    MonotoneOn (fun x => derivWithin f (Iio x) x) I ∧
    MonotoneOn (fun x => derivWithin f (Ioi x) x) I ∧
    ∀ x ∈ I, derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x :=
  ⟨fun _ hx => ⟨(p472_l34 ho hf hx).2, (p472_l32 ho hf hx).2⟩,
    (p473_l04 ho hf).2, (p473_l04 ho hf).1, fun _ hx => equation_7_15 ho hf hx⟩

abbrev ConvexFiniteOrderedMonotoneSideDerivatives := @theorem_7_34_i

theorem theorem_7_34_ii (ho : IsOpen I) (hf : ConvexOn ℝ I f) : ContinuousOn f I :=
  fun _ hx => (p473_l19 ho hf hx).continuousWithinAt

abbrev ConvexFunctionsContinuousOnOpenIntervals := @theorem_7_34_ii

theorem p473_l31 :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) f ∧
      ¬ ContinuousWithinAt f (Icc 0 1) 0 ∧ ¬ ContinuousWithinAt f (Icc 0 1) 1 := by
  let g : ℝ → ℝ := fun t => if t = 0 ∨ t = 1 then 1 else 0
  have hn (t : ℝ) : 0 ≤ g t := by unfold g; split <;> norm_num
  have hi (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g t = 0 := by simp [g, ht.1.ne', ht.2.ne]
  have hj (a : ℝ) (ha : a = 0 ∨ a = 1) (h : (𝓝[Ioo 0 1] a).NeBot) :
      ¬ ContinuousWithinAt g (Icc 0 1) a := by
    intro hc
    letI := h
    have ht : Tendsto g (𝓝[Ioo 0 1] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hi t ht).symm)
    have he := tendsto_nhds_unique (hc.mono Ioo_subset_Icc_self).tendsto ht
    rw [show g a = 1 from if_pos ha] at he
    exact one_ne_zero he
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨g, convexOn_of_slope_mono_adjacent (convex_Icc _ _) ?_,
    hj 0 (.inl rfl) (by rw [nhdsWithin_Ioo_eq_nhdsGT h01]; infer_instance),
    hj 1 (.inr rfl) (by rw [nhdsWithin_Ioo_eq_nhdsLT h01]; infer_instance)⟩
  intro x y z hx hz hxy hyz
  rw [hi y ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩, sub_zero]
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hn x)) (sub_nonneg.mpr hxy.le)).trans
    (div_nonneg (hn z) (sub_nonneg.mpr hyz.le))

abbrev ConvexityAllowsDiscontinuityAtBothClosedEndpoints := p473_l31

theorem p473_l32 (ho : IsOpen I) (hf : ConcaveOn ℝ I f) :
    (∀ x ∈ I, HasDerivWithinAt f (derivWithin f (Iio x) x) (Iio x) x ∧
      HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x) ∧
    AntitoneOn (fun x => derivWithin f (Iio x) x) I ∧
    AntitoneOn (fun x => derivWithin f (Ioi x) x) I ∧
    (∀ x ∈ I, derivWithin f (Ioi x) x ≤ derivWithin f (Iio x) x) ∧ ContinuousOn f I := by
  obtain ⟨hd, hl, hr, hle⟩ := theorem_7_34_i ho hf.neg
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · exact ⟨by simpa only [derivWithin.neg, neg_neg] using (hd x hx).1.neg,
      by simpa only [derivWithin.neg, neg_neg] using (hd x hx).2.neg⟩
  · intro x hx y hy hxy
    simpa only [derivWithin.neg, neg_le_neg_iff] using hl hx hy hxy
  · intro x hx y hy hxy
    simpa only [derivWithin.neg, neg_le_neg_iff] using hr hx hy hxy
  · simpa only [derivWithin.neg, neg_le_neg_iff] using hle x hx
  · simpa only [Pi.neg_apply, neg_neg] using (theorem_7_34_ii ho hf.neg).neg

abbrev ConcavityReversesBothDerivativeOrders := @p473_l32

end Bruckner.ElementaryRealAnalysis.Chapter07
