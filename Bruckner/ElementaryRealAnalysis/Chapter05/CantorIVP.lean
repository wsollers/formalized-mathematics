import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter04.TopologyCantor
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators

/-! ## §5.4.1 — Exercise 5.4.5 and Figure 5.5

Use the finite addresses of Exercise 4.3.23 rather than choosing an ordering
of the complementary intervals. Each straight segment includes its two ends.
The domain is `[0,1]`, with zero assigned at both outer endpoints.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Classical
open Chapter04 (cantorGapPoint CantorGapInterval CantorGapOpenSet CantorGapStage)

noncomputable section

abbrev cantorLeft (w : List Bool) := cantorGapPoint w (1 / 3)
abbrev CantorLeft := cantorLeft

abbrev cantorRight (w : List Bool) := cantorGapPoint w (2 / 3)
abbrev CantorRight := cantorRight

private lemma gapInfo (w : List Bool) :
    cantorLeft w < cantorRight w ∧ ∀ x ∈ Ioo (cantorLeft w) (cantorRight w), x ∉ cantorSet := by
  have hw : CantorGapInterval w ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := by
    rw [Chapter04.exercise_4_3_23_a.2]
    exact mem_range_self _
  obtain ⟨x, hx, he⟩ := hw
  have hm := mem_connectedComponentIn hx
  have hs := connectedComponentIn_subset CantorGapOpenSet x
  rw [he] at hm hs
  exact ⟨hm.1.trans hm.2, fun _ hy => (hs hy).2⟩

private lemma gapAt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hK : x ∉ cantorSet) :
    ∃ w, x ∈ Ioo (cantorLeft w) (cantorRight w) := by
  have hg : x ∈ CantorGapOpenSet := by
    rw [(Chapter04.p257_l15 0).2.2.1]
    by_contra h
    apply hK
    rw [Chapter04.exercise_4_4_9.2]
    exact ⟨hx, h⟩
  have hm : connectedComponentIn CantorGapOpenSet x ∈
      connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := ⟨x, hg, rfl⟩
  rw [Chapter04.exercise_4_3_23_a.2] at hm
  obtain ⟨w, hw⟩ := hm
  refine ⟨w, ?_⟩
  change x ∈ CantorGapInterval w
  rw [hw]
  exact mem_connectedComponentIn hg

private lemma gapEnds (w : List Bool) :
    0 < cantorLeft w ∧ cantorRight w < 1 ∧
      cantorLeft w ∈ cantorSet ∧ cantorRight w ∈ cantorSet := by
  have prepend (b : Bool) {x : ℝ} (hx : x ∈ cantorSet) :
      ((if b then (2 : ℝ) else 0) + x) / 3 ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]
    cases b
    · exact Or.inl ⟨x, hx, by simp⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  induction w with
  | nil =>
    have hone : (1 : ℝ) ∈ cantorSet := by
      rw [← Real.ofDigits_const_last_eq_one 2]
      exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)
    refine ⟨by norm_num [cantorLeft, cantorGapPoint], by norm_num [cantorRight, cantorGapPoint],
      ?_, ?_⟩
    · simpa [cantorLeft, cantorGapPoint] using prepend false hone
    · simpa [cantorRight, cantorGapPoint] using prepend true zero_mem_cantorSet
  | cons b w ih =>
    obtain ⟨hl, hr, ha, hb⟩ := ih
    refine ⟨?_, ?_, prepend b ha, prepend b hb⟩
    · change 0 < ((if b then (2 : ℝ) else 0) + cantorLeft w) / 3
      cases b <;> norm_num <;> linarith
    · change ((if b then (2 : ℝ) else 0) + cantorRight w) / 3 < 1
      cases b <;> norm_num <;> linarith

private lemma anotherPoint {a b x : ℝ} (hx : x ∈ cantorSet) (h : x ∈ Ioo a b) :
    ∃ y ∈ Ioo a b, y ∈ cantorSet ∧ y ≠ x := by
  obtain ⟨u, _, hu, ht, _⟩ := (note_112 x).2 hx
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_Ioo.eventually_mem h)).exists
  exact ⟨u n, hn, (hu n).1, (hu n).2.1⟩

/-- Two gaps touching at an endpoint would isolate that Cantor point. -/
private lemma endsApart (u v : List Bool) : cantorRight u ≠ cantorLeft v := by
  intro he
  have hm : cantorRight u ∈ Ioo (cantorLeft u) (cantorRight v) :=
    ⟨(gapInfo u).1, he.trans_lt (gapInfo v).1⟩
  obtain ⟨y, hy, hyK, hne⟩ := anotherPoint (gapEnds u).2.2.2 hm
  rcases hne.lt_or_gt with h | h
  · exact (gapInfo u).2 y ⟨hy.1, h⟩ hyK
  · exact (gapInfo v).2 y ⟨he.symm.trans_lt h, hy.2⟩ hyK

private lemma compareEnds {u v : List Bool} {x : ℝ}
    (hu : x ∈ Icc (cantorLeft u) (cantorRight u))
    (hv : x ∈ Icc (cantorLeft v) (cantorRight v)) :
    cantorLeft v ≤ cantorLeft u ∧ cantorRight v ≤ cantorRight u := by
  have h := (hv.1.trans hu.2).lt_of_ne (endsApart u v).symm
  exact ⟨le_of_not_gt fun hl => (gapInfo u).2 _ ⟨hl, h⟩ (gapEnds v).2.2.1,
    le_of_not_gt fun hr => (gapInfo v).2 _ ⟨h, hr⟩ (gapEnds u).2.2.2⟩

/-- Affinely rescale each closed gap to `[-1,1]`; use zero everywhere else. -/
def cantorRamp (x : ℝ) : ℝ :=
  if h : ∃ w, x ∈ Icc (cantorLeft w) (cantorRight w) then
    2 * (x - cantorLeft h.choose) / (cantorRight h.choose - cantorLeft h.choose) - 1
  else 0

abbrev CantorRamp := cantorRamp

private lemma rampOn (w : List Bool) {x : ℝ} (hx : x ∈ Icc (cantorLeft w) (cantorRight w)) :
    cantorRamp x = 2 * (x - cantorLeft w) / (cantorRight w - cantorLeft w) - 1 := by
  have hw : ∃ v, x ∈ Icc (cantorLeft v) (cantorRight v) := ⟨w, hx⟩
  have h₁ := compareEnds hx hw.choose_spec
  have h₂ := compareEnds hw.choose_spec hx
  rw [cantorRamp, dif_pos hw, le_antisymm h₁.1 h₂.1, le_antisymm h₁.2 h₂.2]

private lemma rampZero {x : ℝ} (h : ∀ w, x ∉ Icc (cantorLeft w) (cantorRight w)) :
    cantorRamp x = 0 := by
  rw [cantorRamp, dif_neg (not_exists.mpr h)]

private lemma rampSegment (w : List Bool) :
    ContinuousOn cantorRamp (Icc (cantorLeft w) (cantorRight w)) ∧
      cantorRamp (cantorLeft w) = -1 ∧ cantorRamp (cantorRight w) = 1 := by
  have h := (gapInfo w).1
  have hc : Continuous (fun x : ℝ =>
      2 * (x - cantorLeft w) / (cantorRight w - cantorLeft w) - 1) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).sub continuous_const
  refine ⟨hc.continuousOn.congr (fun _ hx => rampOn w hx), ?_, ?_⟩
  · rw [rampOn w (left_mem_Icc.mpr h.le)]
    simp
  · rw [rampOn w (right_mem_Icc.mpr h.le), mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]
    norm_num

/-- (a) At a two-sided accumulation point neither adjacent open half-interval
can be free of Cantor points. On a closed gap even the end values are forced. -/
theorem exercise_5_4_5_a :
    (∀ x : ℝ, x ∈ derivedSet (cantorSet ∩ Iio x) → x ∈ derivedSet (cantorSet ∩ Ioi x) →
      cantorRamp x = 0) ∧
    cantorRamp 0 = 0 ∧ cantorRamp 1 = 0 ∧
    ∀ w : List Bool,
      (∀ x ∈ Icc (cantorLeft w) (cantorRight w),
        cantorRamp x = 2 * (x - cantorLeft w) / (cantorRight w - cantorLeft w) - 1) ∧
      ContinuousOn cantorRamp (Icc (cantorLeft w) (cantorRight w)) ∧
      cantorRamp (cantorLeft w) = -1 ∧ cantorRamp (cantorRight w) = 1 ∧
      Tendsto cantorRamp (𝓝[>] (cantorLeft w)) (𝓝 (-1)) ∧
      Tendsto cantorRamp (𝓝[<] (cantorRight w)) (𝓝 1) := by
  refine ⟨?_, rampZero (fun w h => (gapEnds w).1.not_ge h.1),
    rampZero (fun w h => (gapEnds w).2.1.not_ge h.2), ?_⟩
  · intro x hl hr
    apply rampZero
    intro w hx
    rcases lt_or_ge x (cantorRight w) with h | h
    · obtain ⟨y, ⟨hy, hyK, hxy⟩, _⟩ :=
        accPt_iff_nhds.mp (mem_derivedSet.mp hr) _ (Iio_mem_nhds h)
      exact (gapInfo w).2 y ⟨hx.1.trans_lt hxy, hy⟩ hyK
    · obtain ⟨y, ⟨hy, hyK, hyx⟩, _⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp hl) _
        (Ioi_mem_nhds ((gapInfo w).1.trans_le h))
      exact (gapInfo w).2 y ⟨hy, lt_of_lt_of_le hyx hx.2⟩ hyK
  · intro w
    obtain ⟨hc, ha, hb⟩ := rampSegment w
    have h := (gapInfo w).1
    refine ⟨fun _ hx => rampOn w hx, hc, ha, hb, ?_, ?_⟩
    · rw [← nhdsWithin_Ioo_eq_nhdsGT h, ← ha]
      exact ((hc _ (left_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self).tendsto
    · rw [← nhdsWithin_Ioo_eq_nhdsLT h, ← hb]
      exact ((hc _ (right_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self).tendsto

abbrev CantorGapRampEquations := exercise_5_4_5_a

private lemma rampBounds (x : ℝ) : cantorRamp x ∈ Icc (-1 : ℝ) 1 := by
  by_cases h : ∃ w, x ∈ Icc (cantorLeft w) (cantorRight w)
  · obtain ⟨w, hw⟩ := h
    rw [rampOn w hw]
    have hp := sub_pos.mpr (gapInfo w).1
    constructor
    · have hn := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        (sub_nonneg.mpr hw.1)) hp.le
      linarith
    · exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith [hw.2]))
  · rw [rampZero (not_exists.mp h)]
    norm_num

/-- Between different Cantor points there is room for a whole segment. -/
private lemma sweep {x y : ℝ} (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) (hne : x ≠ y) :
    Ioo (-1 : ℝ) 1 ⊆ cantorRamp '' uIoo x y := by
  suffices h : ∀ a ∈ cantorSet, ∀ b ∈ cantorSet, a < b →
      Ioo (-1 : ℝ) 1 ⊆ cantorRamp '' Ioo a b by
    rcases hne.lt_or_gt with hxy | hyx
    · rw [uIoo_of_lt hxy]
      exact h x hx y hy hxy
    · rw [uIoo_of_gt hyx]
      exact h y hy x hx hyx
  intro a ha b hb hab
  obtain ⟨u, v, hau, huv, hvb, hd⟩ := Chapter04.exercise_4_4_9_e a b ha hb hab
  obtain ⟨z, huz, hzv⟩ := exists_between huv
  have haz := hau.trans huz
  have hzb := hzv.trans hvb
  have hz : z ∈ Icc (0 : ℝ) 1 :=
    ⟨(cantorSet_subset_unitInterval ha).1.trans haz.le, hzb.le.trans
      (cantorSet_subset_unitInterval hb).2⟩
  obtain ⟨w, hw⟩ := gapAt hz (disjoint_left.mp hd ⟨huz, hzv⟩)
  have hl : a ≤ cantorLeft w :=
    le_of_not_gt fun h => (gapInfo w).2 a ⟨h, haz.trans hw.2⟩ ha
  have hr : cantorRight w ≤ b :=
    le_of_not_gt fun h => (gapInfo w).2 b ⟨hw.1.trans hzb, h⟩ hb
  obtain ⟨hc, h₁, h₂⟩ := rampSegment w
  have hs := intermediate_value_Ioo (gapInfo w).1.le hc
  rw [h₁, h₂] at hs
  exact hs.trans (image_mono (Ioo_subset_Ioo hl hr))

/-- (b) An open interval meeting the Cantor set contains two Cantor points.
Otherwise its closure lies in one closed gap. -/
theorem exercise_5_4_5_b : IntermediateValueOn cantorRamp (Icc 0 1) := by
  intro a ha b hb hab d hd
  by_cases h : ∃ x ∈ Ioo a b, x ∈ cantorSet
  · obtain ⟨x, hx, hxK⟩ := h
    obtain ⟨y, hy, hyK, hne⟩ := anotherPoint hxK hx
    have hd' := uIoo_subset_Ioo (rampBounds a) (rampBounds b) hd
    obtain ⟨c, hc, he⟩ := sweep hyK hxK hne hd'
    exact ⟨c, uIoo_subset_Ioo (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx) hc, he⟩
  · obtain ⟨z, haz, hzb⟩ := exists_between hab
    have hz : z ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans haz.le, hzb.le.trans hb.2⟩
    obtain ⟨w, hw⟩ := gapAt hz (fun hzK => h ⟨z, ⟨haz, hzb⟩, hzK⟩)
    have hl : cantorLeft w ≤ a :=
      le_of_not_gt fun hl => h ⟨_, ⟨hl, hw.1.trans hzb⟩, (gapEnds w).2.2.1⟩
    have hr : b ≤ cantorRight w :=
      le_of_not_gt fun hr => h ⟨_, ⟨haz.trans hw.2, hr⟩, (gapEnds w).2.2.2⟩
    have hc := (rampSegment w).1.mono (Icc_subset_Icc hl hr)
    rw [uIoo_eq_union] at hd
    rcases hd with hd | hd
    · exact intermediate_value_Ioo hab.le hc hd
    · exact intermediate_value_Ioo' hab.le hc hd

abbrev CantorRampHasIntermediateValues := exercise_5_4_5_b

private lemma noRampLimit {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ ∃ L : ℝ, Tendsto cantorRamp (𝓝[Icc 0 1 \ {x}] x) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hu : {t : ℝ | t ∈ Icc 0 1 \ {x} → cantorRamp t ∈ Ioo (L - 1 / 2) (L + 1 / 2)} ∈
      𝓝 x := eventually_nhdsWithin_iff.mp (hL.eventually (Ioo_mem_nhds
        (show L - 1 / 2 < L by linarith) (show L < L + 1 / 2 by linarith)))
  obtain ⟨a, b, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨y, hy, hyK, hne⟩ := anotherPoint hx h
  have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (L - 1 / 2) (L + 1 / 2) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := sweep hyK hx hne hd
    have ht' := uIoo_subset_Ioo (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self h) ht
    have htU := uIoo_subset_Ioo (cantorSet_subset_unitInterval hyK)
      (cantorSet_subset_unitInterval hx) ht
    have htx : t ≠ x := by
      rintro rfl
      exact right_notMem_uIoo ht
    exact hs ht' ⟨Ioo_subset_Icc_self htU, htx⟩
  have hl := (hsub (show (-1 / 2 : ℝ) ∈ Ioo (-1) 1 by norm_num)).1
  have hr := (hsub (show (1 / 2 : ℝ) ∈ Ioo (-1) 1 by norm_num)).2
  linarith

/-- (c) The discontinuities are exactly the Cantor points, including both
outer endpoints and every gap endpoint. Even a punctured limit fails there. -/
theorem exercise_5_4_5_c :
    ∀ x ∈ Icc (0 : ℝ) 1,
      (ContinuousWithinAt cantorRamp (Icc 0 1) x ↔ x ∉ cantorSet) ∧
      (x ∈ cantorSet → ¬ ∃ L : ℝ, Tendsto cantorRamp (𝓝[Icc 0 1 \ {x}] x) (𝓝 L)) := by
  intro x hx
  refine ⟨⟨?_, ?_⟩, noRampLimit⟩
  · intro hc hxK
    exact noRampLimit hxK ⟨cantorRamp x, (hc.mono sdiff_subset).tendsto⟩
  · intro hK
    obtain ⟨w, hw⟩ := gapAt hx hK
    exact ((rampSegment w).1.continuousAt (Icc_mem_nhds hw.1 hw.2)).continuousWithinAt

abbrev CantorRampDiscontinuities := exercise_5_4_5_c

/-- Figure 5.5: the seven segments, grouped by the stage at which their
open bases were deleted. The same equation places both ends of each stroke. -/
theorem figure_5_5 :
    CantorGapStage 0 = {Ioo (1 / 3) (2 / 3)} ∧
    CantorGapStage 1 = {Ioo (1 / 9) (2 / 9), Ioo (7 / 9) (8 / 9)} ∧
    CantorGapStage 2 =
      {Ioo (1 / 27) (2 / 27), Ioo (7 / 27) (8 / 27)} ∪
      {Ioo (19 / 27) (20 / 27), Ioo (25 / 27) (26 / 27)} ∧
    ∀ n < 3, ∀ J ∈ CantorGapStage n, ∀ x ∈ Icc (sInf J) (sSup J),
      cantorRamp x = 2 * (x - sInf J) / (sSup J - sInf J) - 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := Chapter04.exercise_4_3_23_d
  refine ⟨h₀, h₁, h₂, ?_⟩
  rintro n _ J ⟨v, rfl⟩
  have hl : sInf (CantorGapInterval v.val) = cantorLeft v.val := csInf_Ioo (gapInfo v.val).1
  have hr : sSup (CantorGapInterval v.val) = cantorRight v.val := csSup_Ioo (gapInfo v.val).1
  rw [hl, hr]
  exact fun _ hx => rampOn v.val hx

abbrev FirstThreeCantorRampStages := figure_5_5

end

end Bruckner.ElementaryRealAnalysis.Chapter05
