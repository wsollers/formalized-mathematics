import Bruckner.ElementaryRealAnalysis.Chapter06.NullExamples
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannFine
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiency

/-! §8.6.3. The oscillation at a cut need not be controlled by either
adjacent cell, so the estimate below charges only interior points. The
discontinuity set need not be assumed measurable. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Chapter06 Set MeasureTheory
open scoped ENNReal

variable {a b c d x I e : ℝ} {f : ℝ → ℝ}

theorem p540_l04 (f : ℝ → ℝ) (D : Set ℝ) :
    IsNullSet {x ∈ D | ¬ ContinuousWithinAt f D x} ↔
      ∀ᵐ x ∂volume, x ∈ D → ContinuousWithinAt f D x := by
  rw [definition_6_30_iff, ae_iff]
  simp only [Classical.not_imp]

abbrev ContinuousAlmostEverywhereOnDomain := p540_l04

def p540_l13 (f : ℝ → ℝ) (a b e : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ENNReal.ofReal e < OscillationWithin f (Icc a b) x}

abbrev StrictOscillationLevel := p540_l13

theorem p540_l16 (hx : x ∈ StrictOscillationLevel f a b e) (hi : x ∈ Ioo c d) :
    ENNReal.ofReal e < OscillationOn f (Icc c d) := by
  let r := min (x - c) (d - x)
  have hr : 0 < r := lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2)
  refine hx.2.trans_le ((OscillationBounds.le_interval f (Icc a b) x hr).trans
    (Metric.ediam_mono (image_mono ?_)))
  rintro y ⟨_, hl, hu⟩
  have h₁ : r ≤ x - c := min_le_left _ _
  have h₂ : r ≤ d - x := min_le_right _ _
  constructor <;> linarith

abbrev InteriorHighOscillationForcesCellOscillation := @p540_l16

theorem p540_l18 (hf : RiemannIntegrable f a b) (he : 0 < e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (p : ℕ → ℝ), IntervalPartition a b n p ∧
      OscillationSum f n p < ENNReal.ofReal (ε * e / 2) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range n →
        (∀ i ∈ S, (StrictOscillationLevel f a b e ∩ Ioo (p i) (p (i + 1))).Nonempty) →
        ∑ i ∈ S, (p (i + 1) - p i) < ε / 2 := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨δ, hδ, h⟩ := (theorem_8_15 hI.1).mp ⟨I, hI⟩ (ε * e / 2) (by positivity)
  obtain ⟨n, p, hp, hm⟩ := Chapter05.p344_l24 hI.1 hδ
  have hsmall := h n p hp hm
  refine ⟨n, p, hp, hsmall, fun S hs hmeet => ?_⟩
  have hw (i : ℕ) (hi : i ∈ S) := sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp (hs hi))).le
  have hsum : ENNReal.ofReal ((∑ i ∈ S, (p (i + 1) - p i)) * e) ≤ OscillationSum f n p := by
    rw [ENNReal.ofReal_mul' he.le, ENNReal.ofReal_sum_of_nonneg hw, Finset.sum_mul]
    unfold OscillationSum p537_l04
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => bot_le))
    intro i hi
    obtain ⟨y, hy, hcell⟩ := hmeet i hi
    exact mul_le_mul_of_nonneg_left (p540_l16 hy hcell).le bot_le
  have ht := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε * e / 2)).mp
    (hsum.trans_lt hsmall)
  exact (mul_lt_mul_iff_left₀ he).mp (ht.trans_eq (by ring))

abbrev SmallTotalLengthOfCellsMeetingHighOscillation := @p540_l18

private theorem cellCharge (f : ℝ → ℝ) (a b e c d : ℝ) :
    volume (StrictOscillationLevel f a b e ∩ Icc c d) * ENNReal.ofReal e ≤
      ENNReal.ofReal (d - c) * OscillationOn f (Icc c d) := by
  by_cases h : (StrictOscillationLevel f a b e ∩ Ioo c d).Nonempty
  · obtain ⟨y, hy, hi⟩ := h
    have hv : volume (StrictOscillationLevel f a b e ∩ Icc c d) ≤ ENNReal.ofReal (d - c) :=
      (measure_mono inter_subset_right).trans_eq Real.volume_Icc
    exact mul_le_mul hv (p540_l16 hy hi).le bot_le bot_le
  · have hs : StrictOscillationLevel f a b e ∩ Icc c d ⊆ {c, d} := by
      rintro y ⟨hy, hl, hr⟩
      rcases hl.eq_or_lt with rfl | hl
      · exact mem_insert _ _
      rcases hr.eq_or_lt with rfl | hr
      · exact mem_insert_of_mem _ (mem_singleton _)
      exact (h ⟨y, hy, hl, hr⟩).elim
    have hz := measure_mono_null hs (((finite_singleton d).insert c).countable.measure_zero volume)
    rw [hz, zero_mul]
    exact bot_le

theorem p540_l25 (f : ℝ → ℝ) (e : ℝ) {n : ℕ} {p : ℕ → ℝ}
    (hp : IntervalPartition a b n p) :
    volume (StrictOscillationLevel f a b e) * ENNReal.ofReal e ≤ OscillationSum f n p := by
  let E := StrictOscillationLevel f a b e
  let S (i : ℕ) := E ∩ Icc (p i) (p (i + 1))
  have hsub : E ⊆ ⋃ i ∈ Finset.range n, S i := by
    intro y hy
    have hy' : y ∈ Icc a b := hy.1
    rw [(p268_l06 hp).1] at hy'
    obtain ⟨i, hi, hcell⟩ := mem_iUnion₂.mp hy'
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hy, hcell⟩
  have hv : volume E ≤ ∑ i ∈ Finset.range n, volume (S i) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ S)
  calc
    _ ≤ (∑ i ∈ Finset.range n, volume (S i)) * ENNReal.ofReal e :=
      mul_le_mul_of_nonneg_right hv bot_le
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => cellCharge f a b e (p i) (p (i + 1))

abbrev OscillationSumControlsVolumeOfHighLevels := @p540_l25

theorem p541_l06 (hf : RiemannIntegrable f a b) (he : 0 < e) :
    IsNullSet (StrictOscillationLevel f a b e) := by
  obtain ⟨I, hI⟩ := hf
  apply (definition_6_30_iff _).mpr
  by_contra hne
  have hpos := ENNReal.mul_pos hne (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨ε, _, hε, hsmall⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  obtain ⟨δ, hδ, h⟩ := (theorem_8_15 hI.1).mp ⟨I, hI⟩ ε (ENNReal.ofReal_pos.mp hε)
  obtain ⟨n, p, hp, hm⟩ := Chapter05.p344_l24 hI.1 hδ
  exact (p540_l25 f e hp).not_gt ((h n p hp hm).trans hsmall)

abbrev PositiveOscillationLevelsAreNull := @p541_l06

theorem p541_l07 (f : ℝ → ℝ) (a b : ℝ) :
    {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} =
      ⋃ n : ℕ, StrictOscillationLevel f a b ((1 / 2 : ℝ) ^ n) := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    have hpos : 0 < OscillationWithin f (Icc a b) x :=
      pos_iff_ne_zero.mpr (fun he => hd ((theorem_6_25 hx).mpr he))
    obtain ⟨r, _, hr, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (ENNReal.ofReal_pos.mp hr)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact mem_iUnion.mpr ⟨n, hx, (ENNReal.ofReal_le_ofReal hn.le).trans_lt hlt⟩
  · intro h
    obtain ⟨n, hx, hn⟩ := mem_iUnion.mp h
    refine ⟨hx, fun hc => ?_⟩
    rw [(theorem_6_25 hx).mp hc] at hn
    exact not_lt_of_ge bot_le hn

abbrev DiscontinuitiesAsDyadicOscillationLevels := p541_l07

theorem p541_l09 (hf : RiemannIntegrable f a b) :
    IsNullSet {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} := by
  rw [p541_l07]
  exact theorem_6_34 _ fun n => p541_l06 hf (by positivity)

abbrev RiemannDiscontinuitiesAreNull := @p541_l09

theorem theorem_8_17 (hab : a < b) :
    RiemannIntegrable f a b ↔
      (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
      IsNullSet {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} := by
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨p534_l04 hI, p541_l09 ⟨I, hI⟩⟩
  · rintro ⟨hb, hn⟩
    exact ⟨_, (bounded_ae_hasRiemannIntegral hab hb hn).2⟩

abbrev RiemannLebesgueCriterion := @theorem_8_17

theorem theorem_8_17_value (hI : HasRiemannIntegral f a b I) :
    IntervalIntegrable f volume a b ∧ I = ∫ x in a..b, f x := by
  obtain ⟨hi, h⟩ := bounded_ae_hasRiemannIntegral hI.1 (p534_l04 hI) (p541_l09 ⟨I, hI⟩)
  exact ⟨hi, exercise_8_2_2 hI h⟩

abbrev RiemannValueEqualsIntervalIntegral := @theorem_8_17_value

theorem riemannIntegral_iff (hf : RiemannIntegrable f a b) :
    HasRiemannIntegral f a b I ↔ I = ∫ x in a..b, f x := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨fun h => (theorem_8_17_value h).2,
    fun he => (he.trans (theorem_8_17_value hJ).2.symm).symm ▸ hJ⟩

end Bruckner.ElementaryRealAnalysis.Chapter08
