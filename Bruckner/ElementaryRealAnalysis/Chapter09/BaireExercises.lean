import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremes
import Bruckner.ElementaryRealAnalysis.Chapter06.Borel
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireExercisesExamples

/-! §9.8, Exercises 6–7. The one-sided points are defined by incidence
from exactly one side, not by a list of deleted-interval endpoints. The
Cantor conclusions apply both on the unit interval and on the real line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter04 Chapter06
open Chapter05 (RealCharacteristic cantorLeft cantorRight)
open scoped Topology

noncomputable section

abbrev exercise_9_8_6_points : Set ℝ :=
  {x | ((𝓝[cantorSet ∩ Iio x] x).NeBot ∧ 𝓝[cantorSet ∩ Ioi x] x = ⊥) ∨
       ((𝓝[cantorSet ∩ Ioi x] x).NeBot ∧ 𝓝[cantorSet ∩ Iio x] x = ⊥)}

abbrev CantorOneSidedLimitPoints := exercise_9_8_6_points

private theorem oneSided_iff {x : ℝ} :
    x ∈ CantorOneSidedLimitPoints ↔ x ∈ cantorSet ∧
      (𝓝[cantorSet ∩ Ioi x] x = ⊥ ∨ 𝓝[cantorSet ∩ Iio x] x = ⊥) := by
  constructor
  · rintro (⟨hl, hr⟩ | ⟨hr, hl⟩)
    · exact ⟨closure_minimal inter_subset_left isClosed_cantorSet
        (mem_closure_iff_nhdsWithin_neBot.mpr hl), Or.inl hr⟩
    · exact ⟨closure_minimal inter_subset_left isClosed_cantorSet
        (mem_closure_iff_nhdsWithin_neBot.mpr hr), Or.inr hl⟩
  · rintro ⟨hx, h⟩
    have hn := accPt_principal_iff_nhdsWithin.mp (p385_l15.2.1.2.acc x hx)
    rw [Chapter05.LimitExtremes.split_puncture] at hn
    rcases h with hr | hl
    · exact Or.inl ⟨by simpa [hr] using hn, hr⟩
    · exact Or.inr ⟨by simpa [hl] using hn, hl⟩

private theorem oneSided_subset : CantorOneSidedLimitPoints ⊆ cantorSet :=
  fun _ hx => (oneSided_iff.mp hx).1

private theorem oneSided_countable : CantorOneSidedLimitPoints.Countable := by
  refine ((countable_setOf_isolated_right_within (s := cantorSet)).union
    (countable_setOf_isolated_left_within (s := cantorSet))).mono ?_
  intro x hx
  obtain ⟨hk, hr | hl⟩ := oneSided_iff.mp hx
  · exact Or.inl ⟨hk, hr⟩
  · exact Or.inr ⟨hk, hl⟩

private theorem oneSided_closure : closure CantorOneSidedLimitPoints = cantorSet := by
  refine Subset.antisymm (closure_minimal oneSided_subset isClosed_cantorSet) ?_
  rw [← exercise_6_5_1]
  apply closure_mono
  intro x hx
  refine oneSided_iff.mpr ⟨p387_l22.1 hx, ?_⟩
  obtain ⟨J, hJ, hj⟩ := mem_iUnion₂.mp hx
  change J ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet at hJ
  rw [exercise_4_3_23_a.2] at hJ
  obtain ⟨w, rfl⟩ := hJ
  obtain ⟨hlt, hgap⟩ := CantorGeometryProof.gap_bounds w
  have he : frontier (CantorGapInterval w) = {cantorLeft w, cantorRight w} := frontier_Ioo hlt
  rw [he, mem_insert_iff, mem_singleton_iff] at hj
  rcases hj with rfl | rfl
  · refine Or.inl (empty_mem_iff_bot.mp ?_)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (cantorRight w), Iio_mem_nhds hlt, ?_⟩
    exact fun _ hy => ((hgap ⟨hy.2.2, hy.1⟩).2 hy.2.1).elim
  · refine Or.inr (empty_mem_iff_bot.mp ?_)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (cantorLeft w), Ioi_mem_nhds hlt, ?_⟩
    exact fun _ hy => ((hgap ⟨hy.1, hy.2.2⟩).2 hy.2.1).elim

private theorem cantorIndicatorLocus {S I : Set ℝ} (hS : closure S = cantorSet)
    (hI : Icc (0 : ℝ) 1 ⊆ I) :
    {x ∈ I | ContinuousWithinAt (RealCharacteristic S) I x} = I \ cantorSet := by
  have hs : S ⊆ cantorSet := by rw [← hS]; exact subset_closure
  have hk : cantorSet ⊆ I := cantorSet_subset_unitInterval.trans hI
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, fun h => ?_⟩
    obtain ⟨δ, hδ, hn⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
    by_cases hm : x ∈ S
    · have hd : x ∈ closure CantorGapOpenSet :=
        p387_l17.2.1 (cantorSet_subset_unitInterval h)
      obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hd δ hδ
      have hyI : y ∈ I := hI (Ioo_subset_Icc_self hy.1)
      have hyS : y ∉ S := fun h' => hy.2 (hs h')
      have hj := hn hyI (by rwa [dist_comm])
      norm_num [Real.dist_eq, RealCharacteristic, Chapter05.p318_l29, hm, hyS] at hj
    · have hd : x ∈ closure S := by rwa [hS]
      obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hd δ hδ
      have hj := hn (hk (hs hy)) (by rwa [dist_comm])
      norm_num [Real.dist_eq, RealCharacteristic, Chapter05.p318_l29, hm, hy] at hj
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have he : RealCharacteristic S x = 0 := indicator_of_notMem (fun hm => h (hs hm)) _
    rw [ContinuousWithinAt, he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_cantorSet.isOpen_compl.mem_nhds h)]
      with y hy
    exact (indicator_of_notMem (show y ∉ S from fun hm => hy (hs hm)) _).symm

theorem exercise_9_8_6_a {I : Set ℝ} (hI : Icc (0 : ℝ) 1 ⊆ I) :
    {x ∈ I | ContinuousWithinAt (RealCharacteristic cantorSet) I x} = I \ cantorSet ∧
    {x ∈ I | ContinuousWithinAt (RealCharacteristic CantorOneSidedLimitPoints) I x} =
      I \ cantorSet :=
  ⟨cantorIndicatorLocus isClosed_cantorSet.closure_eq hI, cantorIndicatorLocus oneSided_closure hI⟩

abbrev CantorIndicatorsHaveTheSameContinuitySet := @exercise_9_8_6_a

private theorem oneSided_not_relative_Gδ :
    ¬ IsGδ {x : cantorSet | x.val ∈ CantorOneSidedLimitPoints} := by
  let E := (Subtype.val : cantorSet → ℝ) ⁻¹' CantorOneSidedLimitPoints
  have hc : E.Countable := oneSided_countable.preimage Subtype.val_injective
  have hd : Dense E := by
    unfold E
    rw [Subtype.dense_iff, Subtype.image_preimage_val, inter_eq_right.mpr oneSided_subset]
    exact oneSided_closure.ge
  have hm (x : cantorSet) : IsMeagre ({x} : Set cantorSet) := by
    have hn : ¬ IsOpen ({x} : Set cantorSet) := by
      intro ho
      obtain ⟨ε, hε, hu⟩ := Metric.isOpen_singleton_iff.mp ho
      obtain ⟨y, hy, hp, hl⟩ := p387_l07 x.val x.property ε hε
      have hdist : dist (⟨y, hy⟩ : cantorSet) x < ε := by
        change dist y x.val < ε
        rwa [Real.dist_eq]
      exact (sub_ne_zero.mp (abs_pos.mp hp)) (congrArg Subtype.val (hu ⟨y, hy⟩ hdist))
    exact (isClosed_isNowhereDense_iff_compl.mpr
      ⟨isClosed_singleton.isOpen_compl, dense_compl_singleton_iff_not_open.mpr hn⟩).2.isMeagre
  have hmeagre : IsMeagre E := by
    refine (isMeagre_biUnion (f := fun x : cantorSet => {x}) hc (fun x _ => hm x)).mono ?_
    exact fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_singleton x⟩
  letI : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  letI : BaireSpace cantorSet := isClosed_cantorSet.isGδ.baireSpace_of_t2Space_locallyCompactSpace
  exact fun hg => not_isMeagre_of_isGδ_of_dense hg hd hmeagre

theorem exercise_9_8_6_b {I : Set ℝ} (hI : cantorSet ⊆ I) :
    BaireOneOn (RealCharacteristic cantorSet) I ∧
      ¬ BaireOneOn (RealCharacteristic CantorOneSidedLimitPoints) I := by
  constructor
  · obtain ⟨G, hc, ht⟩ := baireOneClosedCharacteristic isClosed_cantorSet
    exact ⟨G, fun n => (hc n).mono (subset_univ _), fun x _ => ht x (mem_univ x)⟩
  · rintro ⟨G, hc, ht⟩
    have hK : BaireOneOn (RealCharacteristic CantorOneSidedLimitPoints) cantorSet :=
      ⟨G, fun n => (hc n).mono hI, fun x hx => ht x (hI hx)⟩
    apply oneSided_not_relative_Gδ
    have he : {x : cantorSet | x.val ∈ CantorOneSidedLimitPoints} =
        {x : cantorSet | RealCharacteristic CantorOneSidedLimitPoints x.val < 1}ᶜ := by
      ext x
      change x.val ∈ CantorOneSidedLimitPoints ↔ ¬ RealCharacteristic CantorOneSidedLimitPoints x.val < 1
      by_cases hx : x.val ∈ CantorOneSidedLimitPoints <;>
        simp [RealCharacteristic, Chapter05.p318_l29, hx]
    rw [he]
    exact (exercise_9_8_4 hK 1).2

abbrev OnlyTheWholeCantorIndicatorIsBaireOne := @exercise_9_8_6_b

def p612_l24 (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ G : ℕ → ℝ → ℝ, (∀ n, BaireOneOn (G n) I) ∧ PointwiseLimitOn G f I

abbrev BaireTwoOn := p612_l24

theorem exercise_9_8_7 :
    ¬ BaireOneOn (RealCharacteristic RationalPoints) univ ∧
      BaireTwoOn (RealCharacteristic RationalPoints) univ := by
  constructor
  · rintro ⟨G, hc, ht⟩
    have h := (p610_l42_levels (G := G) (g := RealCharacteristic RationalPoints)
      (fun n => continuousOn_univ.mp (hc n)) (fun x => ht x (mem_univ x)) 1).2
    have he : {x | RealCharacteristic RationalPoints x < 1} = RationalPointsᶜ := by
      ext x
      by_cases hx : x ∈ RationalPoints <;> simp [RealCharacteristic, Chapter05.p318_l29, hx]
    rw [he] at h
    exact example_6_19.2.2.2 h
  · have hc : RationalPoints.Countable := countable_range _
    obtain ⟨q, hq⟩ := hc.exists_eq_range ⟨_, mem_range_self (0 : ℚ)⟩
    refine ⟨fun n => RealCharacteristic (q '' Iic n),
      fun n => baireOneClosedCharacteristic ((finite_Iic n).image q).isClosed, ?_⟩
    intro x _
    rw [hq]
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ range q
    · obtain ⟨k, rfl⟩ := hx
      filter_upwards [eventually_ge_atTop k] with n hn
      have hm : q k ∈ q '' Iic n := ⟨k, hn, rfl⟩
      simp [RealCharacteristic, Chapter05.p318_l29, hm]
    · filter_upwards with n
      have hm : x ∉ q '' Iic n := fun ⟨k, _, he⟩ => hx ⟨k, he⟩
      simp [RealCharacteristic, Chapter05.p318_l29, hm, hx]

abbrev RationalIndicatorHasExactBaireClassTwo := exercise_9_8_7

end

end Bruckner.ElementaryRealAnalysis.Chapter09
