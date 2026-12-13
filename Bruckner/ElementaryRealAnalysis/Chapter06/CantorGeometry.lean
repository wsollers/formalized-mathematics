import Bruckner.ElementaryRealAnalysis.Chapter04.CountableCantor
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryComponents
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryStages
import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDenseRelative
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! ## §6.5.1 — The perfect remainder and its complementary endpoints

The components are indexed by the finite words of Exercise 4.3.23. In
particular, the endpoints below are those of the *deleted* intervals, not
the two exterior endpoints of the unit interval.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04 CantorGeometryProof
open Chapter05 (cantorLeft cantorRight)

noncomputable section

abbrev p387_l13 := cantorSet

abbrev CantorMiddleThirdSet := p387_l13

abbrev p387_l18 := ComponentIntervals CantorGapOpenSet

abbrev CantorComplementaryIntervals := p387_l18

abbrev exercise_6_5_1_definition : Set ℝ := ⋃ J ∈ CantorComplementaryIntervals, frontier J

abbrev CantorComplementaryEndpoints := exercise_6_5_1_definition

theorem p387_l17 :
    IsOpen CantorGapOpenSet ∧ DenseIn CantorGapOpenSet (Icc 0 1) ∧
    CantorGapOpenSet = (⋃ w, CantorGapInterval w) ∧
    ∀ J ∈ CantorComplementaryIntervals, ∃ n : ℕ, J ∈ ComponentIntervals (CantorRemoval n) := by
  refine ⟨(p257_l15 0).1, ?_, ?_, ?_⟩
  · have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_cantorSet, p376_l24.2⟩).2
    have hs : Ioo (0 : ℝ) 1 ⊆ closure CantorGapOpenSet :=
      hd.open_subset_closure_inter isOpen_Ioo
    change Icc (0 : ℝ) 1 ⊆ closure CantorGapOpenSet
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal hs isClosed_closure
  · apply Subset.antisymm
    · intro x hx
      have hm : connectedComponentIn CantorGapOpenSet x ∈
          connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := ⟨x, hx, rfl⟩
      rw [exercise_4_3_23_a.2] at hm
      obtain ⟨w, hw⟩ := hm
      refine mem_iUnion.mpr ⟨w, ?_⟩
      rw [hw]
      exact mem_connectedComponentIn hx
    · exact iUnion_subset fun w => (gap_bounds w).2
  · intro J hJ
    change J ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet at hJ
    rw [exercise_4_3_23_a.2] at hJ
    obtain ⟨w, rfl⟩ := hJ
    refine ⟨w.length, ?_⟩
    rw [(p385_l71 _).1]
    exact ⟨⟨w, rfl⟩, rfl⟩

abbrev OpenDenseUnionOfComplementaryMiddleThirds := p387_l17

theorem p387_l22 :
    CantorComplementaryEndpoints ⊆ cantorSet ∧
    ∀ w, cantorLeft w ∈ CantorComplementaryEndpoints ∧
      cantorRight w ∈ CantorComplementaryEndpoints := by
  constructor
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hx
    have hn := boundary_outside p387_l17.1 hJ hxJ
    obtain ⟨y, _, rfl⟩ := hJ
    have hs := (connectedComponentIn_subset CantorGapOpenSet y).trans
      ((p257_l15 0).2.1.trans Ioo_subset_Icc_self)
    rw [p386_l32.1]
    exact ⟨closure_minimal hs isClosed_Icc (frontier_subset_closure hxJ), hn⟩
  · intro w
    have he : frontier (CantorGapInterval w) = {cantorLeft w, cantorRight w} :=
      frontier_Ioo (gap_bounds w).1
    have hs : frontier (CantorGapInterval w) ⊆ CantorComplementaryEndpoints :=
      fun _ hx => mem_iUnion₂.mpr ⟨_, gap_component w, hx⟩
    rw [he] at hs
    exact ⟨hs (mem_insert _ _), hs (mem_insert_of_mem _ (mem_singleton _))⟩

abbrev ComplementaryEndpointsSurviveEveryRemoval := p387_l22

private theorem gap_in_block (n : ℕ) (w : Fin n → Bool) :
    CantorGapInterval (List.ofFn w) ⊆ Block n w := by
  obtain ⟨hl, hr⟩ := gap_inside n w
  exact fun _ hx => ⟨(hl.trans hx.1).le, (hx.2.trans hr).le⟩

private theorem removal_in_block (n : ℕ) (w : Fin n → Bool) {x : ℝ} (hx : x ∈ Block n w) :
    x ∈ CantorRemoval n ↔ x ∈ CantorGapInterval (List.ofFn w) := by
  change x ∈ ⋃₀ CantorGapStage n ↔ _
  rw [stage_words, sUnion_range, mem_iUnion]
  constructor
  · rintro ⟨v, hv⟩
    by_cases h : w = v
    · exact h.symm ▸ hv
    exact (disjoint_left.mp ((exercise_4_4_9_a n).2.2.2.2 w v h) hx
      (gap_in_block n v hv)).elim
  · exact fun h => ⟨w, h⟩

/-- The two children of a given block each retain a point of the final set. -/
theorem p387_l10 (n : ℕ) (L : Set ℝ) (hL : L ∈ ComponentIntervals (preCantorSet n)) :
    ∃ a c d b : ℝ, a < c ∧ c < d ∧ d < b ∧ L = Icc a b ∧
      preCantorSet (n + 1) ∩ L = Icc a c ∪ Icc d b ∧
      ComponentIntervals (preCantorSet (n + 1) ∩ L) = {Icc a c, Icc d b} ∧
      c ∈ cantorSet ∧ d ∈ cantorSet := by
  rw [(p385_l72 n).2.1] at hL
  obtain ⟨w, rfl⟩ := hL
  let a := CantorBlockEndpoint n w 0
  let b := CantorBlockEndpoint n w 1
  let c := cantorLeft (List.ofFn w)
  let d := cantorRight (List.ofFn w)
  have hac : a < c := (gap_inside n w).1
  have hcd : c < d := (gap_bounds (List.ofFn w)).1
  have hdb : d < b := (gap_inside n w).2
  have hs : Block n w ⊆ preCantorSet n := by
    rw [(p385_l72 n).1]
    exact subset_iUnion (Block n) w
  have he : preCantorSet (n + 1) ∩ Block n w = Icc a c ∪ Icc d b := by
    rw [next_remainder]
    ext x
    constructor
    · rintro ⟨⟨_, hn⟩, hx⟩
      have h : x ∉ Ioo c d := fun h => hn ((removal_in_block n w hx).mpr h)
      rcases le_or_gt x c with hxc | hcx
      · exact Or.inl ⟨hx.1, hxc⟩
      exact Or.inr ⟨le_of_not_gt fun hxd => h ⟨hcx, hxd⟩, hx.2⟩
    · intro hx
      have hin : x ∈ Block n w := by
        rcases hx with h | h
        · exact ⟨h.1, h.2.trans (hcd.trans hdb).le⟩
        · exact ⟨(hac.trans hcd).le.trans h.1, h.2⟩
      refine ⟨⟨hs hin, ?_⟩, hin⟩
      intro h
      have hg : x ∈ Ioo c d := (removal_in_block n w hin).mp h
      rcases hx with hl | hr
      · exact hg.1.not_ge hl.2
      · exact hg.2.not_ge hr.1
  refine ⟨a, c, d, b, hac, hcd, hdb, rfl, he, ?_,
    p387_l22.1 (p387_l22.2 _).1, p387_l22.1 (p387_l22.2 _).2⟩
  have hd : Disjoint (Icc a c) (Icc d b) :=
    disjoint_left.mpr fun _ hx hy => hcd.not_ge (hy.1.trans hx.2)
  rw [he, ← sUnion_pair]
  refine closed_components ((finite_singleton _).insert _) ?_
    (pairwise_pair.mpr fun _ => ⟨hd, hd.symm⟩)
  intro I hI
  rcases mem_insert_iff.mp hI with rfl | hI
  · exact ⟨nonempty_Icc.mpr hac.le, isClosed_Icc, isPreconnected_Icc⟩
  · rw [mem_singleton_iff] at hI
    subst I
    exact ⟨nonempty_Icc.mpr hdb.le, isClosed_Icc, isPreconnected_Icc⟩

abbrev BothCantorChildrenContainSurvivingPoints := p387_l10

theorem p387_l07 (x : ℝ) (hx : x ∈ cantorSet) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ cantorSet, 0 < |y - x| ∧ |y - x| < ε := by
  obtain ⟨u, _, hu, ht, _⟩ := (Chapter05.note_112 x).2 hx
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  refine ⟨u n, (hu n).1, abs_pos.mpr (sub_ne_zero.mpr (hu n).2.1), ?_⟩
  simpa only [Real.dist_eq] using hn

abbrev DistinctCantorPointsArbitrarilyNear := p387_l07

theorem p385_l15 :
    cantorSet ⊆ Icc (0 : ℝ) 1 ∧ NonemptyPerfect cantorSet ∧
      IsNowhereDense cantorSet ∧ NowhereDenseIn cantorSet (Icc 0 1) ∧
      IsOpen CantorGapOpenSet ∧ DenseIn CantorGapOpenSet (Icc 0 1) ∧
      cantorSet = Icc 0 1 \ CantorGapOpenSet := by
  refine ⟨cantorSet_subset_unitInterval, ⟨⟨0, zero_mem_cantorSet⟩, isClosed_cantorSet, ?_⟩,
    p376_l24.2, ?_, p387_l17.1, p387_l17.2.1, p386_l32.1⟩
  · refine preperfect_iff_subset_derivedSet.mpr fun x hx => (p244_l18 _ _).mpr ?_
    intro ε hε
    obtain ⟨y, hy, hp, hl⟩ := p387_l07 x hx ε hε
    rw [← Real.ball_eq_Ioo]
    exact ⟨y, ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), hy⟩,
      sub_ne_zero.mp (abs_pos.mp hp)⟩
  · have ht : (Icc (0 : ℝ) 1).Nontrivial :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
    apply (exercise_6_3_5_iff _ _ ordConnected_Icc ht).mpr
    intro a b hab _ hd
    apply (p386_l39 hab).2
    exact fun _ hx => isClosed_cantorSet.closure_subset (hd hx)

abbrev PerfectNowhereDenseRemainderOfTheUnitInterval := p385_l15

theorem p387_l20 :
    CantorComplementaryIntervals.Pairwise (fun I J => Disjoint (frontier I) (frontier J)) := by
  apply (separate_iff p387_l17.1).mp
  refine ⟨p387_l17.1.isClosed_compl, preperfect_iff_subset_derivedSet.mpr ?_⟩
  intro x hx
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · have hxK : x ∈ cantorSet := by rw [p386_l32.1]; exact ⟨h, hx⟩
    exact derivedSet_mono cantorSet CantorGapOpenSetᶜ (fun _ hy hG => hG.2 hy)
      (preperfect_iff_subset_derivedSet.mp p385_l15.2.1.2.acc hxK)
  · have hs : (Icc (0 : ℝ) 1)ᶜ ⊆ CantorGapOpenSetᶜ :=
      fun _ hy hG => hy (Ioo_subset_Icc_self hG.1)
    exact derivedSet_mono _ _ hs
      (preperfect_iff_subset_derivedSet.mp isClosed_Icc.isOpen_compl.preperfect h)

abbrev DifferentCantorGapsHaveSeparateEndpoints := p387_l20

theorem exercise_6_5_1 : closure CantorComplementaryEndpoints = cantorSet := by
  refine Subset.antisymm (closure_minimal p387_l22.1 isClosed_cantorSet) ?_
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
  have hm : x ∈ preCantorSet n := mem_iInter.mp hx n
  rw [(p385_l72 n).1, mem_iUnion] at hm
  obtain ⟨w, hw⟩ := hm
  have hy : cantorLeft (List.ofFn w) ∈ Block n w :=
    ⟨(gap_inside n w).1.le, ((gap_bounds _).1.trans (gap_inside n w).2).le⟩
  refine ⟨_, (p387_l22.2 (List.ofFn w)).1, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rw [← (coordinates n w).1] at hn
  constructor <;> linarith only [hw.1, hw.2, hy.1, hy.2, hn]

abbrev ClosureOfComplementaryEndpointsIsCantorSet := exercise_6_5_1

theorem p387_l23 :
    CantorComplementaryEndpoints.Countable ∧ ¬ (closure CantorComplementaryEndpoints).Countable ∧
      ¬ (cantorSet \ CantorComplementaryEndpoints).Countable ∧
      cantorSet \ CantorComplementaryEndpoints ⊆ derivedSet CantorComplementaryEndpoints := by
  have hc : CantorComplementaryEndpoints.Countable := by
    apply note_4_6_5_endpoints.1.mono
    intro x hx
    obtain ⟨I, hI, h⟩ := mem_iUnion₂.mp hx
    change I ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet at hI
    rw [exercise_4_3_23_a.2] at hI
    obtain ⟨w, rfl⟩ := hI
    obtain ⟨hl, hr⟩ := p387_l22.2 w
    obtain ⟨hlt, hs⟩ := gap_bounds w
    have he : frontier (CantorGapInterval w) = {cantorLeft w, cantorRight w} := frontier_Ioo hlt
    rw [he, mem_insert_iff, mem_singleton_iff] at h
    exact ⟨_, p387_l22.1 hl, _, p387_l22.1 hr, hlt,
      disjoint_left.mpr fun _ hy => (hs hy).2, h⟩
  rw [exercise_6_5_1]
  refine ⟨hc, exercise_4_6_5.2, fun h => exercise_4_6_5.2 (h.of_sdiff hc), ?_⟩
  intro x hx
  have hm := hx.1
  rw [← exercise_6_5_1, closure_eq_self_union_derivedSet] at hm
  simp only [mem_union] at hm
  exact hm.resolve_left hx.2

abbrev UncountablyManyNonendpointLimitsOfCountablyManyEndpoints := p387_l23

open MeasureTheory in
/-- The length argument also works for any disjoint sequence of open intervals. -/
theorem p388_l14 (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (hd : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hs : (⋃ n, Ioo (a n) (b n)) ⊆ Icc 0 1)
    (hlen : HasSum (fun n => b n - a n) 1) {c d : ℝ} (hcd : c < d) :
    ¬ Ioo c d ⊆ Icc 0 1 \ ⋃ n, Ioo (a n) (b n) := by
  intro h
  have hv : volume (⋃ n, Ioo (a n) (b n)) = ENNReal.ofReal 1 := by
    rw [measure_iUnion (f := fun n => Ioo (a n) (b n)) hd (fun _ => measurableSet_Ioo)]
    simp_rw [Real.volume_Ioo]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sub_nonneg.mpr (hab n).le) hlen.summable,
      hlen.tsum_eq]
  have hdis : Disjoint (⋃ n, Ioo (a n) (b n)) (Ioo c d) :=
    disjoint_left.mpr fun _ hy hx => (h hx).2 hy
  have hle := measure_mono (μ := volume) (union_subset hs (h.trans sdiff_subset))
  rw [measure_union hdis measurableSet_Ioo, hv, Real.volume_Ioo, Real.volume_Icc,
    sub_zero, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hcd.le),
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
  linarith

abbrev FullLengthDeletionsLeaveNoInterval := @p388_l14

end

end Bruckner.ElementaryRealAnalysis.Chapter06
