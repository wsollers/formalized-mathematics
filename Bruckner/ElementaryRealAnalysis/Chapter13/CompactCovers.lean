import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSetsDiscrete
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sequences

/-! §13.12.3. Covers are families of ambient open sets, even for a proper
subset. Index zero is the first term of a sequence. The countable reduction
uses Note 361, so the argument never needs a countable basis for the ambient
space when only the covered subset is separable. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter TopologicalSpace
open scoped Topology

variable {X : Type*} [MetricSpace X] {K : Set X} {C : Set (Set X)}

theorem p911_l11 (A : Set ℝ) :
    Chapter04.HeineBorelProperty A ↔ IsClosed A ∧ Bornology.IsBounded A :=
  Chapter04.theorem_4_33 A

abbrev RealIntervalCoverCharacterization := p911_l11

abbrev p911_l16 (K : Set X) (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, IsOpen U) ∧ K ⊆ ⋃₀ C

abbrev MetricOpenCover := @p911_l16

abbrev p911_l23 (K : Set X) : Prop :=
  ∀ C, MetricOpenCover K C → ∃ D ⊆ C, D.Finite ∧ K ⊆ ⋃₀ D

abbrev MetricHeineBorel := @p911_l23

/-- Take one index for each member of the finite subfamily. -/
theorem finiteIndicesOfMetricCover (h : MetricHeineBorel K) {ι : Type*}
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ S : Set ι, S.Finite ∧ K ⊆ ⋃ i ∈ S, U i := by
  have hC : MetricOpenCover K (range U) :=
    ⟨forall_mem_range.mpr ho, by rwa [sUnion_range]⟩
  obtain ⟨D, hD, hf, hd⟩ := h _ hC
  obtain ⟨S, _, hs, he⟩ := hf.exists_subset_finite_image_eq
    (show D ⊆ U '' univ by rwa [image_univ])
  exact ⟨S, hs, by rwa [← sUnion_image, he]⟩

theorem p911_l23_iff : MetricHeineBorel K ↔ IsCompact K := by
  constructor
  · intro h
    refine isCompact_of_finite_subcover fun U ho hc => ?_
    obtain ⟨s, hf, hs⟩ := finiteIndicesOfMetricCover h U ho hc
    exact ⟨hf.toFinset, by simpa only [hf.mem_toFinset] using hs⟩
  · intro hk C hC
    obtain ⟨D, hD, hf, hc⟩ := hk.elim_finite_subcover_image (b := C)
      (c := fun U => U) hC.1 (by rw [← sUnion_eq_biUnion]; exact hC.2)
    exact ⟨D, hD, hf, by rw [sUnion_eq_biUnion]; exact hc⟩

abbrev MetricFiniteSubcoversIffCompact := @p911_l23_iff

theorem note_361_balls {D : Set X} (hd : D.Countable) :
    (range (fun i : D × ℕ => Metric.ball i.1.val (unitFraction13 i.2))).Countable := by
  letI : Countable D := hd.to_subtype
  exact countable_range _

abbrev CountablyManyReciprocalRadiusBalls := @note_361_balls

theorem note_361 {D : Set X} (hd : D.Countable) (hk : K ⊆ closure D)
    (hc : MetricOpenCover K C) :
    ∃ S ⊆ C, S.Countable ∧ K ⊆ ⋃₀ S := by
  let B := range (fun i : D × ℕ => Metric.ball i.1.val (unitFraction13 i.2))
  let A := {V ∈ B | ∃ U ∈ C, V ⊆ U}
  have ha : A.Countable := (note_361_balls hd).mono (fun _ h => h.1)
  letI : Countable A := ha.to_subtype
  choose G hG hsub using fun V : A => V.property.2
  refine ⟨range G, range_subset_iff.mpr hG, countable_range _, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hc.2 hx)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hc.1 U hU) x hxU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  have hrn : 0 < unitFraction13 n := by unfold unitFraction13; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hk hx) _ hrn
  have hsmall : Metric.ball y (unitFraction13 n) ⊆ U := by
    intro z hz
    apply hball
    have hn' : unitFraction13 n < r / 2 := hn
    exact Metric.mem_ball.mpr (by
      linarith only [Metric.mem_ball.mp hz, hxy, hn', dist_triangle_right z x y])
  let V : A := ⟨Metric.ball y (unitFraction13 n),
    ⟨⟨(⟨y, hy⟩, n), rfl⟩, U, hU, hsmall⟩⟩
  exact mem_sUnion.mpr ⟨G V, mem_range_self V, hsub V (Metric.mem_ball.mpr hxy)⟩

abbrev SelectOneCoverMemberPerAdmissibleBall := @note_361

theorem exercise_13_12_30 [SeparableSpace X] (hc : MetricOpenCover univ C) :
    ∃ S ⊆ C, S.Countable ∧ (Set.univ : Set X) ⊆ ⋃₀ S := by
  obtain ⟨D, hd, hD⟩ := exists_countable_dense X
  exact note_361 hd (fun x _ => hD x) hc

abbrev LindelofForSeparableMetricSpaces := @exercise_13_12_30

theorem p911_l25 {u : ℕ → X} (hu : ∀ n, u n ∈ K) :
    let U := fun n => (closure (u '' Ici n))ᶜ
    Monotone U ∧ (∀ n, IsOpen (U n)) ∧ (∀ n, ¬ K ⊆ U n) ∧
      ∀ S : Set ℕ, S.Finite → ¬ K ⊆ ⋃ i ∈ S, U i := by
  refine ⟨fun i j hij => compl_subset_compl.mpr
    (closure_mono (image_mono (Ici_subset_Ici.mpr hij))),
    fun _ => isClosed_closure.isOpen_compl, ?_, ?_⟩
  · exact fun n h => h (hu n) (subset_closure (mem_image_of_mem u (mem_Ici.mpr le_rfl)))
  · intro S hs h
    obtain ⟨N, hN⟩ := hs.bddAbove
    obtain ⟨i, hi, hni⟩ := mem_iUnion₂.mp (h (hu N))
    exact hni (subset_closure (mem_image_of_mem u (mem_Ici.mpr (hN hi))))

abbrev OpenTailComplementsHaveNoFiniteSubcover := @p911_l25

theorem p912_l04 (h : MetricHeineBorel K) {u : ℕ → X} (hu : ∀ n, u n ∈ K) :
    (K ∩ ⋂ n, closure (u '' Ici n)).Nonempty := by
  have htail := p911_l25 hu
  by_contra hempty
  have hc : K ⊆ ⋃ n, (closure (u '' Ici n))ᶜ := by
    intro x hx
    by_contra hn
    exact hempty ⟨x, hx, mem_iInter.mpr fun n => by
      by_contra hnot
      exact hn (mem_iUnion.mpr ⟨n, hnot⟩)⟩
  obtain ⟨s, hf, hs⟩ := finiteIndicesOfMetricCover h
    (fun n => (closure (u '' Ici n))ᶜ) htail.2.1 hc
  exact htail.2.2.2 s hf hs

abbrev FiniteSubcoverPropertyGivesCommonTailPoint := @p912_l04

theorem p912_l10 {u : ℕ → X} {x : X} (hx : x ∈ ⋂ n, closure (u '' Ici n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  (mapClusterPt_atTop_iff_forall_mem_closure.mpr (mem_iInter.mp hx)).tendsto_subseq

abbrev CommonTailClosurePointIsSubsequenceLimit := @p912_l10

theorem p912_l13 (hk : IsSeqCompact K) (hc : MetricOpenCover K C) :
    SeparableSpace K ∧ ∃ S ⊆ C, S.Countable ∧ K ⊆ ⋃₀ S := by
  have hs := hk.totallyBounded.isSeparable
  refine ⟨hs.separableSpace, ?_⟩
  obtain ⟨D, hd, hD⟩ := hs
  exact note_361 hd hD hc

abbrev SequentialCompactnessGivesCountableSubcovers := @p912_l13

theorem p912_l25 (hk : IsSeqCompact K) {u : ℕ → X} (hu : ∀ n, u n ∈ K)
    (havoid : ∀ x ∈ K, ∀ᶠ n in atTop, u n ≠ x) :
    ∃ x ∈ K, AccPt x (𝓟 (range u)) ∧ ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, u n ∈ U := by
  obtain ⟨x, hx, φ, hφ, ht⟩ := hk hu
  have hcluster : MapClusterPt x atTop u := MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt
  have hf := mapClusterPt_iff_frequently.mp hcluster
  refine ⟨x, hx, accPt_iff_nhds.mpr ?_, hf⟩
  intro U hU
  obtain ⟨n, hn, hne⟩ := ((hf U hU).and_eventually (havoid x hx)).exists
  exact ⟨u n, ⟨hn, mem_range_self n⟩, hne⟩

abbrev EscapingSequenceHasAnAccumulationPointOfItsRange := @p912_l25

theorem p912_l17 (hk : IsSeqCompact K) (hc : MetricOpenCover K C) (hct : C.Countable) :
    ∃ D ⊆ C, D.Finite ∧ K ⊆ ⋃₀ D := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Subset.rfl, finite_empty, hc.2⟩
  obtain ⟨U, rfl⟩ := hct.exists_eq_range hne
  by_contra h
  have miss (n : ℕ) : ∃ x ∈ K, ∀ i ≤ n, x ∉ U i := by
    have hn : ¬ K ⊆ ⋃₀ (U '' Iic n) :=
      fun hs => h ⟨U '' Iic n, image_subset_range _ _, (finite_le_nat n).image U, hs⟩
    obtain ⟨x, hx, hmiss⟩ := Set.not_subset.mp hn
    exact ⟨x, hx, fun i hi hxU => hmiss
      (mem_sUnion.mpr ⟨U i, mem_image_of_mem U (mem_Iic.mpr hi), hxU⟩)⟩
  choose u hu hmiss using miss
  have havoid (x : X) (hx : x ∈ K) : ∀ᶠ n in atTop, u n ≠ x := by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_sUnion.mp (hc.2 hx)
    exact (eventually_ge_atTop j).mono fun n hn he => hmiss n j hn (he.symm ▸ hj)
  obtain ⟨x, hx, _, hf⟩ := p912_l25 hk hu havoid
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_sUnion.mp (hc.2 hx)
  have hev := hf (U j) ((hc.1 (U j) (mem_range_self j)).mem_nhds hj)
  obtain ⟨n, hn, hmem⟩ := frequently_atTop.mp hev j
  exact hmiss n j hn hmem

abbrev CountableCoverHasFiniteSubcoverBySubsequence := @p912_l17

theorem theorem_13_94 (K : Set X) : IsSeqCompact K ↔ MetricHeineBorel K := by
  constructor
  · intro hk C hc
    obtain ⟨S, hS, hct, hs⟩ := (p912_l13 hk hc).2
    obtain ⟨D, hd, hf, hcov⟩ := p912_l17 (C := S) hk
      ⟨fun U hU => hc.1 U (hS hU), hs⟩ hct
    exact ⟨D, hd.trans hS, hf, hcov⟩
  · intro h u hu
    obtain ⟨x, hx, hx'⟩ := p912_l04 h hu
    exact ⟨x, hx, p912_l10 hx'⟩

abbrev BolzanoWeierstrassIffHeineBorelInMetricSpaces := @theorem_13_94

private theorem boundedRangeObstruction (u : ℕ → X) (hb : Bornology.IsBounded (range u))
    (hn : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, ¬ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ ¬ MetricHeineBorel K := by
  refine ⟨closure (range u), isClosed_closure, hb.closure, fun h => ?_⟩
  obtain ⟨x, _, φ, hφ, ht⟩ := ((theorem_13_94 _).mpr h)
    (fun n => subset_closure (mem_range_self (f := u) n))
  exact hn φ hφ x ht

theorem p911_l14 :
    ∃ (m : MetricSpace ℕ) (K : Set ℕ), @IsClosed ℕ m.toUniformSpace.toTopologicalSpace K ∧
      @Bornology.IsBounded ℕ m.toBornology K ∧ ¬ @MetricHeineBorel ℕ m K := by
  obtain ⟨m, u, hb, hn⟩ := exercise_13_5_7
  exact ⟨m, @boundedRangeObstruction ℕ m u hb hn⟩

abbrev ClosedBoundedNeedNotHaveFiniteSubcovers := p911_l14

end Bruckner.ElementaryRealAnalysis.Chapter13
