import Hunter.AnIntroductionToRealAnalysis.Chapter01.DerivedSets
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Tactic.Choose

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set Filter Topology

abbrev definition_1_37 (s : Set ℝ) := IsSeqCompact s
abbrev SequentialCompactness := definition_1_37

abbrev p012_l34 {ι : Type*} (K : Set ℝ) (U : ι → Set ℝ) :=
  (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i

abbrev OpenCoverOf := @p012_l34

abbrev p012_l41 {ι : Type*} (K : Set ℝ) (U : ι → Set ℝ) (t : Finset ι) :=
  K ⊆ ⋃ i ∈ t, U i

abbrev CoversWith := @p012_l41

theorem definition_1_42 (K : Set ℝ) :
    IsCompact K ↔ ∀ {ι : Type} (U : ι → Set ℝ), p012_l34 K U → ∃ t, p012_l41 K U t := by
  constructor
  · intro h ι U hU
    exact h.elim_finite_subcover U hU.1 hU.2
  · intro h
    exact isCompact_iff_finite_subcover.mpr (fun {_} U ho hc => h U ⟨ho, hc⟩)

abbrev FiniteSubcoverCriterion := definition_1_42

theorem theorem_1_46 (K : Set ℝ) : IsCompact K ↔ IsClosed K ∧ TwoSidedBounds K := by
  simp only [Metric.isCompact_iff_isClosed_bounded, isBounded_iff_bddBelow_bddAbove,
    TwoSidedBounds, definition_1_1]

abbrev RealHeineBorel := theorem_1_46

theorem p014_l06 (K : Set ℝ) : IsSeqCompact K ↔ IsCompact K :=
  isCompact_iff_isSeqCompact.symm

abbrev CompactnessEquivalence := p014_l06

theorem theorem_1_40 (K : Set ℝ) : IsSeqCompact K ↔ IsClosed K ∧ TwoSidedBounds K :=
  (p014_l06 K).trans (theorem_1_46 K)

abbrev RealSequentialCompactness := theorem_1_40

theorem p011_l28 (a b : ℝ) : IsCompact (Icc a b) ∧ IsCompact cantorSet :=
  ⟨isCompact_Icc, isCompact_cantorSet⟩

abbrev SegmentAndCantorCompactness := p011_l28

theorem p011_l30 {K : Set ℝ} (hk : IsCompact K) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ K) :
    ∃ x ∈ K, MapClusterPt x atTop u ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, hx, φ, hφ, ht⟩ := hk.tendsto_subseq hu
  exact ⟨x, hx, MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt, φ, hφ, ht⟩

abbrev CompactClusterSubsequence := @p011_l30

theorem p011_l39_counterexample :
    reciprocal 0 = 1 ∧ reciprocal 0 ∉ Ioo (0 : ℝ) 1 := by
  simp [reciprocal, counting]

abbrev FirstReciprocalExcluded := p011_l39_counterexample

def tailReciprocal (n : ℕ) := reciprocal (n + 1)

theorem p011_l39_corrected :
    (∀ i, tailReciprocal i ∈ Ioo (0 : ℝ) 1) ∧ Tendsto tailReciprocal atTop (𝓝 0) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (reciprocal ∘ φ) atTop (𝓝 0) ∧ Tendsto (tailReciprocal ∘ φ) atTop (𝓝 0) ∧
      ¬ ∃ x ∈ Ioo (0 : ℝ) 1, Tendsto (tailReciprocal ∘ φ) atTop (𝓝 x) := by
  have ht : Tendsto tailReciprocal atTop (𝓝 0) := reciprocal_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨fun i => ⟨reciprocal_pos _, ?_⟩, ht, fun φ hφ => ?_⟩
  · have h : 1 < counting (i + 1) := lt_add_of_pos_left _ (Nat.cast_pos.mpr (Nat.succ_pos i))
    exact (div_lt_iff₀ (zero_lt_one.trans h)).mpr (by simpa using h)
  · have h := ht.comp hφ.tendsto_atTop
    exact ⟨reciprocal_tendsto.comp hφ.tendsto_atTop, h,
      fun ⟨_, hx, hh⟩ => hx.1.ne (tendsto_nhds_unique h hh)⟩

abbrev ReciprocalTailEscapes := p011_l39_corrected

theorem example_1_38 : ¬ IsSeqCompact (Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨x, hx, φ, hφ, ht⟩ := h p011_l39_corrected.1
  exact (p011_l39_corrected.2.2 φ hφ).2.2 ⟨x, hx, ht⟩

abbrev OpenUnitNotSequentiallyCompact := example_1_38

theorem example_1_39 :
    IsClosed positiveIntegers ∧ ¬ IsSeqCompact positiveIntegers ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (counting ∘ φ) atTop atTop ∧
      ¬ ∃ x, Tendsto (counting ∘ φ) atTop (𝓝 x) := by
  refine ⟨(p010_l19 _).mpr (by rw [example_1_30]; exact empty_subset _),
    fun h => example_1_2.2.2 ((theorem_1_40 _).mp h).2, fun φ hφ => ?_⟩
  have h := counting_tendsto.comp hφ.tendsto_atTop
  exact ⟨h, fun ⟨x, hx⟩ => not_tendsto_nhds_of_tendsto_atTop h x hx⟩

abbrev CountingSubsequencesDiverge := example_1_39

theorem p012_l09 {K : Set ℝ} (hk : IsSeqCompact K) {u : ℕ → ℝ} {x : ℝ}
    (hu : ∀ n, u n ∈ K) (ht : Tendsto u atTop (𝓝 x)) :
    x ∈ K ∧ ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 x) :=
  ⟨((theorem_1_40 K).mp hk).1.isSeqClosed hu ht, fun _ h => ht.comp h.tendsto_atTop⟩

abbrev SubsequenceLimitRetention := @p012_l09

theorem p012_l12 {K : Set ℝ} (hk : ¬ TwoSidedBounds K) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ K) ∧ Tendsto (fun n => |u n|) atTop atTop ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ TwoSidedBounds (range (u ∘ φ)) ∧
        ¬ ∃ x, Tendsto (u ∘ φ) atTop (𝓝 x) := by
  rw [p005_l16] at hk
  push Not at hk
  choose f hf hlarge using hk
  let u : ℕ → ℝ := fun n => f (counting n)
  have ht : Tendsto (fun n => |u n|) atTop atTop :=
    tendsto_atTop_mono (fun n => (hlarge (counting n)).le) counting_tendsto
  refine ⟨u, fun _ => hf _, ht, fun φ hφ => ?_⟩
  have hs : Tendsto (fun i => |(u ∘ φ) i|) atTop atTop := ht.comp hφ.tendsto_atTop
  constructor
  · intro hb
    obtain ⟨R, hr⟩ := (p005_l16 _).mp hb
    obtain ⟨i, hi⟩ := (hs.eventually (eventually_gt_atTop R)).exists
    exact hi.not_ge (hr _ (mem_range_self i))
  · rintro ⟨x, hx⟩
    exact not_tendsto_nhds_of_tendsto_atTop hs |x| hx.abs

abbrev EscapeFromUnboundedSets := @p012_l12

theorem p012_l16 {K : Set ℝ} (hb : TwoSidedBounds K) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ K) :
    TwoSidedBounds (range u) ∧
    ∃ x ∈ closure K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  have h : range u ⊆ K := by rintro _ ⟨i, rfl⟩; exact hu i
  exact ⟨⟨hb.1.mono h, hb.2.mono h⟩,
    tendsto_subseq_of_bounded (isBounded_iff_bddBelow_bddAbove.mpr hb) hu⟩

abbrev BoundedSubsequenceExtraction := @p012_l16

theorem proposition_1_41_counterexample :
    IsSeqCompact (∅ : Set ℝ) ∧ ¬ (∃ x, IsGreatest (∅ : Set ℝ) x) ∧
      ¬ (∃ x, IsLeast (∅ : Set ℝ) x) :=
  ⟨isCompact_empty.isSeqCompact, example_1_4_counterexample.2⟩

abbrev EmptyCompactExtremaFailure := proposition_1_41_counterexample

theorem proposition_1_41_corrected {K : Set ℝ} (hk : IsSeqCompact K) (hn : K.Nonempty) :
    IsGreatest K (sSup K) ∧ IsLeast K (sInf K) := by
  obtain ⟨hc, hl, hu⟩ := (theorem_1_40 K).mp hk
  exact ⟨hc.isGreatest_csSup hn hu, hc.isLeast_csInf hn hl⟩

abbrev NonemptyCompactExtrema := @proposition_1_41_corrected

theorem p012_l25 {K : Set ℝ} (hn : K.Nonempty) (hb : TwoSidedBounds K) :
    ∃ u v : ℕ → ℝ, (∀ i, u i ∈ K ∧ sSup K - reciprocal i < u i ∧ u i ≤ sSup K) ∧
      (∀ i, v i ∈ K ∧ sInf K ≤ v i ∧ v i < sInf K + reciprocal i) ∧
      Tendsto u atTop (𝓝 (sSup K)) ∧ Tendsto v atTop (𝓝 (sInf K)) := by
  choose u hu hl using fun i => exists_lt_of_lt_csSup hn (sub_lt_self (sSup K) (reciprocal_pos i))
  choose v hv hr using fun i => exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf K) (reciprocal_pos i))
  have hu' (i) := le_csSup hb.2 (hu i)
  have hv' (i) := csInf_le hb.1 (hv i)
  refine ⟨u, v, fun i => ⟨hu i, hl i, hu' i⟩, fun i => ⟨hv i, hv' i, hr i⟩, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := sSup K)).sub reciprocal_tendsto
    rw [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun i => (hl i).le) hu'
  · have h := (tendsto_const_nhds (x := sInf K)).add reciprocal_tendsto
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hv' (fun i => (hr i).le)

abbrev ApproximatingOptimalBounds := @p012_l25

theorem p014_l04 {ι : Type*} (a b : ℝ) (U : ι → Set ℝ) (hU : p012_l34 (Icc a b) U) :
    ∃ t, p012_l41 (Icc a b) U t :=
  isCompact_Icc.elim_finite_subcover U hU.1 hU.2

abbrev SegmentSubcover := @p014_l04

end Hunter.AnIntroductionToRealAnalysis.Chapter01
