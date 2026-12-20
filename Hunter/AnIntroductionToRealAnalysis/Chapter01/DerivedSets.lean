import Hunter.AnIntroductionToRealAnalysis.Chapter01.ClosedSets
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set Filter Topology

theorem definition_1_28 (s : Set ℝ) (x : ℝ) :
    x ∈ derivedSet s ↔ ∀ r > 0, ∃ y ∈ s, y ≠ x ∧ y ∈ Ioo (x - r) (x + r) := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h r hr
    obtain ⟨y, ⟨hy, hs⟩, hne⟩ :=
      h _ ((definition_1_16 x _).mpr ⟨r, hr, Subset.rfl⟩)
    exact ⟨y, hs, hne, hy⟩
  · intro h U hU
    obtain ⟨r, hr, hsub⟩ := (definition_1_16 x U).mp hU
    obtain ⟨y, hy, hne, hi⟩ := h r hr
    exact ⟨y, ⟨hsub hi, hy⟩, hne⟩

abbrev AccumulationIntervals := definition_1_28

theorem p010_l13 {s U : Set ℝ} {x : ℝ} (h : x ∈ derivedSet s) (hU : U ∈ 𝓝 x) :
    (U ∩ s).Infinite :=
  Set.Infinite.of_accPt ((mem_derivedSet.mp h).nhds_inter hU)

abbrev InfiniteLocalIntersection := @p010_l13

theorem definition_1_29 (s : Set ℝ) (x : ℝ) :
    x ∈ derivedSet s ↔ ∃ u : ℕ → ℝ, (∀ i, u i ∈ s ∧ u i ≠ x) ∧ Tendsto u atTop (𝓝 x) := by
  simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    mem_closure_iff_seq_limit, Set.mem_sdiff, mem_singleton_iff]

abbrev AccumulationSequences := definition_1_29

theorem p010_l19 (s : Set ℝ) : IsClosed s ↔ derivedSet s ⊆ s :=
  isClosed_iff_derivedSet_subset s

abbrev ClosedByAccumulation := p010_l19

private lemma cluster_of_derived_range {u : ℕ → ℝ} {x : ℝ} (h : x ∈ derivedSet (range u)) :
    MapClusterPt x atTop u := by
  apply mapClusterPt_iff_frequently.mpr
  intro U hU hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  refine p010_l13 h hU ((finite_range (fun i : Fin N => u i.val)).subset ?_)
  rintro _ ⟨hy, i, rfl⟩
  exact ⟨⟨i, lt_of_not_ge (fun hi => hN i hi hy)⟩, rfl⟩

theorem example_1_30 : derivedSet positiveIntegers = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨φ, hφ, ht⟩ := (cluster_of_derived_range (u := counting) hx).tendsto_subseq
  exact not_tendsto_nhds_of_tendsto_atTop (counting_tendsto.comp hφ.tendsto_atTop) x ht

abbrev CountingHasNoAccumulation := example_1_30

theorem example_1_31 :
    Tendsto reciprocal atTop (𝓝 0) ∧
    (∀ U ∈ 𝓝 (0 : ℝ), ∀ᶠ i in atTop, reciprocal i ∈ U) ∧
    derivedSet reciprocalSet = {0} ∧ (0 : ℝ) ∉ reciprocalSet := by
  refine ⟨reciprocal_tendsto, fun _ h => reciprocal_tendsto.eventually h, ?_, example_1_5.2.2⟩
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨φ, hφ, ht⟩ := (cluster_of_derived_range (u := reciprocal) h).tendsto_subseq
    exact tendsto_nhds_unique ht (reciprocal_tendsto.comp hφ.tendsto_atTop)
  · rintro rfl
    exact (definition_1_29 _ _).mpr ⟨reciprocal,
      fun i => ⟨mem_range_self i, (reciprocal_pos i).ne'⟩, reciprocal_tendsto⟩

abbrev UniqueReciprocalAccumulation := example_1_31

theorem example_1_32 {a b : ℝ} (hab : a < b) :
    derivedSet (Ioo a b) = Icc a b ∧ derivedSet (Icc a b) = Icc a b ∧
    Ioo a b ⊆ derivedSet (Ioo a b) ∧ {a, b} ⊆ derivedSet (Ioo a b) \ Ioo a b := by
  have h : (Icc a b).Nontrivial :=
    ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hc : derivedSet (Icc a b) = Icc a b :=
    (perfect_iff_eq_derivedSet.mp ⟨isClosed_Icc, isPreconnected_Icc.preperfect_of_nontrivial h⟩).symm
  have ho : derivedSet (Ioo a b) = Icc a b := by
    rw [← derivedSet_closure, closure_Ioo hab.ne, hc]
  refine ⟨ho, hc, by rw [ho]; exact Ioo_subset_Icc_self, ?_⟩
  rw [ho]
  intro x hx
  rw [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨⟨le_rfl, hab.le⟩, fun h' => lt_irrefl _ h'.1⟩
  · exact ⟨⟨hab.le, le_rfl⟩, fun h' => lt_irrefl _ h'.2⟩

abbrev IntervalDerivedSets := @example_1_32

theorem example_1_33 {a b c : ℝ} (l : a < c) (r : c < b) :
    let s := Ioo a c ∪ Ioo c b
    derivedSet s = Icc a b ∧ {a, c, b} ⊆ derivedSet s \ s := by
  dsimp
  rw [derivedSet_union, (example_1_32 l).1, (example_1_32 r).1, Icc_union_Icc_eq_Icc l.le r.le]
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [mem_Icc, mem_Ioo, l.le, r.le, (l.trans r).le, l.not_gt, r.not_gt]

abbrev PuncturedIntervalDerivedSet := @example_1_33

theorem definition_1_34 (s : Set ℝ) (x : ℝ) :
    (x ∈ s ∧ x ∉ derivedSet s) ↔
      ∃ r > 0, Ioo (x - r) (x + r) ∩ s = {x} := by
  constructor
  · rintro ⟨hx, hn⟩
    rw [definition_1_28] at hn
    push Not at hn
    obtain ⟨r, hr, h⟩ := hn
    refine ⟨r, hr, ?_⟩
    ext y
    rw [mem_singleton_iff]
    constructor
    · intro hy
      by_contra ne
      exact h y hy.2 ne hy.1
    · rintro rfl
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
  · rintro ⟨r, hr, he⟩
    have hx : x ∈ Ioo (x - r) (x + r) ∩ s := he.symm ▸ mem_singleton x
    refine ⟨hx.2, fun hn => ?_⟩
    obtain ⟨y, hy, hne, hi⟩ := (definition_1_28 s x).mp hn r hr
    have hm : y ∈ Ioo (x - r) (x + r) ∩ s := ⟨hi, hy⟩
    rw [he, mem_singleton_iff] at hm
    exact hne hm

abbrev IsolationIntervals := definition_1_34

theorem p011_l06 {s : Set ℝ} {x : ℝ} (hx : x ∈ s) :
    (∃ r > 0, Ioo (x - r) (x + r) ∩ s = {x}) ↔ x ∉ derivedSet s := by
  rw [← definition_1_34, and_iff_right hx]

abbrev IsolationDichotomy := @p011_l06

theorem example_1_35 (i : ℕ) :
    ∃ r > 0, Ioo (reciprocal i - r) (reciprocal i + r) ∩ reciprocalSet = {reciprocal i} ∧
      ∀ j, j ≠ i → reciprocal j ∉ Ioo (reciprocal i - r) (reciprocal i + r) := by
  have hn : reciprocal i ∉ derivedSet reciprocalSet := by
    rw [example_1_31.2.2.1, mem_singleton_iff]
    exact (reciprocal_pos i).ne'
  obtain ⟨r, hr, he⟩ := (p011_l06 (mem_range_self (f := reciprocal) i)).mpr hn
  refine ⟨r, hr, he, fun j hji hj => hji ?_⟩
  have h : reciprocal j ∈ Ioo (reciprocal i - r) (reciprocal i + r) ∩ reciprocalSet :=
    ⟨hj, mem_range_self j⟩
  rw [he, mem_singleton_iff] at h
  simpa [reciprocal, counting, one_div] using h

abbrev IsolatedReciprocals := example_1_35

theorem example_1_36 {s : Set ℝ} (hs : s.OrdConnected) (x : ℝ) :
    ((x ∈ s ∧ x ∉ derivedSet s) ↔ s = {x}) ∧ Icc x x = {x} := by
  refine ⟨⟨?_, ?_⟩, Icc_self x⟩
  · rintro ⟨hx, hn⟩
    ext y
    rw [mem_singleton_iff]
    refine ⟨fun hy => ?_, fun h => h.symm ▸ hx⟩
    by_contra h
    exact hn (hs.isPreconnected.preperfect_of_nontrivial ⟨y, hy, x, hx, h⟩ x hx)
  · rintro rfl
    exact ⟨mem_singleton x, fun h => Set.Infinite.of_accPt (mem_derivedSet.mp h)
      (finite_singleton x)⟩

abbrev IsolatedIntervalClassification := @example_1_36

end Hunter.AnIntroductionToRealAnalysis.Chapter01
