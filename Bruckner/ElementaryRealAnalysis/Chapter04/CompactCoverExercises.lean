import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Choose

/-! §4.5.5. Interval subcovers and the direct implications between
accumulation, subsequence and covering conditions. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

theorem exercise_4_5_13 :
    OpenIntervalCover RationalPoints SymmetricCountingIntervals ∧
      ¬ HasFiniteIntervalSubcover RationalPoints SymmetricCountingIntervals := by
  obtain ⟨hc, hf⟩ := p272_l32
  refine ⟨⟨hc.1, (subset_univ _).trans hc.2⟩, hf _ ?_⟩
  intro hb
  obtain ⟨b, h⟩ := hb.bddAbove
  obtain ⟨q, hq⟩ := exists_rat_gt b
  exact hq.not_ge (h (show (q : ℝ) ∈ RationalPoints from ⟨q, rfl⟩))

abbrev RationalCoverWithoutFiniteSubcover := exercise_4_5_13

theorem exercise_4_5_14_closed {E K : Set ℝ} (he : IsClosed E) (hk : IsCompact K) :
    IsCompact (E ∩ K) := by
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨he.inter hk.isClosed, hk.isBounded.subset inter_subset_right⟩

abbrev CompactIntersectionByClosednessAndBounds := @exercise_4_5_14_closed

theorem exercise_4_5_14_sequence {E K : Set ℝ} (he : IsClosed E) (hk : IsCompact K) :
    IsCompact (E ∩ K) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  obtain ⟨z, hz, φ, hφ, ht⟩ := hk.tendsto_subseq (x := x) (fun n => (hx n).2)
  exact ⟨z, ⟨he.mem_of_tendsto ht (.of_forall fun n => (hx (φ n)).1), hz⟩, φ, hφ, ht⟩

abbrev CompactIntersectionBySubsequences := @exercise_4_5_14_sequence

theorem exercise_4_5_16 {E K : Set ℝ} (he : IsClosed E) (hk : IsCompact K) :
    IsCompact (E ∩ K) := by
  apply (p274_l10 _).2.2.mpr
  intro C hc
  let B := {U : Set ℝ | (IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) ∧ U ⊆ Eᶜ}
  have hcov : OpenIntervalCover K (C ∪ B) := by
    constructor
    · rintro U (h | h)
      · exact hc.1 U h
      · exact h.1
    · intro x hx
      by_cases h : x ∈ E
      · obtain ⟨U, hu, hxU⟩ := mem_sUnion.mp (hc.2 ⟨h, hx⟩)
        exact mem_sUnion.mpr ⟨U, Or.inl hu, hxU⟩
      · obtain ⟨a, b, hxU, hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          (he.isOpen_compl.mem_nhds (show x ∈ Eᶜ from h))
        exact mem_sUnion.mpr ⟨Ioo a b, Or.inr
          ⟨⟨isOpen_Ioo, ordConnected_Ioo, ⟨x, hxU⟩⟩, hU⟩, hxU⟩
  obtain ⟨D, hd, hf, hD⟩ := (p274_l10 K).2.2.mp hk _ hcov
  refine ⟨D ∩ C, inter_subset_right, hf.inter_of_left C, ?_⟩
  intro x hx
  obtain ⟨U, hu, hxU⟩ := mem_sUnion.mp (hD hx.2)
  have huC : U ∈ C := by
    rcases hd hu with h | h
    · exact h
    · exact False.elim (h.2 hxU hx.1)
  exact mem_sUnion.mpr ⟨U, ⟨hu, huC⟩, hxU⟩

abbrev CompactIntersectionByIntervalCovers := @exercise_4_5_16

theorem exercise_4_5_17 {E : Set ℝ} (he : IsCompact E) : IsCompact (frontier E) := by
  exact he.of_isClosed_subset isClosed_frontier he.isClosed.frontier_subset

abbrev BoundaryOfCompactRealSetIsCompact := @exercise_4_5_17

theorem note_82 {E : Set ℝ} {C : Set (Set ℝ)} (hc : OpenIntervalCover E C) :
    ∃ B : Set (Set ℝ), B.Countable ∧ OpenIntervalCover E B ∧
      (∀ V ∈ B, ∃ a b : ℚ, a < b ∧ V = Ioo (a : ℝ) b) ∧
      ∀ V ∈ B, ∃ U ∈ C, V ⊆ U := by
  let B := {V : Set ℝ | (∃ a b : ℚ, a < b ∧ V = Ioo (a : ℝ) b) ∧ ∃ U ∈ C, V ⊆ U}
  refine ⟨B, ?_, ⟨?_, ?_⟩, fun _ h => h.1, fun _ h => h.2⟩
  · apply (countable_range (fun p : ℚ × ℚ => Ioo (p.1 : ℝ) (p.2 : ℝ))).mono
    rintro V ⟨⟨a, b, _, rfl⟩, _⟩
    exact ⟨(a, b), rfl⟩
  · rintro V ⟨⟨a, b, hab, rfl⟩, _⟩
    exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr (Rat.cast_lt.mpr hab)⟩
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hc.2 hx)
    obtain ⟨V, hv, hxV, hVU⟩ :=
      Real.isTopologicalBasis_Ioo_rat.isOpen_iff.mp (hc.1 U hU).1 x hxU
    simp only [mem_iUnion, mem_singleton_iff] at hv
    obtain ⟨a, b, hab, he⟩ := hv
    exact mem_sUnion.mpr ⟨V, ⟨⟨a, b, hab, he⟩, U, hU, hVU⟩, hxV⟩

abbrev RationalIntervalRefinementOfCover := @note_82

theorem exercise_4_5_18_countable {E : Set ℝ} {C : Set (Set ℝ)}
    (hc : OpenIntervalCover E C) : ∃ D ⊆ C, D.Countable ∧ E ⊆ ⋃₀ D := by
  obtain ⟨B, hb, hB, _, h⟩ := note_82 hc
  choose! U hU hsub using h
  refine ⟨U '' B, ?_, hb.image U, ?_⟩
  · rintro _ ⟨V, hv, rfl⟩
    exact hU V hv
  · intro x hx
    obtain ⟨V, hv, hxV⟩ := mem_sUnion.mp (hB.2 hx)
    exact mem_sUnion.mpr ⟨U V, ⟨V, hv, rfl⟩, hsub V hv hxV⟩

abbrev CountableSubcoverOfRealIntervalCover := @exercise_4_5_18_countable

theorem exercise_4_5_18_nonempty {E : Set ℝ} {C : Set (Set ℝ)}
    (hc : OpenIntervalCover E C) (hn : C.Nonempty) :
    ∃ U : ℕ → Set ℝ, (∀ n, U n ∈ C) ∧ E ⊆ ⋃ n, U n := by
  obtain ⟨V, hv⟩ := hn
  obtain ⟨D, hd, hf, hD⟩ := exercise_4_5_18_countable hc
  obtain ⟨U, hU⟩ := (hf.insert V).exists_eq_range (show (insert V D).Nonempty from
    ⟨V, mem_insert _ _⟩)
  have hsub : insert V D ⊆ C := insert_subset hv hd
  have hcov := hD.trans (sUnion_subset_sUnion (subset_insert V D))
  rw [hU] at hsub hcov
  rw [sUnion_range] at hcov
  exact ⟨U, fun n => hsub (mem_range_self n), hcov⟩

abbrev EnumeratedSubcoverOfNonemptyFamily := @exercise_4_5_18_nonempty

theorem exercise_4_5_18_empty :
    OpenIntervalCover ∅ ∅ ∧
      ¬ ∃ U : ℕ → Set ℝ, (∀ n, U n ∈ (∅ : Set (Set ℝ))) ∧ (∅ : Set ℝ) ⊆ ⋃ n, U n := by
  refine ⟨⟨fun _ h => False.elim h, empty_subset _⟩, ?_⟩
  rintro ⟨U, h, _⟩
  exact h 0

abbrev EmptyIntervalFamilyHasNoEnumeration := exercise_4_5_18_empty

theorem note_83 {E : Set ℝ} {C : Set (Set ℝ)} (hc : OpenIntervalCover E C) :
    (∃ D ⊆ C, D.Countable ∧ E ⊆ ⋃₀ D) ∧ (IsCompact E → HasFiniteIntervalSubcover E C) := by
  exact ⟨exercise_4_5_18_countable hc, fun hk => (p274_l10 E).2.2.mp hk C hc⟩

abbrev LindelofVersusHeineBorel := @note_83

theorem exercise_4_5_19 :
    (∀ E C, OpenIntervalCover E C → ∃ D ⊆ C, D.Countable ∧ E ⊆ ⋃₀ D) ∧
    (∀ E : Set ℝ, HeineBorelProperty E ↔ IsCompact E) ∧
    (∃ E C, OpenIntervalCover E C ∧ ¬ HasFiniteIntervalSubcover E C) := by
  exact ⟨fun _ _ h => (note_83 h).1, fun E => (p274_l10 E).2.2.symm,
    CountingPoints, CountingIntervalFamily, example_4_31.1, example_4_31.2.1⟩

abbrev CountableReductionIsStrictlyWeaker := exercise_4_5_19

/-- A finite range forces a constant subsequence. For an infinite range,
each neighborhood of its accumulation point catches infinitely many indices. -/
theorem exercise_4_5_20_b_c {A : Set ℝ}
    (h : ∀ B ⊆ A, B.Infinite → ∃ z ∈ A, z ∈ derivedSet B) : IsSeqCompact A := by
  intro x hx
  have hsub : range x ⊆ A := range_subset_iff.mpr hx
  by_cases hf : (range x).Finite
  · have hrep : ∃ z ∈ range x, ∃ᶠ n in atTop, x n = z := by
      by_contra hn
      have hfinite : ∀ z ∈ range x, {n | x n = z}.Finite := by
        intro z hz
        by_contra hi
        exact hn ⟨z, hz, Nat.frequently_atTop_iff_infinite.mpr hi⟩
      have hu := hf.biUnion (t := fun z => {n | x n = z}) hfinite
      refine Set.infinite_univ (α := ℕ) (hu.subset ?_)
      exact fun n _ => mem_iUnion₂.mpr ⟨x n, mem_range_self n, rfl⟩
    obtain ⟨z, hz, hfreq⟩ := hrep
    obtain ⟨φ, hφ, heq⟩ := extraction_of_frequently_atTop hfreq
    refine ⟨z, hsub hz, φ, hφ, ?_⟩
    rw [show x ∘ φ = fun _ => z from funext heq]
    exact tendsto_const_nhds
  · obtain ⟨z, hz, hacc⟩ := h (range x) hsub hf
    have hcl : MapClusterPt z atTop x := by
      apply mapClusterPt_iff_frequently.mpr
      intro U hu
      apply Nat.frequently_atTop_iff_infinite.mpr
      apply Set.Infinite.of_image x
      apply (Set.Infinite.of_accPt ((mem_derivedSet.mp hacc).nhds_inter hu)).mono
      rintro _ ⟨hy, n, rfl⟩
      exact ⟨n, hy, rfl⟩
    exact ⟨z, hz, hcl.tendsto_subseq⟩

abbrev AccumulationGivesConvergentSubsequences := @exercise_4_5_20_b_c

/-- Pick outside the whole current prefix. This does not require successive
unions of the covering intervals to grow strictly at every step. -/
theorem note_84 {A : Set ℝ} {C : Set (Set ℝ)}
    (hc : OpenIntervalCover A C) (hn : ¬ HasFiniteIntervalSubcover A C) :
    ∃ (U : ℕ → Set ℝ) (x : ℕ → ℝ), (∀ i, U i ∈ C) ∧ A ⊆ (⋃ i, U i) ∧
      (∀ n, x n ∈ A) ∧ (range x).Infinite ∧ ∀ n i, i ≤ n → x n ∉ U i := by
  have hne : C.Nonempty := by
    by_contra he
    have heq := Set.not_nonempty_iff_eq_empty.mp he
    exact hn ⟨C, subset_rfl, by rw [heq]; exact finite_empty, hc.2⟩
  obtain ⟨U, hu, hcov⟩ := exercise_4_5_18_nonempty hc hne
  have hchoose : ∀ n : ℕ, ∃ y ∈ A, ∀ i ≤ n, y ∉ U i := by
    intro n
    let D := U '' {i | i ≤ n}
    have hd : D ⊆ C := by
      rintro _ ⟨i, _, rfl⟩
      exact hu i
    have hmiss : ¬ A ⊆ ⋃₀ D := fun h => hn ⟨D, hd, (finite_le_nat n).image U, h⟩
    obtain ⟨y, hy, hny⟩ := Set.not_subset.mp hmiss
    exact ⟨y, hy, fun i hi h => hny (mem_sUnion.mpr ⟨U i, ⟨i, hi, rfl⟩, h⟩)⟩
  choose x hx havoid using hchoose
  refine ⟨U, x, hu, hcov, hx, ?_, havoid⟩
  have hindex : ∀ y ∈ A, ∃ i, y ∈ U i := fun _ hy => mem_iUnion.mp (hcov hy)
  choose! j hj using hindex
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image j).bddAbove
  exact havoid N (j (x N)) (hN ⟨x N, mem_range_self N, rfl⟩) (hj _ (hx N))

abbrev SequenceEscapingFiniteCoverPrefixes := @note_84

/-- Thin the prefix unions so that each retained stage really adds a point
of `A`. The exit sequence supplies both the indices and those new points. -/
theorem note_84_growth {A : Set ℝ} {C : Set (Set ℝ)}
    (hc : OpenIntervalCover A C) (hn : ¬ HasFiniteIntervalSubcover A C) :
    ∃ (G : ℕ → Set ℝ) (y : ℕ → ℝ), (∀ n, IsOpen (G n)) ∧ Monotone G ∧
      A ⊆ (⋃ n, G n) ∧ (∀ n, ∃ D ⊆ C, D.Finite ∧ G n = ⋃₀ D) ∧
      (∀ n, y n ∈ G n ∩ A) ∧ ∀ n i, i < n → y n ∉ G i := by
  obtain ⟨U, x, hu, hcov, hx, _, havoid⟩ := note_84 hc hn
  have hindex : ∀ n, ∃ i, x n ∈ U i := fun n => mem_iUnion.mp (hcov (hx n))
  choose j hj using hindex
  let m := Nat.rec (motive := fun _ => ℕ) 0 (fun _ k => j k)
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro n
    change m n < j (m n)
    exact lt_of_not_ge fun h => havoid _ _ h (hj _)
  let G := fun n => ⋃ i ≤ m (n + 1), U i
  refine ⟨G, fun n => x (m n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => isOpen_iUnion fun i => isOpen_iUnion fun _ => (hc.1 _ (hu i)).1
  · intro n k hnk z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i, hi.trans (hm.monotone (Nat.succ_le_succ hnk)), hzi⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hz)
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr
      ⟨i, (Nat.le_succ i).trans (hm.id_le (i + 1)), hi⟩⟩
  · intro n
    refine ⟨U '' {i | i ≤ m (n + 1)}, ?_, (finite_le_nat _).image U, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact hu i
    · exact (sUnion_image U {i | i ≤ m (n + 1)}).symm
  · exact fun n => ⟨mem_iUnion₂.mpr ⟨m (n + 1), le_rfl, hj (m n)⟩, hx (m n)⟩
  · intro n i hi h
    obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp h
    exact havoid (m n) k (hk.trans (hm.monotone (show i + 1 ≤ n from hi))) hmem

abbrev IncreasingCoverWithNewPointsAtEachStage := @note_84_growth

theorem exercise_4_5_20_b_d {A : Set ℝ}
    (h : ∀ B ⊆ A, B.Infinite → ∃ z ∈ A, z ∈ derivedSet B) : HeineBorelProperty A := by
  intro C hc
  by_contra hn
  obtain ⟨U, x, hu, hcov, hx, hi, havoid⟩ := note_84 hc hn
  obtain ⟨z, hz, hacc⟩ := h (range x) (range_subset_iff.mpr hx) hi
  obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcov hz)
  have hnh := (hc.1 _ (hu i)).1.mem_nhds hzi
  have hinf := Set.Infinite.of_accPt ((mem_derivedSet.mp hacc).nhds_inter hnh)
  apply hinf
  refine ((finite_lt_nat i).image x).subset ?_
  rintro _ ⟨hy, n, rfl⟩
  exact ⟨n, lt_of_not_ge (fun hle => havoid n i hle hy), rfl⟩

abbrev AccumulationForcesFiniteSubcovers := @exercise_4_5_20_b_d

theorem exercise_4_5_20_c_d {A : Set ℝ} (h : IsSeqCompact A) : HeineBorelProperty A := by
  intro C hc
  by_contra hn
  obtain ⟨U, x, hu, hcov, hx, _, havoid⟩ := note_84 hc hn
  obtain ⟨z, hz, φ, hφ, ht⟩ := h hx
  obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcov hz)
  have hnear : ∀ᶠ n in atTop, x (φ n) ∈ U i :=
    ht.eventually (show ∀ᶠ y in 𝓝 z, y ∈ U i from (hc.1 _ (hu i)).1.mem_nhds hzi)
  obtain ⟨n, hni, hmem⟩ :=
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop i)).and hnear).exists
  exact havoid (φ n) i hni hmem

abbrev SubsequencesForceFiniteSubcovers := @exercise_4_5_20_c_d

theorem exercise_4_5_20 (A : Set ℝ) :
    (IsCompact A ↔ IsClosed A ∧ Bornology.IsBounded A) ∧
    (IsCompact A ↔ ∀ B ⊆ A, B.Infinite → ∃ z ∈ A, z ∈ derivedSet B) ∧
    (IsCompact A ↔ IsSeqCompact A) ∧ (IsCompact A ↔ HeineBorelProperty A) := by
  obtain ⟨ha, hc, hd⟩ := p274_l10 A
  refine ⟨ha, ⟨?_, fun h => hd.mpr (exercise_4_5_20_b_d h)⟩, hc, hd⟩
  exact fun hk _ hsub hi => hi.exists_accPt_of_subset_isCompact hk hsub

abbrev FourEquivalentRealCompactnessConditions := exercise_4_5_20

end

end Bruckner.ElementaryRealAnalysis.Chapter04
