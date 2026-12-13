import Bruckner.ElementaryRealAnalysis.Chapter02.CountableSets
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset

/-!
# §4.6 · Countability and topology on the line (PDF 277–279, Notes 86–87)

As in §2.3 a sequence is indexed from zero, with index zero standing for the
first term. Exercise 4.6.5 and Note 85 are in `CountableCantor`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter Topology

theorem p277_l24 (E : Set ℝ) : E.Finite ∨ E.Infinite := by
  exact E.finite_or_infinite

abbrev FiniteOrInfiniteRealSet := p277_l24

theorem p278_l05 (E : Set ℝ) (hE : E.Infinite) :
    E.Countable ↔ Chapter02.p060_l06 E := by
  rw [Chapter02.p062_l13, or_iff_right hE.not_finite]

abbrev InfiniteRealSetCountableIffListed := p278_l05

abbrev p278_l10 := Chapter02.definition_2_5

abbrev CountableSubsetOfTheLine := p278_l10

theorem p278_l11 :
    p278_l10 ∅ ∧ ∀ E : Set ℝ, p278_l10 E ↔ E.Finite ∨ (E.Infinite ∧ Chapter02.p060_l06 E) := by
  refine ⟨countable_empty, fun E => ?_⟩
  rcases p277_l24 E with h | h
  · exact iff_of_true h.countable (Or.inl h)
  · exact ⟨fun hc => Or.inr ⟨h, (p278_l05 E h).mp hc⟩,
      fun he => (p278_l05 E h).mpr (he.resolve_left h).2⟩

abbrev CountabilityIncludesEmptyAndFiniteSets := p278_l11

theorem p278_l12 (E : Set ℝ) :
    ¬ E.Countable ↔ E.Infinite ∧ ¬ Chapter02.p060_l06 E := by
  rw [Chapter02.p062_l13, not_or, Set.not_finite]

abbrev UncountableIffInfiniteAndNotListed := p278_l12

theorem theorem_4_35_1 {E F : Set ℝ} (hE : E.Countable) (h : F ⊆ E) : F.Countable := by
  exact Chapter02.exercise_2_3_3_a hE h

abbrev CountabilityPassesToSubsets := @theorem_4_35_1

theorem theorem_4_35_2 (E : ℕ → Set ℝ) (hE : ∀ n, (E n).Countable) :
    (⋃ n, E n).Countable := by
  exact Chapter02.exercise_2_3_4 E hE

abbrev CountabilityOfSequenceUnions := theorem_4_35_2

theorem theorem_4_35_3 (I : Set ℝ) (hI : I.OrdConnected) (hne : I.Nontrivial) :
    ¬ I.Countable := by
  exact Chapter02.p061_l25_interval I hI hne

abbrev IntervalsOfPositiveLengthAreUncountable := theorem_4_35_3

private theorem compactCountableCluster :
    ∃ C : Set ℝ, IsCompact C ∧ C.Countable ∧ 0 ∈ derivedSet C := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨insert 0 (range u), ht.isCompact_insert_range, (countable_range u).insert 0, ?_⟩
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  have hm : u ⁻¹' U ∈ (atTop : Filter ℕ) := ht hU
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hm
  have hu : 0 < u n := by unfold u; positivity
  exact ⟨u n, ⟨hn, Or.inr (mem_range_self n)⟩, hu.ne'⟩

theorem exercise_4_6_1 :
    ∃ A B : Set ℝ, IsClosed A ∧ A.Countable ∧ A.Infinite ∧ IsClosed B ∧ ¬ B.Countable := by
  obtain ⟨C, hk, hc, h0⟩ := compactCountableCluster
  exact ⟨C, univ, hk.isClosed, hc, Set.Infinite.of_accPt (mem_derivedSet.mp h0),
    isClosed_univ, Cardinal.not_countable_real⟩

abbrev ClosedSetsOfBothInfiniteSizes := exercise_4_6_1

theorem exercise_4_6_2 (U : Set ℝ) (ho : IsOpen U) (hne : U.Nonempty) : ¬ U.Countable := by
  obtain ⟨a, b, hab, hsub⟩ := ho.exists_Ioo_subset hne
  intro hc
  exact theorem_4_35_3 (Ioo a b) ordConnected_Ioo (Ioo_infinite hab).nontrivial
    (theorem_4_35_1 hc hsub)

abbrev NonemptyRealOpenSetUncountable := exercise_4_6_2

theorem exercise_4_6_3 (E : Set ℝ) (hc : E.Countable) : ¬ (Eᶜ : Set ℝ).Countable := by
  intro h
  apply Cardinal.not_countable_real
  simpa only [union_compl_self] using hc.union h

abbrev CountableRealSetHasUncountableComplement := exercise_4_6_3

theorem exercise_4_6_4 :
    ∃ A B : Set ℝ, ¬ A.Countable ∧ ¬ B.Countable ∧ A ∩ B = ∅ := by
  exact ⟨Ioi 0, Iio 0, exercise_4_6_2 _ isOpen_Ioi nonempty_Ioi,
    exercise_4_6_2 _ isOpen_Iio nonempty_Iio, disjoint_iff_inter_eq_empty.mp Ioi_disjoint_Iio_same⟩

abbrev UncountableSetsCanHaveEmptyIntersection := exercise_4_6_4

-- Every translate x + C accumulates at x; compactness keeps all limits in the sumset.
theorem exercise_4_6_6_a :
    ∃ A : Set ℝ, (derivedSet A).Countable ∧ (derivedSet A).Infinite := by
  obtain ⟨C, hk, hc, h0⟩ := compactCountableCluster
  let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  let A := add '' (C ×ˢ C)
  have hclosed : IsClosed A := ((hk.prod hk).image continuous_add).isClosed
  have hcount : A.Countable := (hc.prod hc).image add
  refine ⟨A, hcount.mono ((isClosed_iff_derivedSet_subset A).mp hclosed), ?_⟩
  have hsub : C ⊆ derivedSet A := by
    intro x hx
    let f : ℝ → ℝ := fun y => x + y
    have hf : Continuous f := continuous_const.add continuous_id
    have hinj : Function.Injective f := fun _ _ h => add_left_cancel h
    have hs : f '' C ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    exact derivedSet_mono _ _ hs (hf.image_derivedSet (A := C) hinj ⟨0, h0, add_zero x⟩)
  exact (Set.Infinite.of_accPt (mem_derivedSet.mp h0)).mono hsub

abbrev CountablyInfiniteDerivedSetExample := exercise_4_6_6_a

theorem exercise_4_6_6_b : ∃ A : Set ℝ, ¬ (derivedSet A).Countable := by
  refine ⟨univ, ?_⟩
  rw [← perfect_iff_eq_derivedSet.mp (PerfectSpace.univ_perfect ℝ)]
  exact Cardinal.not_countable_real

abbrev UncountableDerivedSetExample := exercise_4_6_6_b

private theorem countableInteriorEmpty {A : Set ℝ} (hc : (interior A).Countable) :
    interior A = ∅ := by
  by_contra h
  exact exercise_4_6_2 _ isOpen_interior (nonempty_iff_ne_empty.mpr h) hc

theorem exercise_4_6_6_c : ∃ A : Set ℝ, (frontier A).Countable ∧ (frontier A).Infinite := by
  obtain ⟨A, _, hA, hc, hi, _⟩ := exercise_4_6_1
  refine ⟨A, ?_⟩
  rw [hA.frontier_eq, countableInteriorEmpty (hc.mono interior_subset), sdiff_empty]
  exact ⟨hc, hi⟩

abbrev CountablyInfiniteBoundaryExample := exercise_4_6_6_c

theorem exercise_4_6_6_d : ∃ A : Set ℝ, ¬ (frontier A).Countable := by
  let Q := range ((↑) : ℚ → ℝ)
  have hc : Q.Countable := countable_range _
  have hd : closure Q = univ := Rat.denseRange_cast.closure_range
  refine ⟨Q, ?_⟩
  rw [frontier, hd, countableInteriorEmpty (hc.mono interior_subset), sdiff_empty]
  exact Cardinal.not_countable_real

abbrev UncountableBoundaryExample := exercise_4_6_6_d

theorem exercise_4_6_6_e :
    (∃ A : Set ℝ, A.Nonempty ∧ (interior A).Countable) ∧
      ∀ A : Set ℝ, (interior A).Countable ↔ interior A = ∅ := by
  refine ⟨⟨{0}, singleton_nonempty _, (countable_singleton _).mono interior_subset⟩,
    fun A => ⟨countableInteriorEmpty, fun h => ?_⟩⟩
  rw [h]
  exact countable_empty

abbrev CountableInteriorMustBeEmpty := exercise_4_6_6_e

theorem exercise_4_6_6_f : ∃ A : Set ℝ, ¬ (interior A).Countable := by
  refine ⟨univ, ?_⟩
  rw [interior_univ]
  exact Cardinal.not_countable_real

abbrev UncountableInteriorExample := exercise_4_6_6_f

abbrev p279_l10 (E : Set ℝ) : Prop := E ∈ Filter.cocountable

abbrev CoCountableRealSet := p279_l10

theorem p279_l10_iff (E : Set ℝ) : CoCountableRealSet E ↔ (Eᶜ : Set ℝ).Countable := by
  exact Filter.mem_cocountable

abbrev CoCountableIffCountableComplement := p279_l10_iff

theorem exercise_4_6_7 (F : Set (Set ℝ)) (hfin : F.Finite)
    (h : ∀ E ∈ F, CoCountableRealSet E) : CoCountableRealSet (⋂₀ F) := by
  exact (Filter.sInter_mem hfin).mpr h

abbrev FiniteIntersectionOfCoCountableSets := exercise_4_6_7

theorem exercise_4_6_8_injective (E : Set ℝ) (f : ℝ → ℝ) (hf : InjOn f E) :
    E.Countable ↔ (f '' E).Countable := by
  exact ⟨fun h => h.image f, countable_of_injective_of_countable_image hf⟩

abbrev CountableImageIffForInjectionOnSet := exercise_4_6_8_injective

theorem exercise_4_6_8 (E : Set ℝ) (f : ℝ → ℝ) (hf : StrictMono f) :
    E.Countable ↔ (f '' E).Countable := by
  exact exercise_4_6_8_injective E f hf.injective.injOn

abbrev CountableImageIffForStrictlyIncreasingMap := exercise_4_6_8

theorem note_4_6_9_cover (E : Set ℝ) :
    E = ⋃ n : ℕ, E ∩ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, hx, abs_le.mp (hn.trans (le_add_of_nonneg_right zero_le_one))⟩
  · rintro ⟨_, hx, _⟩
    exact hx

abbrev ExhaustBySymmetricIntegerIntervals := note_4_6_9_cover

theorem note_4_6_9 (E : Set ℝ) (hu : ¬ E.Countable) :
    ∃ n : ℕ, (E ∩ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).Infinite := by
  by_contra hn
  apply hu
  rw [note_4_6_9_cover E]
  apply theorem_4_35_2
  intro n
  have hf : (E ∩ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).Finite := by
    by_contra hi
    exact hn ⟨n, hi⟩
  exact hf.countable

abbrev InfiniteBoundedPieceOfUncountableSet := note_4_6_9

theorem exercise_4_6_9 (E : Set ℝ) (hu : ¬ E.Countable) : (derivedSet E).Nonempty := by
  obtain ⟨n, hi⟩ := note_4_6_9 E hu
  obtain ⟨x, _, hx⟩ := hi.exists_accPt_of_subset_isCompact isCompact_Icc inter_subset_right
  exact ⟨x, derivedSet_mono _ E inter_subset_left (mem_derivedSet.mpr hx)⟩

abbrev UncountableRealSetHasAccumulationPoint := exercise_4_6_9

theorem note_4_6_10 (F : Set (Set ℝ)) (hI : ∀ I ∈ F, I.OrdConnected ∧ I.Nontrivial)
    (hd : F.Pairwise Disjoint) :
    ∃ q : F → ℚ, (∀ I : F, (q I : ℝ) ∈ I.val) ∧ Function.Injective q := by
  have h (I : F) : ∃ q : ℚ, (q : ℝ) ∈ I.val := by
    obtain ⟨hc, hn⟩ := hI I.val I.property
    obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    exact ⟨q, hc.out ha hb ⟨haq.le, hqb.le⟩⟩
  choose q hq using h
  refine ⟨q, hq, ?_⟩
  intro I J he
  apply Subtype.ext
  by_contra hne
  exact disjoint_left.mp (hd I.property J.property hne) (hq I) (by rw [he]; exact hq J)

abbrev DistinctRationalLabelsForDisjointIntervals := note_4_6_10

theorem exercise_4_6_10 (F : Set (Set ℝ)) (hI : ∀ I ∈ F, I.OrdConnected ∧ I.Nontrivial)
    (hd : F.Pairwise Disjoint) :
    F.Countable ∧ (F.Nonempty → Chapter02.p060_l06 F) ∧ (F.Infinite → Nonempty (ℕ ≃ F)) := by
  obtain ⟨q, _, hq⟩ := note_4_6_10 F hI hd
  have hc : F.Countable := countable_coe_iff.mp hq.countable
  refine ⟨hc, ?_, ?_⟩
  · intro hne
    obtain ⟨I, h⟩ := hc.exists_eq_range hne
    exact ⟨I, h.symm⟩
  · intro hi
    letI : Infinite F := infinite_coe_iff.mpr hi
    letI : Countable F := hc.to_subtype
    exact nonempty_equiv_of_countable

abbrev EnumeratePairwiseDisjointIntervals := exercise_4_6_10

end Bruckner.ElementaryRealAnalysis.Chapter04
