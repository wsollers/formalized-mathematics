import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers
import Wilansky.TopologyForAnalysis.Chapter03.Filters
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
universe u
variable {X : Type u} [TopologicalSpace X] {S : Set X}

theorem p100_l50 : CompactSpace X ↔ ∀ {ι : Type u} (U : ι → Set X),
    (∀ i, IsOpen (U i)) → univ ⊆ ⋃ i, U i → ∃ J : Finset ι, univ ⊆ ⋃ i ∈ J, U i :=
  isCompact_univ_iff.symm.trans isCompact_iff_finite_subcover
abbrev FiniteSubcoverCriterion := @p100_l50
theorem p100_l52 : CountablyCompactSpace X ↔ ∀ U : ℕ → Set X,
    (∀ i, IsOpen (U i)) → univ ⊆ ⋃ i, U i → ∃ J : Finset ℕ, univ ⊆ ⋃ i ∈ J, U i :=
  isCountablyCompact_univ_iff.symm.trans isCountablyCompact_iff_countable_open_cover
abbrev CountableCoverCompactness := @p100_l52
theorem p100_l53 [CompactSpace X] : CountablyCompactSpace X ∧ LindelofSpace X :=
  ⟨inferInstance,inferInstance⟩
abbrev CompactImpliesBothCoverProperties := @p100_l53
theorem theorem_5_4_1 [LindelofSpace X] [CountablyCompactSpace X] : CompactSpace X :=
  LindelofSpace.compactSpace
abbrev LindelofCountablyCompactIsCompact := @theorem_5_4_1
theorem p101_l08 : LindelofSpace ℝ ∧ ¬ CompactSpace ℝ :=
  ⟨inferInstance,not_compactSpace_iff.mpr inferInstance⟩
abbrev LindelofRealLineNotCompact := p101_l08
theorem example_5_4_1 (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc
abbrev ClosedIntervalCompact := example_5_4_1
theorem theorem_5_4_2_a [CompactSpace X] (closed : IsClosed S) : CompactSpace S :=
  isCompact_iff_compactSpace.mp closed.isCompact
abbrev ClosedSubspaceCompact := @theorem_5_4_2_a
theorem theorem_5_4_2_b [CountablyCompactSpace X] (closed : IsClosed S) : CountablyCompactSpace S :=
  isCountablyCompact_iff_countablyCompactSpace.mp closed.isCountablyCompact
abbrev ClosedSubspaceCountablyCompact := @theorem_5_4_2_b
theorem theorem_5_4_2_c [LindelofSpace X] (closed : IsClosed S) : LindelofSpace S :=
  theorem_5_3_3 closed
abbrev ClosedSubspaceCountableSubcovers := @theorem_5_4_2_c

def p101_l41 {ι : Type*} (C : ι → Set X) := ∀ J : Finset ι, (⋂ i ∈ J, C i).Nonempty
abbrev FiniteIntersectionProperty := @p101_l41
theorem p101_l43 : FiniteIntersectionProperty (fun n => Ioo 0 (reciprocal n)) := by
  intro J
  let last := J.sup id
  refine ⟨reciprocal (last+1),mem_iInter₂.2 fun i selected => ⟨reciprocalPositive _,?_⟩⟩
  exact reciprocalDecreases (Nat.lt_succ_of_le (Finset.le_sup (f := id) selected))
abbrev ShrinkingIntervalsHaveFiniteIntersections := p101_l43
theorem p101_l46 (f : Filter X) [f.NeBot] :
    FiniteIntersectionProperty (fun U : f.sets => U.val) :=
  fun J => nonempty_of_mem ((biInter_finset_mem J).mpr fun U _ => U.property)
abbrev ProperFilterHasFiniteIntersections := @p101_l46
def p101_l47 {ι : Type*} (C : ι → Set X) := (⋂ i, C i).Nonempty
abbrev FixedFamily := @p101_l47
def p101_l48 {ι : Type*} (C : ι → Set X) := (⋂ i, C i) = ∅
abbrev FreeFamily := @p101_l48
theorem p101_l53 : FreeFamily (fun n : ℕ => Ioi ((n:ℝ)+1)) := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨n,above⟩ := exists_nat_gt x
  exact (above.trans (lt_add_one _)).not_ge (le_of_lt (mem_iInter.mp member n))
abbrev EscapingRaysAreFree := p101_l53
theorem p101_l54 : FixedFamily (fun n => Icc 1 (1 + reciprocal n)) :=
  ⟨1,mem_iInter.mpr fun n => ⟨le_rfl,le_add_of_nonneg_right (reciprocalPositive n).le⟩⟩
abbrev NestedSegmentsAreFixed := p101_l54

theorem theorem_5_4_3_a : CompactSpace X ↔ ∀ {ι : Type u} (C : ι → Set X),
    (∀ i, IsClosed (C i)) → FiniteIntersectionProperty C → FixedFamily C := by
  rw [← isCompact_univ_iff,isCompact_iff_finite_subfamily_closed]
  simp only [univ_inter,FiniteIntersectionProperty,p101_l41,FixedFamily,p101_l47,
    nonempty_iff_ne_empty]
  constructor
  · intro reduce ι C closed finite empty
    obtain ⟨J,free⟩ := reduce C closed empty
    exact finite J free
  · intro criterion ι C closed empty
    by_contra noFiniteWitness
    exact criterion C closed (fun J free => noFiniteWitness ⟨J,free⟩) empty
abbrev CompactClosedIntersectionTest := @theorem_5_4_3_a

private theorem notCover {ι : Type*} {U : ι → Set X} :
    (¬ univ ⊆ ⋃ i, (U i)ᶜ) ↔ (⋂ i, U i).Nonempty := by
  simp [Set.Nonempty,Set.subset_def]

theorem theorem_5_4_3_b : CountablyCompactSpace X ↔ ∀ {ι : Type} [Countable ι]
    (C : ι → Set X), (∀ i, IsClosed (C i)) → FiniteIntersectionProperty C → FixedFamily C := by
  constructor
  · intro compact ι small C closed finite
    apply notCover.mp
    intro cover
    obtain ⟨J,subcover⟩ := (isCountablyCompact_univ_iff.mpr compact).elim_finite_subcover
      (fun i => (closed i).isOpen_compl) cover
    obtain ⟨x,inAll⟩ := finite J
    obtain ⟨i,selected,outside⟩ := mem_iUnion₂.mp (subcover (mem_univ x))
    exact outside (mem_iInter₂.mp inAll i selected)
  · intro criterion
    apply p100_l52.mpr
    intro U opened cover
    by_contra! noFinite
    have finite : FiniteIntersectionProperty (fun n => (U n)ᶜ) := by
      intro J
      by_contra missed
      apply noFinite J
      intro x _
      by_contra uncovered
      exact missed ⟨x,mem_iInter₂.mpr fun i selected member =>
        uncovered (mem_iUnion₂.mpr ⟨i,selected,member⟩)⟩
    obtain ⟨x,inAll⟩ := criterion _ (fun i => (opened i).isClosed_compl) finite
    obtain ⟨i,inside⟩ := mem_iUnion.mp (cover (mem_univ x))
    exact mem_iInter.mp inAll i inside
abbrev CountablyCompactClosedIntersectionTest := @theorem_5_4_3_b

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y}
theorem theorem_5_4_4_a (regular : Continuous f) (compact : IsCompact S) : IsCompact (f '' S) :=
  compact.image regular
abbrev CompactContinuousImage := @theorem_5_4_4_a
theorem theorem_5_4_4_b (regular : Continuous f) (compact : IsCountablyCompact S) :
    IsCountablyCompact (f '' S) := compact.image regular
abbrev CountablyCompactContinuousImage := @theorem_5_4_4_b
theorem theorem_5_4_4_c (regular : Continuous f) (small : IsLindelof S) :
    IsLindelof (f '' S) := small.image_of_continuousOn regular.continuousOn
abbrev LindelofContinuousImage := @theorem_5_4_4_c
theorem theorem_5_4_5 [T2Space X] (compact : IsCompact S) : IsClosed S := compact.isClosed
abbrev HausdorffCompactSetsClosed := @theorem_5_4_5
theorem theorem_5_4_6_a [T2Space X] (compact : IsCompact S) {x : X} (outside : x ∉ S) :
    SeparatedNhds {x} S := by
  obtain ⟨U,V,left,right,inside,member,apart⟩ := compact.separation_of_notMem outside
  exact ⟨V,U,right,left,singleton_subset_iff.mpr member,inside,apart.symm⟩
abbrev SeparateCompactSetFromPoint := @theorem_5_4_6_a
theorem theorem_5_4_6_b [RegularSpace X] (compact : IsCompact S) {N : Set X} (near : N ∈ 𝓝ˢ S) :
    ∃ F ∈ 𝓝ˢ S, IsClosed F ∧ F ⊆ N := by
  obtain ⟨U,opened,inside,small⟩ := compact.exists_isOpen_closure_subset near
  exact ⟨_,mem_of_superset (opened.mem_nhdsSet.mpr inside) subset_closure,isClosed_closure,small⟩
abbrev ClosedNeighborhoodInsideCompactNeighborhood := @theorem_5_4_6_b
theorem theorem_5_4_7_a [CompactSpace X] [RegularSpace X] :
    NormalSpace X ∧ CompletelyRegularSpace X := theorem_5_3_5
abbrev CompactRegularSeparation := @theorem_5_4_7_a
theorem theorem_5_4_7_b [CompactSpace X] [T2Space X] :
    RegularSpace X ∧ NormalSpace X ∧ CompletelyRegularSpace X :=
  ⟨inferInstance,theorem_5_4_7_a⟩
abbrev CompactHausdorffSeparation := @theorem_5_4_7_b

theorem problem_5_4_1 {sequence : ℕ → X} {x : X} (limit : Tendsto sequence atTop (𝓝 x)) :
    IsCompact (insert x (range sequence)) := limit.isCompact_insert_range
abbrev SequenceTogetherWithLimitCompact := @problem_5_4_1
theorem problem_5_4_2 [Countable X] [CountablyCompactSpace X] : CompactSpace X := theorem_5_4_1
abbrev CountableCountablyCompactIsCompact := @problem_5_4_2
theorem problem_5_4_4 {fine coarse : TopologicalSpace X} (weaker : fine ≤ coarse)
    (compact : @CompactSpace X fine) : @CompactSpace X coarse := by
  apply (@isCompact_univ_iff X coarse).mp
  have full := (@isCompact_univ_iff X fine).mpr compact
  simpa only [Set.image_id] using
    @IsCompact.image X X fine coarse univ id full (continuous_id_of_le weaker)
abbrev WeakenTopologyPreservesCompactness := @problem_5_4_4
omit [TopologicalSpace X] in
theorem problem_5_4_8 {ι : Type*} [Nonempty ι] {C : ι → Set X}
    (finite : FiniteIntersectionProperty C) :
    IsFilterBase (range fun J : Finset ι => ⋂ i ∈ J, C i) := by
  classical
  refine ⟨range_nonempty _,?_,?_⟩
  · rintro _ ⟨J,rfl⟩; exact finite J
  · rintro _ ⟨I,rfl⟩ _ ⟨J,rfl⟩
    refine ⟨_,mem_range_self (I ∪ J),fun x member => ⟨?_,?_⟩⟩
    · exact mem_iInter₂.mpr fun i selected =>
        mem_iInter₂.mp member i (Finset.mem_union.mpr (.inl selected))
    · exact mem_iInter₂.mpr fun i selected =>
        mem_iInter₂.mp member i (Finset.mem_union.mpr (.inr selected))
abbrev FiniteIntersectionsGenerateFilterBase := @problem_5_4_8
theorem problem_5_4_9_a [RegularSpace X] (compact : IsCompact S) :
    IsCompact (closure S) := compact.closure
abbrev RegularCompactClosure := @problem_5_4_9_a
theorem problem_5_4_9_b [T2Space X] (compact : IsCompact S) :
    IsCompact (closure S) := compact.closure
abbrev HausdorffCompactClosure := @problem_5_4_9_b
theorem problem_5_4_10 {T : Set X} (left : IsCompact S) (right : IsCompact T) :
    IsCompact (S ∪ T) := left.union right
abbrev CompactBinaryUnion := @problem_5_4_10

variable {ι : Type*} {C : ι → Set X}
theorem problem_5_4_11_a (closed : ∀ i, IsClosed (C i)) {j : ι} (one : IsCompact (C j)) :
    IsCompact (⋂ i, C i) := one.of_isClosed_subset (isClosed_iInter closed) (iInter_subset C j)
abbrev CompactClosedIntersection := @problem_5_4_11_a
theorem problem_5_4_11_b (closed : ∀ i, IsClosed (C i)) {j : ι} (one : IsCountablyCompact (C j)) :
    IsCountablyCompact (⋂ i, C i) := one.of_isClosed_subset (isClosed_iInter closed) (iInter_subset C j)
abbrev CountablyCompactClosedIntersection := @problem_5_4_11_b
theorem problem_5_4_11_c (closed : ∀ i, IsClosed (C i)) {j : ι} (one : IsLindelof (C j)) :
    IsLindelof (⋂ i, C i) := one.of_isClosed_subset (isClosed_iInter closed) (iInter_subset C j)
abbrev LindelofClosedIntersection := @problem_5_4_11_c

end Wilansky.TopologyForAnalysis.Chapter05
