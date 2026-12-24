import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter03
variable {X : Type*} [t : TopologicalSpace X]

-- Make the complement of K open. Only the points outside K acquire
-- additional neighborhoods, restricted to that complement.
def p104_l26 (K : Set X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, (x ∈ K → U ∈ 𝓝 x) ∧ U ∪ K ∈ 𝓝 x
  isOpen_univ := by simp
  isOpen_inter U V left right := by
    rintro x ⟨a,b⟩
    refine ⟨fun inside => inter_mem ((left x a).1 inside) ((right x b).1 inside),?_⟩
    exact mem_of_superset (inter_mem (left x a).2 (right x b).2) (by grind)
  isOpen_sUnion family opened := by
    rintro x ⟨U,member,inside⟩
    have larger := subset_sUnion_of_mem member
    exact ⟨fun hit => mem_of_superset ((opened U member x inside).1 hit) larger,
      mem_of_superset (opened U member x inside).2 (union_subset_union larger Subset.rfl)⟩
abbrev AdjoinCompactComplement := @p104_l26
theorem p104_l27 [CompactSpace X] {K : Set X} (compact : IsCompact K) :
    AdjoinCompactComplement K ≤ t ∧ IsClosed[AdjoinCompactComplement K] K ∧
    @CompactSpace X (AdjoinCompactComplement K) := by
  classical
  refine ⟨fun U opened x member =>
    ⟨fun _ => opened.mem_nhds member,mem_of_superset (opened.mem_nhds member) subset_union_left⟩,
    (@isOpen_compl_iff X K (AdjoinCompactComplement K)).mp
      (fun x outside => ⟨fun hit => (outside hit).elim,by simp⟩),?_⟩
  apply (@p100_l50 X (AdjoinCompactComplement K)).mpr
  intro ι U opened cover
  have first : K ⊆ ⋃ i, interior (U i) := by
    intro x inside
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ x))
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ((opened i x hit).1 inside)⟩
  obtain ⟨I,part⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_interior) first
  let A := ⋃ i ∈ I, interior (U i)
  have closed : IsClosed Aᶜ := (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl
  have second : Aᶜ ⊆ ⋃ i, interior (U i ∪ K) := by
    intro x _
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ x))
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (opened i x hit).2⟩
  obtain ⟨J,rest⟩ := closed.isCompact.elim_finite_subcover _ (fun _ => isOpen_interior) second
  refine ⟨I ∪ J,fun x _ => ?_⟩
  by_cases inA : x ∈ A
  · obtain ⟨i,selected,hit⟩ := mem_iUnion₂.mp inA
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union_left _ selected,interior_subset hit⟩
  obtain ⟨j,selected,hit⟩ := mem_iUnion₂.mp (rest inA)
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_union_right _ selected,
    (interior_subset hit).resolve_right (fun inside => inA (part inside))⟩
abbrev CompactComplementRefinementStaysCompact := @p104_l27
theorem p104_l24_reverse (maximal : MaximalCompact t) : CompactSetsClosed X := by
  letI := maximal.1
  intro K compact
  obtain ⟨finer,closed,stillCompact⟩ := p104_l27 compact
  rwa [maximal.2 _ finer stillCompact] at closed
abbrev MaximalCompactImpliesKC := @p104_l24_reverse

section
variable [T2Space X]
def p108_l27 (X : Type*) [TopologicalSpace X] [T2Space X] : TopologicalSpace X where
  IsOpen U := U.Nonempty → IsCompact Uᶜ
  isOpen_univ := by simp
  isOpen_inter U V left right := by
    rintro ⟨x,a,b⟩
    rw [compl_inter]; exact (left ⟨x,a⟩).union (right ⟨x,b⟩)
  isOpen_sUnion family opened := by
    rintro ⟨x,U,member,hit⟩
    apply (opened U member ⟨x,hit⟩).of_isClosed_subset _
      (compl_subset_compl.mpr (subset_sUnion_of_mem member))
    apply isClosed_compl_iff.mpr
    apply isOpen_sUnion
    intro V belongs
    rcases V.eq_empty_or_nonempty with rfl | points
    · exact isOpen_empty
    exact isClosed_compl_iff.mp (opened V belongs points).isClosed
abbrev CocompactTopology := p108_l27
theorem p108_l28 {F : Set X} (proper : F ≠ univ) :
    IsClosed[CocompactTopology X] F ↔ IsCompact F := by
  rw [← @isOpen_compl_iff X F (CocompactTopology X)]
  change (Fᶜ.Nonempty → IsCompact (Fᶜ)ᶜ) ↔ _
  rw [compl_compl]
  exact ⟨fun h => h (nonempty_iff_ne_empty.mpr (mt compl_empty_iff.mp proper)),fun h _ => h⟩
abbrev CocompactProperClosedSets := @p108_l28
theorem problem_5_4_206_a : t ≤ CocompactTopology X := by
  intro U opened
  rcases U.eq_empty_or_nonempty with rfl | points
  · exact isOpen_empty
  exact isClosed_compl_iff.mp (opened points).isClosed
abbrev CocompactTopologyIsCoarser := @problem_5_4_206_a
theorem problem_5_4_206_b : @CompactSpace X (CocompactTopology X) := by
  classical
  apply (@p100_l50 X (CocompactTopology X)).mpr
  intro ι U opened cover
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨∅,fun x _ => isEmptyElim x⟩
  | inr points =>
    obtain ⟨x⟩ := points
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨J,rest⟩ := (opened i ⟨x,hit⟩).elim_finite_subcover U
      (fun j => problem_5_4_206_a _ (opened j)) ((subset_univ _).trans cover)
    refine ⟨insert i J,fun y _ => ?_⟩
    by_cases member : y ∈ U i
    · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,member⟩
    obtain ⟨j,selected,inside⟩ := mem_iUnion₂.mp (rest member)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem selected,inside⟩
abbrev CocompactTopologyCompact := @problem_5_4_206_b
theorem problem_5_4_206_c :
    (@T2Space X (CocompactTopology X) ↔ CompactSpace X) ∧
    (CompactSpace X ↔ CocompactTopology X = t) := by
  have unchanged : CompactSpace X ↔ CocompactTopology X = t := by
    constructor
    · intro compact
      exact le_antisymm (fun U opened _ => opened.isClosed_compl.isCompact) problem_5_4_206_a
    · intro equal
      exact equal ▸ (problem_5_4_206_b (X := X))
  refine ⟨?_,unchanged⟩
  constructor
  · intro separated
    rcases subsingleton_or_nontrivial X with single | many
    · exact isCompact_univ_iff.mp (toFinite _).isCompact
    obtain ⟨x,y,different⟩ := exists_pair_ne X
    obtain ⟨A,B,openA,openB,hit,inB,apart⟩ :=
      @t2_separation X (CocompactTopology X) separated x y different
    have covered : Aᶜ ∪ Bᶜ = univ := by rw [← compl_inter,apart.inter_eq,compl_empty]
    exact isCompact_univ_iff.mp (covered ▸ (openA ⟨x,hit⟩).union (openB ⟨y,inB⟩))
  · intro compact
    rw [unchanged.mp compact]; infer_instance
abbrev CocompactHausdorffIffOriginalCompact := @problem_5_4_206_c

theorem problem_5_4_115_b [CompactSpace X] (x : X) (nonisolated : ¬ IsOpen ({x} : Set X)) :
    @T1Space (Option X) (DuplicatedPointTopology x) ∧
    ∃ A B : Set (Option X), @IsCompact _ (DuplicatedPointTopology x) A ∧
      @IsCompact _ (DuplicatedPointTopology x) B ∧
      ¬ @IsCompact _ (DuplicatedPointTopology x) (A ∩ B) := by
  classical
  letI : TopologicalSpace (Option X) := DuplicatedPointTopology x
  let collapse : Option X → X := fun point => point.getD x
  let alternate (y : X) : Option X := if y = x then none else some y
  have folds : Continuous collapse := by
    apply continuous_def.mpr
    intro U opened
    exact ⟨U,opened,fun _ hit => hit,fun hit => hit,fun _ hit _ => hit⟩
  have sheets (f : X → Option X) (sectionLaw : ∀ y, collapse (f y) = y)
      (ordinary : ∀ y, y ≠ x → f y = some y) : Continuous f := by
    apply continuous_def.mpr
    rintro U ⟨V,opened,includes,extra,returns⟩
    have equal : f ⁻¹' U = V ∩ ({x}ᶜ ∪ f ⁻¹' U) := by
      refine Subset.antisymm (fun y member => ⟨?_,.inr member⟩) ?_
      · rw [← sectionLaw y]
        change f y ∈ U at member
        cases value : f y with
        | none => exact extra (value ▸ member)
        | some z => exact includes z (value ▸ member)
      · rintro y ⟨hit,away | member⟩
        · exact show f y ∈ U by rw [ordinary y away]; exact returns y hit away
        · exact member
    by_cases hit : f x ∈ U
    · have whole : {x}ᶜ ∪ f ⁻¹' U = univ := by
        apply eq_univ_of_forall; intro y
        by_cases same : y = x
        · subst y; exact .inr hit
        · exact .inl same
      rw [equal,whole,inter_univ]; exact opened
    · have smaller : f ⁻¹' U ⊆ {x}ᶜ := by rintro y hy rfl; exact hit hy
      rw [equal,union_eq_self_of_subset_right smaller]
      exact opened.inter isOpen_compl_singleton
  have first := sheets some (fun _ => rfl) (fun _ _ => rfl)
  have second := sheets alternate (by intro y; by_cases h : y = x <;> simp [collapse,alternate,h])
    (fun y away => if_neg away)
  refine ⟨⟨?_⟩,_,_,isCompact_range first,isCompact_range second,fun compact => ?_⟩
  · intro point
    apply isOpen_compl_iff.mp
    cases point with
    | none =>
      have fullTrace : (some : X → Option X) ⁻¹' {none}ᶜ = univ := by ext; simp
      exact (p055_l52 x _).mpr (.inl ⟨by simp,by rw [fullTrace]; exact isOpen_univ⟩)
    | some y =>
      by_cases same : y = x
      · subst y
        refine ⟨univ,isOpen_univ,fun _ _ => trivial,fun _ => trivial,fun z _ away => ?_⟩
        simpa using away
      · refine ⟨{y}ᶜ,isOpen_compl_singleton,?_,fun _ => Ne.symm same,?_⟩
        · intro z member; simpa using member
        · intro z member _; simpa using member
  · have equal : collapse '' (range some ∩ range alternate) = {x}ᶜ := by
      ext y
      constructor
      · rintro ⟨_,⟨⟨z,rfl⟩,⟨w,matchPoint⟩⟩,rfl⟩
        by_cases same : w = x
        · simp [alternate,same] at matchPoint
        simp [alternate,same] at matchPoint
        exact show z ≠ x from matchPoint ▸ same
      · intro away
        exact ⟨some y,⟨mem_range_self _,⟨y,if_neg away⟩⟩,rfl⟩
    have closed := (compact.image folds).isClosed
    rw [equal] at closed
    exact nonisolated (isClosed_compl_iff.mp closed)
abbrev DuplicatedPointCompactIntersectionCounterexample := @problem_5_4_115_b
end

end Wilansky.TopologyForAnalysis.Chapter05
