import Wilansky.TopologyForAnalysis.Chapter12.Category
import Wilansky.TopologyForAnalysis.Chapter04.ClopenCover
import Wilansky.TopologyForAnalysis.Chapter08.BoundaryExamples
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Wilansky.TopologyForAnalysis.Chapter10.Refinements

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace
open scoped Pointwise
universe u

private theorem refineCountableCover {X : Type u} [TopologicalSpace X] [RegularSpace X]
    [LindelofSpace X] [Nonempty X] : ParacompactSpace X := by
  classical
  constructor
  intro ι U opened cover
  choose index inside using iUnion_eq_univ_iff.mp cover
  choose K near closed fits using fun x =>
    exists_mem_nhds_isClosed_subset ((opened (index x)).mem_nhds (inside x))
  have covers : univ ⊆ ⋃ x, interior (K x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩
  obtain ⟨D,countable,small⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) covers
  obtain ⟨list,included⟩ := countable_iff_exists_subset_range.mp countable
  have hit (x : X) : ∃ n, x ∈ interior (K (list n)) := by
    obtain ⟨y,member,within⟩ := mem_iUnion₂.mp (small (mem_univ x))
    obtain ⟨n,rfl⟩ := included member
    exact ⟨n,within⟩
  let pieces (n : ℕ) := U (index (list n)) \ ⋃ m < n, K (list m)
  refine ⟨ULift.{u} ℕ,pieces ∘ ULift.down,fun n => (opened _).sdiff
    ((finite_Iio n.down).isClosed_biUnion fun m _ => closed _),iUnion_eq_univ_iff.mpr ?_,?_,
    fun n => ⟨index (list n.down),sdiff_subset⟩⟩
  · intro x
    have someClosed : ∃ n, x ∈ K (list n) := (hit x).imp fun _ h => interior_subset h
    refine ⟨ULift.up (Nat.find someClosed),fits _ (Nat.find_spec someClosed),?_⟩
    intro earlier
    obtain ⟨m,less,member⟩ := mem_iUnion₂.mp earlier
    exact Nat.find_min someClosed less member
  refine LocallyFinite.comp_injective (f := pieces) ?_ ULift.down_injective
  intro x
  obtain ⟨n,member⟩ := hit x
  refine ⟨_,isOpen_interior.mem_nhds member,(finite_Iic n).subset ?_⟩
  rintro m ⟨y,belongs,inside⟩
  exact le_of_not_gt fun larger => belongs.2 (mem_iUnion₂.mpr ⟨n,larger,interior_subset inside⟩)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

private theorem compactGenerator :
    ∃ S : Subgroup G, IsClopen (S : Set G) ∧ IsSigmaCompact (S : Set G) := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨K,compact,near⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  obtain ⟨C,around,closed,sub⟩ := exists_mem_nhds_isClosed_subset near
  have finiteCover := (compact.of_isClosed_subset closed sub).inter_right
    (closed.preimage continuous_inv)
  let V := C ∩ C⁻¹
  obtain ⟨S,equal,clopen⟩ := problem_12_1_114 (p261_l40 around).1 (p261_l40 around).2
  refine ⟨S,clopen,?_⟩
  rw [equal]
  apply isSigmaCompact_iUnion_of_isCompact
  intro n
  induction n with
  | zero => simpa [V] using (show IsCompact V from finiteCover)
  | succ n previous =>
    rw [pow_succ]
    exact previous.mul finiteCover

theorem problem_12_1_120 :
    ∃ (S : Subgroup G) (piece : G ⧸ S → Set G),
      (⋃ i, piece i) = univ ∧ (Pairwise fun i j => Disjoint (piece i) (piece j)) ∧
      ∀ i, IsClopen (piece i) ∧ SigmaCompactSpace (piece i) ∧ LocallyCompactSpace (piece i) ∧
        Chapter08.Hemicompact (piece i) ∧ LindelofSpace (piece i) ∧ NormalSpace (piece i) := by
  obtain ⟨S,clopen,countable⟩ := compactGenerator (G := G)
  let q : G → G ⧸ S := QuotientGroup.mk
  let piece := fun i => q ⁻¹' {i}
  haveI := QuotientGroup.discreteTopology clopen.2
  haveI := theorem_12_1_4_regular (G := G)
  refine ⟨S,piece,eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨q x,rfl⟩),?_,?_⟩
  · intro i j distinct
    exact disjoint_left.mpr fun _ first second => distinct (Eq.trans (Eq.symm first) second)
  intro i
  have both : IsClopen (piece i) :=
    (isClopen_discrete {i}).preimage (QuotientGroup.isQuotientMap_mk S).continuous
  haveI := both.1.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SigmaCompactSpace (piece i) := by
    obtain ⟨x,rfl⟩ := (QuotientGroup.isQuotientMap_mk S).surjective i
    have equality : piece (q x) = (x * ·) '' (S : Set G) := by
      ext y
      constructor
      · intro hit
        exact ⟨x⁻¹*y,QuotientGroup.eq.mp (Eq.symm hit),mul_inv_cancel_left _ _⟩
      rintro ⟨s,member,rfl⟩
      exact Eq.symm (QuotientGroup.eq.mpr (by simpa using member))
    exact isSigmaCompact_iff_sigmaCompactSpace.mp (equality.symm ▸
      countable.image (continuous_const.mul continuous_id))
  exact ⟨both,inferInstance,inferInstance,Chapter08.problem_8_1_125,inferInstance,inferInstance⟩
abbrev ClopenSigmaCompactCosetPartition := @problem_12_1_120 -- 270:51-56

theorem problem_12_1_121_a : NormalSpace G ∧ ParacompactSpace G := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨S,piece,cover,apart,properties⟩ := problem_12_1_120 (G := G)
  refine ⟨Chapter04.problem_4_1_123_corrected piece (fun i => (properties i).1.2)
    (fun i => (properties i).2.2.2.2.2) apart cover,?_⟩
  apply (Chapter10.problem_10_2_123 cover apart (fun i => (properties i).1) ?_).2
  intro i
  haveI := (properties i).2.2.2.2.1
  cases isEmpty_or_nonempty (piece i) with
  | inl empty => exact Chapter10.problem_10_2_123_discrete
  | inr inhabited => exact ⟨inferInstance,refineCountableCover⟩
abbrev LocallyCompactGroupsNormalAndParacompact := @problem_12_1_121_a -- 270:57-62

theorem problem_12_1_121_b (small : SeparableSpace G ∨ ConnectedSpace G) :
    SigmaCompactSpace G ∧ Chapter08.Hemicompact G ∧ LindelofSpace G := by
  haveI := theorem_12_1_4_regular (G := G)
  haveI : SigmaCompactSpace G := by
    rcases small with separable | connected
    · infer_instance
    obtain ⟨S,clopen,covered⟩ := compactGenerator (G := G)
    rw [clopen.eq_univ ⟨1,S.one_mem⟩] at covered
    exact isSigmaCompact_univ_iff.mp covered
  exact ⟨inferInstance,Chapter08.problem_8_1_125,inferInstance⟩
abbrev SeparableOrConnectedLocallyCompactGroupsHemicompact := @problem_12_1_121_b -- 270:58-63

private abbrev usualRealTopology : TopologicalSpace ℝ := inferInstance

private theorem separableCoarserLine {t : TopologicalSpace ℝ} (coarser : usualRealTopology ≤ t) :
    @SeparableSpace ℝ t :=
  @DenseRange.separableSpace ℝ ℝ usualRealTopology inferInstance t id
    Function.surjective_id.denseRange (continuous_id_of_le coarser)

theorem problem_12_2_121_line (t : TopologicalSpace ℝ) (law : @IsTopologicalAddGroup ℝ t _)
    (coarser : usualRealTopology ≤ t) (compact : @LocallyCompactSpace ℝ t)
    (separated : @T2Space ℝ t) : usualRealTopology = t := by
  exact problem_12_2_121 (G := Multiplicative ℝ) (s := usualRealTopology) (t := t)
    (by infer_instance) (by letI := t; infer_instance) coarser inferInstance compact inferInstance
    separated inferInstance (separableCoarserLine coarser)
abbrev LocallyCompactHausdorffRealGroupCannotBeCoarsened := problem_12_2_121_line -- 280:21-23

theorem problem_12_2_123_line (t : TopologicalSpace ℝ) (law : @IsTopologicalAddGroup ℝ t _)
    (coarser : usualRealTopology ≤ t)
    (complete : @TopologicalSpace.IsCompletelyMetrizableSpace ℝ t) :
    usualRealTopology = t := by
  exact problem_12_2_123_complete (X := Multiplicative ℝ)
    (s := usualRealTopology) (t := t)
    (by infer_instance) (by letI := t; infer_instance) coarser inferInstance inferInstance
    complete (separableCoarserLine coarser)
abbrev CompletelyMetrizableRealGroupCannotBeCoarsened := problem_12_2_123_line -- 280:37-38

private theorem compactPullback {X Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {e : X → Y} (bijective : Function.Bijective e) :
    @CompactSpace X (induced e inferInstance) ∧ @T2Space X (induced e inferInstance) := by
  letI := induced e (inferInstance : TopologicalSpace Y)
  have closed : IsClosedEmbedding e :=
    ⟨bijective.1.isEmbedding_induced,by rw [bijective.2.range_eq]; exact isClosed_univ⟩
  exact ⟨closed.compactSpace,closed.isEmbedding.t2Space⟩

theorem problem_12_1_201 :
    ¬ @IsTopologicalAddGroup ℝ
      (TopologicalSpace.induced (Chapter08.restore (0 : ℝ)) inferInstance) _ := by
  haveI : LocallyCompactSpace (↥({(0 : ℝ)}ᶜ : Set ℝ)) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have bijective := (Chapter08.problem_8_1_121_puncture (0 : ℝ)).2
  have regular := Chapter08.problem_8_1_121_corrected (fun _ compact => compact.isClosed) (0 : ℝ)
  obtain ⟨compact,separated⟩ := compactPullback bijective
  have noncompact : ¬ CompactSpace ℝ := not_compactSpace_iff.mpr inferInstance
  intro law
  let t := TopologicalSpace.induced (Chapter08.restore (0 : ℝ)) inferInstance
  have localCompact : @LocallyCompactSpace ℝ t := by letI := t; infer_instance
  have equal := problem_12_2_121_line t law (continuous_iff_le_induced.mp regular) localCompact separated
  apply noncompact
  change @CompactSpace ℝ usualRealTopology
  rw [equal]
  exact compact
abbrev RealNoPointCompactificationNotAdditive := problem_12_1_201 -- 271:11-12

end Wilansky.TopologyForAnalysis.Chapter12
