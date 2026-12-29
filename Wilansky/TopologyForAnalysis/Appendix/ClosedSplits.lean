import Wilansky.TopologyForAnalysis.Appendix.SimpleExtensions
import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.NeighborhoodCriteria
import Wilansky.TopologyForAnalysis.Chapter04.ClopenCover
import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter10.Sums

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter06 Chapter10
universe u
variable {X : Type u} [original : TopologicalSpace X] {S : Set X}

theorem extensionComplementTrace (S : Set X) :
    induced (Subtype.val : ↥(Sᶜ) → X) (SimpleExtension original S) =
      induced Subtype.val original := by
  simp [SimpleExtension,example_6_2_2,induced_inf,induced_generateFrom_eq,
    show (Subtype.val : ↥(Sᶜ) → X) ⁻¹' S = ∅ by ext; simp]
  exact le_generateFrom fun _ member => (mem_singleton_iff.mp member).symm ▸ isOpen_empty

private theorem splitTransfer (property : (Y : Type u) → [TopologicalSpace Y] → Prop)
    (closed : IsClosed S) (left : property S) (right : property ↥(Sᶜ))
    (glue : ∀ (Y : Type u) [TopologicalSpace Y] (pieces : Bool → Set Y),
      (∀ i, IsClopen (pieces i)) → (⋃ i, pieces i) = univ →
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) →
      (∀ i, property (pieces i)) → property Y) :
    @property X (SimpleExtension original S) := by
  have both : @IsClopen X (SimpleExtension original S) S :=
    ⟨closed.mono (show SimpleExtension original S ≤ original from inf_le_left),extraOpen _ _⟩
  let pieces : Bool → Set X := fun i => if i then S else Sᶜ
  refine @glue X (SimpleExtension original S) pieces ?_ ?_ ?_ ?_
  · letI := SimpleExtension original S
    rintro (_ | _)
    · exact both.compl
    · exact both
  · exact iUnion_eq_univ_iff.mpr fun x => (em (x ∈ S)).elim
      (fun inside => ⟨true,inside⟩) (fun outside => ⟨false,outside⟩)
  · intro i j different
    cases i <;> cases j
    · exact (different rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (different rfl).elim
  · rintro (_ | _)
    · change @property ↥(Sᶜ) (induced Subtype.val (SimpleExtension original S))
      rw [extensionComplementTrace]
      exact right
    · change @property S (induced Subtype.val (SimpleExtension original S))
      rw [extensionTrace]
      exact left

theorem p357_l45 {ι : Type*} [Finite ι] (pieces : ι → Set X)
    (opened : ∀ i, IsOpen (pieces i)) (cover : ⋃ i, pieces i = univ)
    (apart : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (regular : ∀ i, CompletelyRegularSpace (pieces i)) : CompletelyRegularSpace X := by
  classical
  constructor
  intro x F closed outside
  obtain ⟨i,inside⟩ := iUnion_eq_univ_iff.mp cover x
  let point : pieces i := ⟨x,inside⟩
  obtain ⟨localTest,continuous,zero,one⟩ := CompletelyRegularSpace.completely_regular
    point _ (closed.preimage continuous_subtype_val) outside
  let test := fun y : X => if h : y ∈ pieces i then localTest ⟨y,h⟩ else 1
  refine ⟨test,⟨?_⟩,by simpa [test,inside,point] using zero,?_⟩
  · intro U openU
    apply isOpen_iff_mem_nhds.mpr
    intro y hit
    by_cases belongs : y ∈ pieces i
    · have member : localTest ⟨y,belongs⟩ ∈ U := by
        simpa [test,belongs] using (show test y ∈ U from hit)
      apply mem_of_superset ((opened i).isOpenMap_subtype_val.image_mem_nhds
        ((openU.preimage continuous).mem_nhds member))
      rintro _ ⟨z,inU,rfl⟩
      simpa [mem_preimage,test,z.property] using inU
    · obtain ⟨j,part⟩ := iUnion_eq_univ_iff.mp cover y
      have different : j ≠ i := fun same => belongs (same ▸ part)
      have inU : (1 : unitInterval) ∈ U := by
        simpa [test,belongs] using (show test y ∈ U from hit)
      refine mem_of_superset ((opened j).mem_nhds part) fun z member => ?_
      have miss := disjoint_left.mp (apart different) member
      simpa [mem_preimage,test,miss] using inU
  · intro y member
    change test y = 1
    by_cases belongs : y ∈ pieces i
    · simpa [test,belongs] using one (show (⟨y,belongs⟩ : pieces i) ∈
        Subtype.val ⁻¹' F from member)
    · simp [test,belongs]
abbrev CompletelyRegularFiniteDisjointOpenCover := @p357_l45

theorem p357_l26 [CompletelyRegularSpace X] (closed : IsClosed S) :
    @CompletelyRegularSpace X (SimpleExtension original S) := by
  refine splitTransfer CompletelyRegularSpace closed inferInstance inferInstance ?_
  intro Y topology pieces both cover apart regular
  exact p357_l45 pieces (fun i => (both i).2) cover apart regular
abbrev AdjoiningClosedSetPreservesCompleteRegularity := @p357_l26

theorem p370_l79 [NormalSpace X] (closed : IsClosed S) [NormalSpace ↥(Sᶜ)] :
    @NormalSpace X (SimpleExtension original S) := by
  refine splitTransfer NormalSpace closed closed.isClosedEmbedding_subtypeVal.normalSpace
    inferInstance ?_
  intro Y topology pieces both cover apart normal
  exact problem_4_1_123_corrected pieces (fun i => (both i).2) normal apart cover
abbrev NormalClosedSplitFromNormalComplement := @p370_l79

theorem p371_l43 (paracompact : RegularParacompact X) (closed : IsClosed S)
    (other : RegularParacompact ↥(Sᶜ)) : @RegularParacompact X (SimpleExtension original S) := by
  refine splitTransfer RegularParacompact closed (problem_10_2_124 paracompact closed) other ?_
  intro Y topology pieces both cover apart localCovers
  exact problem_10_2_123 cover apart both localCovers
abbrev ParacompactClosedSplitFromParacompactComplement := @p371_l43

theorem p375_l33 [RegularSpace X] (closed : IsClosed S) :
    @RegularSpace X (SimpleExtension original S) := by
  refine splitTransfer RegularSpace closed inferInstance inferInstance ?_
  intro Y topology pieces both cover _ regular
  apply p375_l51
  intro y
  obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover y
  exact ⟨_,(both i).2.mem_nhds hit,(both i).1,regular i⟩
abbrev AdjoiningClosedSetPreservesRegularity := @p375_l33

theorem p376_l49 [SigmaCompactSpace X] (closed : IsClosed S) [SigmaCompactSpace ↥(Sᶜ)] :
    @SigmaCompactSpace X (SimpleExtension original S) := by
  refine splitTransfer SigmaCompactSpace closed closed.sigmaCompactSpace inferInstance ?_
  intro Y topology pieces both cover _ small
  exact p376_l56 pieces (fun i => (both i).2) cover
abbrev SigmaCompactClosedSplitFromSigmaCompactComplement := @p376_l49

theorem p369_l60 [MetrizableSpace X] (closed : IsClosed S) :
    @MetrizableSpace X (SimpleExtension original S) := by
  refine splitTransfer MetrizableSpace closed inferInstance inferInstance ?_
  intro Y topology pieces both cover apart metrizable
  letI : ∀ i, MetricSpace (pieces i) := fun i => metrizableSpaceMetric _
  haveI := problem_10_1_103_b (E := fun i => ↥(pieces i))
  exact (partitionHomeomorph pieces (fun i => (both i).2)
    (iUnion_eq_univ_iff.mp cover) apart).symm.isEmbedding.metrizableSpace
abbrev AdjoiningClosedSetPreservesMetrizability := @p369_l60

end Wilansky.TopologyForAnalysis.Appendix
