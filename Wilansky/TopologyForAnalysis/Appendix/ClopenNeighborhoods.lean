import Wilansky.TopologyForAnalysis.Appendix.SequencesAndClosure
import Wilansky.TopologyForAnalysis.Chapter14.ClopenOrder

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace OnePoint Chapter02 Chapter04 Chapter05 Chapter14

def p386_l57 : TopologicalSpace ℝ :=
  induced (fun x : ℝ => x ∈ Ioo (0 : ℝ) 1) ⊥
abbrev IntervalPartitionTopology := p386_l57

theorem p386_l58 : @RegularSpace ℝ IntervalPartitionTopology ∧
    ¬ @RegularSpace ℝ ((inferInstance : TopologicalSpace ℝ) ⊔ IntervalPartitionTopology) := by
  constructor
  · letI : TopologicalSpace Prop := ⊥
    letI : DiscreteTopology Prop := ⟨rfl⟩
    exact regularSpace_induced (fun x : ℝ => x ∈ Ioo (0 : ℝ) 1)
  let interval := Ioo (0 : ℝ) 1
  let usual := (inferInstance : TopologicalSpace ℝ)
  have limit : (0 : ℝ) ∈ closure interval := by
    simp [interval,closure_Ioo zero_ne_one]
  have middle : (1 / 2 : ℝ) ∈ interval := by norm_num [interval]
  have partitionOpen : IsOpen[IntervalPartitionTopology] interval := by
    letI : TopologicalSpace Prop := ⊥
    letI : DiscreteTopology Prop := ⟨rfl⟩
    refine isOpen_induced_iff.mpr ⟨{True},isOpen_discrete _,?_⟩
    ext x
    simp [interval]
  have common : IsOpen[usual ⊔ IntervalPartitionTopology] interval :=
    isOpen_sup.mpr ⟨isOpen_Ioo,partitionOpen⟩
  intro regular
  letI := usual ⊔ IntervalPartitionTopology
  have follows : (1 / 2 : ℝ) ⤳ 0 := by
    apply specializes_iff_forall_open.mpr
    intro U opened contains
    obtain ⟨x,member,inside⟩ := (@mem_closure_iff ℝ usual _ _).mp limit U
      (isOpen_sup.mp opened).1 contains
    letI : TopologicalSpace Prop := ⊥
    obtain ⟨V,_,description⟩ := isOpen_induced_iff.mp (isOpen_sup.mp opened).2
    rw [← description] at member ⊢
    change (x ∈ interval) ∈ V at member
    change ((1 / 2 : ℝ) ∈ interval) ∈ V
    rwa [propext (iff_of_true middle inside)]
  exact (lt_irrefl (0 : ℝ)) (follows.symm.mem_open common middle).1
abbrev CommonOpensOfTwoRegularTopologiesCanFailRegularity := p386_l58

theorem p385_l46 {ι : Type*} (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    (basis : ∀ i, ZeroDimensional (spaces i)) : ZeroDimensional (∀ i, spaces i) := by
  classical
  apply clopenLocalTest.mpr
  intro x U member opened
  obtain ⟨indices,box,valid,inside⟩ := isOpen_pi_iff.mp opened x member
  choose piece both contains small using fun i (hi : i ∈ indices) =>
    clopenLocalTest.mp (basis i) (x i) (box i) (valid i hi).2 (valid i hi).1
  let patch (i : ι) := if hi : i ∈ indices then piece i hi else univ
  refine ⟨⋂ i ∈ indices, Function.eval i ⁻¹' patch i,
    isClopen_biInter_finset (fun i hi => IsClopen.preimage ?_ (continuous_apply i)),
    mem_iInter₂.mpr (fun i hi => ?_),fun y hit => inside (fun i hi => ?_)⟩
  · simpa [patch,hi] using both i hi
  · simpa [patch,hi] using contains i hi
  · apply small i hi
    have member : y i ∈ patch i := mem_iInter₂.mp hit i hi
    rw [show patch i = piece i hi from dif_pos (show i ∈ indices from hi)] at member
    exact member
abbrev ProductsOfClopenBasisSpaces := @p385_l46

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]

theorem p387_l46 (basis : ZeroDimensional X) (x : X) {U : Set X}
    (opened : IsOpen U) (member : x ∈ U) :
    ∃ V : Set X, IsClopen V ∧ IsCompact V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨K,compact,near,small⟩ := exists_compact_subset opened member
  obtain ⟨V,both,contains,inside⟩ := clopenLocalTest.mp basis x _ near isOpen_interior
  have subset := inside.trans interior_subset
  exact ⟨V,both,compact.of_isClosed_subset both.1 subset,contains,subset.trans small⟩
abbrev CompactClopenNeighborhoodRefinement := @p387_l46

theorem p387_l47 (basis : ZeroDimensional X) {K : Set X} (compact : IsCompact K) :
    ∃ V : Set X, IsClopen V ∧ IsCompact V ∧ K ⊆ V := by
  choose piece both small contains _bound using fun x : X => p387_l46 basis x isOpen_univ (mem_univ x)
  obtain ⟨indices,cover⟩ := compact.elim_finite_subcover piece (fun x => (both x).2)
    (fun x _ => mem_iUnion.mpr ⟨x,contains x⟩)
  exact ⟨_,isClopen_biUnion_finset (fun x _ => both x),
    indices.isCompact_biUnion (fun x _ => small x),cover⟩
abbrev CompactSetHasCompactClopenSuperset := @p387_l47

theorem p387_l49 (basis : ZeroDimensional X) {U : Set (OnePoint X)} (opened : IsOpen U)
    (member : ∞ ∈ U) : ∃ V : Set (OnePoint X), IsClopen V ∧ ∞ ∈ V ∧ V ⊆ U := by
  have away : ∞ ∉ Uᶜ := not_not.mpr member
  obtain ⟨_,compact⟩ := (isClosed_iff_of_notMem away).mp opened.isClosed_compl
  obtain ⟨K,both,small,inside⟩ := p387_l47 basis compact
  have patch : IsClopen (((↑) : X → OnePoint X) '' K) :=
    ⟨isClosed_image_coe.mpr ⟨both.1,small⟩,isOpen_image_coe.mpr both.2⟩
  refine ⟨_,patch.compl,infty_notMem_image_coe,?_⟩
  intro point outside
  by_contra missing
  obtain ⟨x,rfl⟩ := ne_infty_iff_exists.mp (show point ≠ ∞ from fun eq => missing (eq.symm ▸ member))
  exact outside (mem_image_of_mem _ (inside missing))
abbrev InfinityHasClopenNeighborhoodBasis := @p387_l49

theorem p385_l51 (basis : ZeroDimensional X) : ZeroDimensional (OnePoint X) := by
  apply clopenLocalTest.mpr
  intro point U member opened
  induction point using OnePoint.rec with
  | infty => exact p387_l49 basis opened member
  | coe x =>
    obtain ⟨V,both,compact,hit,inside⟩ := p387_l46 basis x (opened.preimage continuous_coe) member
    exact ⟨_,⟨isClosed_image_coe.mpr ⟨both.1,compact⟩,isOpen_image_coe.mpr both.2⟩,
      mem_image_of_mem _ hit,image_subset_iff.mpr inside⟩
abbrev LocallyCompactClopenBasisPassesToInfinity := @p385_l51

theorem p385_l47 [T2Space X] [TotallyDisconnectedSpace X] : ZeroDimensional X := by
  apply clopenLocalTest.mpr
  intro x U member opened
  obtain ⟨K,compact,near,small⟩ := exists_compact_subset opened member
  haveI := isCompact_iff_compactSpace.mp compact
  obtain ⟨V,both,atPoint,inside⟩ :=
    compact_exists_isClopen_in_isOpen (isOpen_interior.preimage
      (continuous_subtype_val : Continuous (Subtype.val : K → X)))
      (show (⟨x,interior_subset near⟩ : K) ∈ Subtype.val ⁻¹' interior K from near)
  obtain ⟨O,openO,description⟩ := isOpen_induced_iff.mp both.2
  have imageEq : Subtype.val '' V = O ∩ interior K := by
    ext y
    constructor
    · rintro ⟨z,hit,rfl⟩
      exact ⟨show z ∈ Subtype.val ⁻¹' O by rwa [description],inside hit⟩
    · rintro ⟨hit,nearby⟩
      exact ⟨⟨y,interior_subset nearby⟩,description ▸
        (show (⟨y,interior_subset nearby⟩ : K) ∈ Subtype.val ⁻¹' O from hit),rfl⟩
  refine ⟨Subtype.val '' V,⟨(both.1.isCompact.image continuous_subtype_val).isClosed,?_⟩,
    mem_image_of_mem _ atPoint,?_⟩
  · rw [imageEq]
    exact openO.inter isOpen_interior
  · rintro _ ⟨y,_,rfl⟩
    exact small y.property
abbrev LocallyCompactTotallyDisconnectedHausdorffHasClopenBasis := @p385_l47

theorem p385_l50 [T2Space X] [TotallyDisconnectedSpace X] : ZeroDimensional (OnePoint X) :=
  p385_l51 p385_l47
abbrev LocallyCompactSeparatedComponentsGiveClopenExtension := @p385_l50

theorem p384_l55 [T2Space X] [TotallyDisconnectedSpace X] :
    TotallyDisconnectedSpace (OnePoint X) := problem_5_2_111_a p385_l50
abbrev TotallyDisconnectedLocallyCompactHausdorffExtension := @p384_l55

end Wilansky.TopologyForAnalysis.Appendix
