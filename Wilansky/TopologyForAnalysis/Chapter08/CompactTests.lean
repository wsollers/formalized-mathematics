import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Mathlib.Topology.Compactness.CompactlyCoherentSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter03 Chapter04 Chapter05
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem problem_8_1_7 [LocallyCompactSpace X] (kc : CompactSetsClosed X) : T2Space X := by
  haveI : T1Space X := problem_5_4_106_b kc
  haveI : RegularSpace X := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x N near
    obtain ⟨K,around,inside,compact⟩ := local_compact_nhds near
    exact ⟨K,around,kc _ compact,inside⟩
  infer_instance
abbrev LocallyCompactKCIsHausdorff := @problem_8_1_7

def problem_8_1_115_test (S : Set X) :=
  ∀ K : Set X, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' S)
abbrev KTestSet := @problem_8_1_115_test
abbrev problem_8_1_115_space := CompactlyCoherentSpace
abbrev KSpace := problem_8_1_115_space

theorem problem_8_1_115_a [T1Space X] [CompactlyCoherentSpace X]
    (small : Pseudofinite X) : DiscreteTopology X := by
  apply discreteTopology_iff_forall_isClosed.mpr
  intro S
  apply (CompactlyCoherentSpace.isClosed_iff S).mpr
  intro K compact
  haveI : Finite K := (small K compact).to_subtype
  exact (Set.toFinite _).isClosed
abbrev PseudofiniteTOneKSpaceDiscrete := @problem_8_1_115_a

theorem problem_8_1_115_b : ¬ @CompactlyCoherentSpace ℝ (Chapter02.CocountableTopology ℝ) := by
  letI := Chapter02.CocountableTopology ℝ
  intro coherent
  haveI := problem_5_4_106_b (problem_5_4_106_g ℝ)
  haveI := problem_8_1_115_a (problem_5_4_106_f ℝ)
  exact problem_5_4_106_h.2.2 inferInstance
abbrev CocountableLineFailsKTest := problem_8_1_115_b

theorem problem_8_1_116 (detect : ∀ S : Set X, ∀ x ∈ closure S, ∃ K : Set X,
    IsCompact K ∧ x ∈ K ∧ x ∈ closure (K ∩ S)) : CompactlyCoherentSpace X := by
  apply CompactlyCoherentSpace.of_isClosed
  intro S test
  apply closure_subset_iff_isClosed.mp
  intro x adherent
  obtain ⟨K,compact,member,witness⟩ := detect S x adherent
  obtain ⟨F,closed,trace⟩ := isClosed_induced_iff.mp (test K compact)
  have inside : K ∩ S ⊆ F := by
    rintro y ⟨inK,inS⟩
    change (⟨y,inK⟩ : K) ∈ Subtype.val ⁻¹' F
    rw [trace]
    exact inS
  change (⟨x,member⟩ : K) ∈ Subtype.val ⁻¹' S
  rw [← trace]
  exact closure_minimal inside closed witness
abbrev CompactWitnessesDetectClosedSets := @problem_8_1_116

theorem problem_8_1_117 [WeaklyLocallyCompactSpace X] : CompactlyCoherentSpace X :=
  inferInstance
abbrev CompactNeighborhoodsGiveKSpace := @problem_8_1_117
theorem problem_8_1_118_a [CompactSpace X] : CompactlyCoherentSpace X := problem_8_1_117
abbrev CompactSpacesPassKTest := @problem_8_1_118_a
theorem problem_8_1_118_b [LocallyCompactSpace X] : CompactlyCoherentSpace X := problem_8_1_117
abbrev LocallyCompactSpacesPassKTest := @problem_8_1_118_b
theorem problem_8_1_119 [FirstCountableTopology X] : CompactlyCoherentSpace X := inferInstance
abbrev FirstCountableSpacesPassKTest := @problem_8_1_119
theorem problem_8_1_120 [CompactlyCoherentSpace X] {f : X → Y}
    (tests : ∀ K : Set X, IsCompact K → ContinuousOn f K) : Continuous f := by
  apply continuous_def.mpr
  intro U opened
  apply CompactlyCoherentSpace.isOpen_iff.mpr
  intro K compact
  exact opened.preimage (continuousOn_iff_continuous_restrict.mp (tests K compact))
abbrev ContinuousOnCompactTests := @problem_8_1_120

private theorem compactTrace {K S : Set X} (compact : IsCompact K)
    (test : KTestSet S) : IsCompact (K ∩ S) := by
  obtain ⟨F,closed,trace⟩ := isClosed_induced_iff.mp (test K compact)
  have equal : K ∩ S = K ∩ F := by
    ext x
    by_cases member : x ∈ K
    · have same := Set.ext_iff.mp trace (⟨x,member⟩ : K)
      exact and_congr_right fun _ => same.symm
    · simp [member]
  rw [equal]
  exact compact.inter_right closed

private theorem compactAtInfinity {S : Set X} (test : KTestSet S) :
    IsCompact (insert ∞ (((↑) : X → OnePoint X) '' S)) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U opened cover
  obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_insert _ _))
  let K := (((↑) : X → OnePoint X) ⁻¹' U i)ᶜ
  have small : IsCompact K := (OnePoint.isOpen_def.mp (opened i)).1 hit
  have compact := (compactTrace small test).image continuous_coe
  obtain ⟨J,covers⟩ := compact.elim_finite_subcover U opened
    ((image_mono inter_subset_right).trans ((subset_insert _ _).trans cover))
  refine ⟨insert i J,?_⟩
  rintro y (rfl | ⟨x,member,rfl⟩)
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hit⟩
  · by_cases taken : (x : OnePoint X) ∈ U i
    · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,taken⟩
    obtain ⟨j,selected,captured⟩ := mem_iUnion₂.mp (covers ⟨x,⟨taken,member⟩,rfl⟩)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem selected,captured⟩

private theorem finitePartCompact {A : Set (OnePoint X)} (compact : IsCompact A)
    (missing : ∞ ∉ A) : IsCompact (((↑) : X → OnePoint X) ⁻¹' A) := by
  apply OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' compact
  exact fun y member => ne_infty_iff_exists.mp fun equal => missing (equal ▸ member)

theorem problem_8_1_203 (kc : CompactSetsClosed X) :
    CompactSetsClosed (OnePoint X) ↔ CompactlyCoherentSpace X := by
  let inclusion := ((↑) : X → OnePoint X)
  constructor
  · intro extended
    apply CompactlyCoherentSpace.of_isClosed
    intro S test
    have closed := (extended _ (compactAtInfinity test)).preimage continuous_coe
    have same : inclusion ⁻¹' insert ∞ (inclusion '' S) = S := by
      ext x; simp [inclusion,coe_ne_infty,preimage_image_eq _ coe_injective]
    rw [← same]
    exact closed
  · intro coherent A compact
    by_cases contains : ∞ ∈ A
    · apply (isClosed_iff_of_mem contains).mpr
      apply (CompactlyCoherentSpace.isClosed_iff _).mpr
      intro K small
      have closed : IsClosed (inclusion '' K) := isClosed_image_coe.mpr ⟨kc _ small,small⟩
      have part := finitePartCompact (compact.inter_right closed)
        (fun hit => infty_notMem_image_coe hit.2)
      have same : (Subtype.val : K → X) ⁻¹' (inclusion ⁻¹' (A ∩ inclusion '' K)) =
          Subtype.val ⁻¹' (inclusion ⁻¹' A) := by
        ext x
        exact ⟨And.left,fun hit => ⟨hit,mem_image_of_mem inclusion x.property⟩⟩
      rw [← same]
      exact (kc _ part).preimage continuous_subtype_val
    · have part := finitePartCompact compact contains
      exact (isClosed_iff_of_notMem contains).mpr ⟨kc _ part,part⟩
abbrev KCOfExtensionExactlyCompactCoherence := @problem_8_1_203

theorem problem_8_1_204_a [T2Space X] :
    LocallyCompactSpace X ↔ T2Space (OnePoint X) := by
  constructor
  · intro localSpace; infer_instance
  · intro separated
    exact isOpenEmbedding_coe.isEmbedding.toHomeomorph.locallyCompactSpace_iff.mpr
      (theorem_5_4_12 isOpen_range_coe)
abbrev HausdorffExtensionDetectsLocalCompactness := @problem_8_1_204_a
theorem problem_8_1_204_b [T2Space X] : CompactlyCoherentSpace X ↔
    CompactSetsClosed (OnePoint X) := (problem_8_1_203 example_5_4_4_a).symm
abbrev KCOfHausdorffDomainExtension := @problem_8_1_204_b

theorem problem_8_1_205 : CompactSetsClosed (OnePoint RationalCopy) ∧
    CompactSpace (OnePoint RationalCopy) ∧ ¬ T2Space (OnePoint RationalCopy) :=
  ⟨problem_8_1_204_b.mp problem_8_1_119,inferInstance,p104_l23.2⟩
abbrev CompactKCRationalExtensionNotHausdorff := problem_8_1_205

theorem problem_8_1_206_hint : IsSeqClosed (diagonal (OnePoint RationalCopy)) ∧
    ¬ IsClosed (diagonal (OnePoint RationalCopy)) :=
  ⟨Chapter06.problem_6_7_10.mp (problem_5_4_106_a problem_8_1_205.1),
    mt Chapter06.example_6_7_1.mp problem_8_1_205.2.2⟩
abbrev SequentiallyClosedNonclosedDiagonal := problem_8_1_206_hint

end Wilansky.TopologyForAnalysis.Chapter08
