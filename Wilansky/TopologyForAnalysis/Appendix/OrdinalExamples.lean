import Wilansky.TopologyForAnalysis.Appendix.Separation
import Wilansky.TopologyForAnalysis.Appendix.Products
import Wilansky.TopologyForAnalysis.Chapter08.SphereExamples
import Wilansky.TopologyForAnalysis.Chapter14.ClopenOrder
import Wilansky.TopologyForAnalysis.Chapter14.OrdinalExamples
import Wilansky.TopologyForAnalysis.Chapter14.PlankEdges
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Order Chapter02 Chapter05 Chapter08 Chapter14
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval
local instance : LocallyCompactSpace W := p339_l50.1
local instance : CompactSpace W₊ := p339_l36.1
local instance : Nonempty W := ⟨ordinalZero⟩

theorem p359_l96 : (∃! u : UniformSpace Plank,
    u.toTopologicalSpace = (inferInstance : TopologicalSpace Plank)) ∧
    ¬ CountablyCompactSpace Plank :=
  ⟨problem_14_6_102,p342_l36⟩
abbrev UniqueCompatibleUniformityWithoutCountableCompactness := p359_l96

theorem p372_l76 : T35Space (W × ℝ) ∧ ¬ Realcompact (W × ℝ) ∧
    ¬ Chapter04.Pseudocompact (W × ℝ) := by
  refine ⟨inferInstance,fun real => p340_l25 ?_,fun bounded => Chapter04.problem_4_2_103_c ?_⟩
  · exact lemma_8_6_3 real ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
      ⟨Prod.fst,continuous_fst⟩ (fun _ => rfl)
  exact Chapter04.problem_4_2_104 bounded continuous_snd (fun y => ⟨(ordinalZero,y),rfl⟩)
abbrev TychonoffProductNeitherRealcompactNorPseudocompact := p372_l76

private theorem infiniteCompactCurve {X : Type*} [TopologicalSpace X]
    {curve : OnePoint ℕ → X} (regular : Continuous curve) (injective : Function.Injective curve) :
    ¬ Pseudofinite X := by
  letI : Infinite (OnePoint ℕ) := Infinite.of_injective _ OnePoint.coe_injective
  exact fun small => infinite_range_of_injective injective (small _ (isCompact_range regular))

theorem p373_l43 : ¬ Pseudofinite W := by
  obtain ⟨curve,embedding⟩ := problem_14_5_7
  exact infiniteCompactCurve embedding.continuous embedding.injective
abbrev CountableOrdinalsNotPseudofinite := p373_l43

theorem p373_l45 : ¬ Pseudofinite Plank :=
  infiniteCompactCurve (heightContinuous ordinalZero) (fun _ _ equal =>
    congrArg (fun point : Plank => point.val.1) equal)
abbrev DeletedPlankNotPseudofinite := p373_l45

theorem p379_l111 : ¬ SeparableSpace W := by
  intro small
  obtain ⟨points,dense⟩ := exists_dense_seq W
  obtain ⟨bound,upper,_⟩ := lemma_14_5_1 points
  have bounded : range points ⊆ Iic bound := fun _ hit => mem_Iic.mpr (upper hit)
  exact (belowNext bound).not_ge
    (mem_Iic.mp (closure_minimal bounded isClosed_Iic (dense (nextOrdinal bound))))
abbrev CountableOrdinalIntervalNonseparable := p379_l111

theorem p379_l111_a : ¬ SeparableSpace W₊ := by
  intro small
  have inclusion : IsOpenEmbedding includeOrdinal :=
    ⟨includeOrdinalEmbedding,by rw [includeOrdinalRange]; exact isOpen_compl_singleton⟩
  exact p379_l111 inclusion.separableSpace
abbrev ClosedOrdinalIntervalNonseparable := p379_l111_a

theorem p387_l67_a : Continuous (Prod.snd : ClosedPlank → OnePoint W) ∧
    Function.Surjective (Prod.snd : ClosedPlank → OnePoint W) :=
  ⟨continuous_snd,fun height => ⟨(↑(0 : ℕ),height),rfl⟩⟩
abbrev RestoredPlankProjectsOntoClosedOrdinalFactor := p387_l67_a

private theorem nonseparableByHeight {X : Type*} [TopologicalSpace X] {height : X → OnePoint W}
    (regular : Continuous height) (onto : Function.Surjective height) : ¬ SeparableSpace X := by
  intro small
  haveI := onto.denseRange.separableSpace regular
  exact p379_l111_a (p340_l05.surjective.denseRange.separableSpace p340_l05.continuous)

theorem p379_l113 : ¬ SeparableSpace Plank := nonseparableByHeight p387_l67.1 p387_l67.2
abbrev DeletedPlankNonseparable := p379_l113

theorem p387_l67_b : ¬ SeparableSpace ClosedPlank :=
  nonseparableByHeight p387_l67_a.1 p387_l67_a.2
abbrev RestoredPlankNonseparable := p387_l67_b

theorem p383_l46 : ¬ T4Space (W × W₊) := by
  intro normal
  let graph := {p : W × W₊ | includeOrdinal p.1 = p.2}
  let edge := {p : W × W₊ | p.2 = endpoint}
  have graphClosed : IsClosed graph :=
    isClosed_eq (includeOrdinalEmbedding.continuous.comp continuous_fst) continuous_snd
  have edgeClosed : IsClosed edge := isClosed_eq continuous_snd continuous_const
  have apart : Disjoint graph edge := by
    apply Set.disjoint_left.mpr
    intro p onGraph onEdge
    have equality : includeOrdinal p.1 = endpoint := Eq.trans onGraph onEdge
    have member := mem_range_self (f := includeOrdinal) p.1
    rw [includeOrdinalRange] at member
    exact member equality
  obtain ⟨U,V,openU,openV,coversGraph,coversEdge,disjoint⟩ :=
    normal_separation graphClosed edgeClosed apart
  let inclusion := fun p : W × W => (p.1,includeOrdinal p.2)
  have regular : Continuous inclusion :=
    continuous_fst.prodMk (includeOrdinalEmbedding.continuous.comp continuous_snd)
  obtain ⟨a,square⟩ := tailSquare (U := inclusion ⁻¹' U)
    ((openU.preimage regular).mem_nhdsSet.mpr (by
      rintro ⟨x,y⟩ (same : x = y)
      subst y
      exact coversGraph rfl))
  let slice := fun y : W₊ => (a,y)
  have sliceOpen : IsOpen (slice ⁻¹' V) := openV.preimage (continuous_const.prodMk continuous_id)
  have compact : IsCompact (includeOrdinal ⁻¹' (slice ⁻¹' V)ᶜ) := by
    apply includeOrdinalEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset]
    · exact sliceOpen.isClosed_compl.isCompact
    · rw [includeOrdinalRange]
      rintro _ missing rfl
      exact missing (coversEdge rfl)
  obtain ⟨b,upper⟩ := problem_14_5_105 compact
  let y := nextOrdinal (max a b)
  have above : max a b < y := belowNext _
  have inU : (a,includeOrdinal y) ∈ U :=
    square (show (a,y) ∈ Ici a ×ˢ Ici a from
      ⟨mem_Ici.mpr le_rfl,mem_Ici.mpr ((le_max_left _ _).trans above.le)⟩)
  exact (lt_of_le_of_lt (le_max_right _ _) above).not_ge
    (mem_Iic.mp (upper (show y ∈ includeOrdinal ⁻¹' (slice ⁻¹' V)ᶜ from
      Set.disjoint_left.mp disjoint inU)))
abbrev OrdinalProductFailsNormalSeparation := p383_l46

theorem p383_l62 :
    T35Space (W × W₊) ∧ CountablyCompactSpace (W × W₊) ∧ ¬ T4Space (W × W₊) := by
  haveI := p340_l17
  haveI := problem_14_5_11_b
  exact ⟨inferInstance,p359_l13,p383_l46⟩
abbrev CountablyCompactTychonoffOrdinalProductNotNormal := p383_l62

private theorem compactOrdinalSubset {K : Set (W × W₊)} (small : K.Countable)
    (closed : IsClosed K) : IsCompact K :=
  Chapter07.problem_7_1_104_iii.mp p383_l62.2.1 K small closed

theorem p383_l74 : T35Space (W × W₊) ∧ ¬ T4Space (W × W₊) ∧
    ∀ K : Set (W × W₊), K.Countable → IsClosed K →
      ∀ A : Set (W × W₊), IsClosed A → Disjoint A K → Chapter04.CompletelySeparated A K :=
  ⟨p383_l62.1,p383_l46,fun _ small closed _ other =>
    problem_8_3_5 other (compactOrdinalSubset small closed)⟩
abbrev SeparatingCountableClosedSetsDoesNotGiveNormality := p383_l74

theorem p383_l76 : T35Space (W × W₊) ∧ ¬ T4Space (W × W₊) ∧
    ∀ K : Set (W × W₊), K.Countable → IsClosed K →
      CStarEmbedded (Subtype.val : K → W × W₊) :=
  ⟨p383_l62.1,p383_l46,fun _ small closed =>
    example_8_5_2_a (corollary_8_5_1 (compactOrdinalSubset small closed))⟩
abbrev ExtendingFromCountableClosedSetsDoesNotGiveNormality := p383_l76

theorem p383_l86 :
    (LocallyCompactSpace W ∧ T4Space W) ∧ (CompactSpace W₊ ∧ T2Space W₊) ∧
      ¬ T4Space (W × W₊) := ⟨⟨p339_l50.1,p383_l32⟩,p339_l36,p383_l46⟩
abbrev LocallyCompactNormalTimesCompactHausdorffNeedNotBeNormal := p383_l86

theorem p387_l70 (a : Ordinal.{0}) : IsClopen (Iic a) := by
  refine ⟨isClosed_Iic,?_⟩
  rw [← Iio_succ_eq_Iic]
  exact isOpen_Iio
abbrev OrdinalInitialSegmentsClopen := p387_l70

private theorem disconnectedOrdinals (S : Set Ordinal.{0}) : IsTotallyDisconnected S := by
  intro A _ connected a first b second
  exact le_antisymm
    (mem_Iic.mp (connected.subset_isClopen (p387_l70 b) ⟨b,second,mem_Iic.mpr le_rfl⟩ first))
    (mem_Iic.mp (connected.subset_isClopen (p387_l70 a) ⟨a,first,mem_Iic.mpr le_rfl⟩ second))

theorem p384_l73 : TotallyDisconnectedSpace W :=
  totallyDisconnectedSpace_subtype_iff.mpr (disconnectedOrdinals _)
abbrev CountableOrdinalsTotallyDisconnected := p384_l73

theorem p384_l73_a : TotallyDisconnectedSpace W₊ :=
  totallyDisconnectedSpace_subtype_iff.mpr (disconnectedOrdinals _)
abbrev ClosedOrdinalsTotallyDisconnected := p384_l73_a

theorem p385_l97_a : ZeroDimensional W₊ := by
  haveI := p384_l73_a
  exact p322_l49
abbrev ClosedOrdinalsZeroDimensional := p385_l97_a

theorem p385_l97 : ZeroDimensional W := by
  apply clopenLocalTest.mpr
  intro x U hit opened
  obtain ⟨V,ambient,rfl⟩ := includeOrdinalEmbedding.isInducing.isOpen_iff.mp opened
  obtain ⟨B,both,contains,small⟩ := clopenLocalTest.mp p385_l97_a (includeOrdinal x) V hit ambient
  exact ⟨_,both.preimage includeOrdinalEmbedding.continuous,contains,preimage_mono small⟩
abbrev CountableOrdinalsZeroDimensional := p385_l97

theorem p387_l72 : ZeroDimensional ClosedPlank := by
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  obtain ⟨curve,embedded,_⟩ := example_8_1_3_discrete
  haveI : TotallyDisconnectedSpace (OnePoint ℕ) :=
    embedded.isTotallyDisconnected_range.mp (countable_range curve).isTotallyDisconnected
  haveI : TotallyDisconnectedSpace (OnePoint W) := by
    apply p340_l05.isEmbedding.isTotallyDisconnected_range.mp
    haveI := p384_l73_a
    exact fun A _ connected => connected.subsingleton
  exact p322_l49
abbrev RestoredPlankZeroDimensional := p387_l72

theorem p385_l95 : ZeroDimensional Plank := p385_l56 p387_l72 Plank
abbrev DeletedPlankZeroDimensional := p385_l95

theorem p384_l73_b : TotallyDisconnectedSpace Plank := problem_5_2_111_a p385_l95
abbrev DeletedPlankTotallyDisconnected := p384_l73_b

end Wilansky.TopologyForAnalysis.Appendix
