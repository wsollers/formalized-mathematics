import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter02 Chapter04
variable {X : Type*}

theorem example_5_3_1_a : @FirstCountableTopology ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  constructor
  intro x
  apply HasBasis.isCountablyGenerated (s := fun n => Ico x (x + reciprocal n))
    (p := fun _ => True)
  constructor
  intro U
  rw [rightNeighborhood]
  constructor
  · rintro ⟨b,above,inside⟩
    obtain ⟨n,small⟩ := smallReciprocal (sub_pos.2 above)
    exact ⟨n,trivial,fun y member => inside ⟨member.1,member.2.trans (by linarith)⟩⟩
  · rintro ⟨n,_,inside⟩
    exact ⟨_,lt_add_of_pos_right _ (reciprocalPositive n),inside⟩
abbrev RightHalfOpenFirstCountable := example_5_3_1_a
theorem example_5_3_1_b : @SeparableSpace ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  refine ⟨range ((↑) : ℚ → ℝ),countable_range _,fun x => mem_closure_iff_nhds.2 ?_⟩
  intro N near
  obtain ⟨b,above,inside⟩ := (rightNeighborhood _ _).1 near
  obtain ⟨q,lower,upper⟩ := exists_rat_btwn above
  exact ⟨_,inside ⟨lower.le,upper⟩,mem_range_self q⟩
abbrev RightHalfOpenSeparable := example_5_3_1_b
theorem example_5_3_1_c : ¬ @SecondCountableTopology ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  intro second
  have chooseBasic (x : ℝ) : ∃ U : countableBasis ℝ, x ∈ U.val ∧ U.val ⊆ Ici x := by
    obtain ⟨U,basic,member,inside⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp
      ((rightNeighborhood x (Ici x)).mpr ⟨x+1,lt_add_one _,fun _ member => member.1⟩)
    exact ⟨⟨U,basic⟩,member,inside⟩
  choose U member inside using chooseBasic
  have injective : Function.Injective U := by
    intro x y equal
    exact le_antisymm (inside x (by rw [equal]; exact member y))
      (inside y (by rw [← equal]; exact member x))
  letI : Countable (countableBasis ℝ) := (countable_countableBasis ℝ).to_subtype
  exact not_countable injective.countable
abbrev RightHalfOpenNoCountableBasis := example_5_3_1_c

private theorem ordinaryReduction {ι : Type*} (V : ι → Set ℝ) :
    ∃ J : Set ι, J.Countable ∧ (⋃ i, interior (V i)) ⊆ ⋃ i ∈ J, V i := by
  have smallUnion := HereditarilyLindelofSpace.isLindelof (⋃ i, interior (V i))
  obtain ⟨J,small,cover⟩ := smallUnion.elim_countable_subcover
    (fun i => interior (V i)) (fun _ => isOpen_interior) Subset.rfl
  exact ⟨J,small,cover.trans (iUnion₂_mono fun _ _ => interior_subset)⟩

theorem problem_5_3_101 : @HereditarilyLindelofSpace ℝ RightHalfOpenTopology := by
  -- The cover is half-open, but the interiors used to reduce it are ordinary real interiors.
  refine @HereditarilyLindelofSpace.mk ℝ RightHalfOpenTopology fun S _ =>
    @isLindelof_of_countable_subcover ℝ RightHalfOpenTopology S ?_
  intro ι U opened covers
  obtain ⟨J,small,reduced⟩ := ordinaryReduction U
  let E := S \ ⋃ i, interior (U i)
  have select (x : E) : ∃ i : ι, ∃ b > x.val, Ico x.val b ⊆ U i := by
    letI : TopologicalSpace ℝ := RightHalfOpenTopology
    obtain ⟨i,member⟩ := mem_iUnion.1 (covers x.property.1)
    exact ⟨i,(rightNeighborhood _ _).1 ((opened i).mem_nhds member)⟩
  choose index b above inside using select
  choose q lower upper using fun x => exists_rat_btwn (above x)
  have ordered (x y : E) (same : q x = q y) : y.val ≤ x.val := by
    by_contra! less
    apply y.property.2
    apply mem_iUnion.2
    refine ⟨index x,mem_interior_iff_mem_nhds.2 ?_⟩
    have below : (q y : ℝ) < b x := by rw [← same]; exact upper x
    exact mem_of_superset (Ioo_mem_nhds less ((lower y).trans below))
      (fun _ member => inside x ⟨member.1.le,member.2⟩)
  have distinct : Function.Injective q := fun x y same =>
    Subtype.ext (le_antisymm (ordered y x same.symm) (ordered x y same))
  letI : Countable E := distinct.countable
  refine ⟨J ∪ range index,small.union (countable_range _),?_⟩
  intro x member
  by_cases regular : x ∈ ⋃ i, interior (U i)
  · obtain ⟨i,selected,hit⟩ := mem_iUnion₂.1 (reduced regular)
    exact mem_iUnion₂.2 ⟨i,.inl selected,hit⟩
  · let y : E := ⟨x,member,regular⟩
    exact mem_iUnion₂.2 ⟨index y,.inr (mem_range_self _),inside y ⟨le_rfl,above y⟩⟩
abbrev RightHalfOpenHereditarilyLindelof := problem_5_3_101

theorem example_5_3_1_d : ¬ @MetrizableSpace ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  letI := problem_5_3_101
  intro metrizable
  exact example_5_3_1_c inferInstance
abbrev RightHalfOpenNotMetrizable := example_5_3_1_d
theorem example_5_3_2 : @T4Space ℝ RightHalfOpenTopology ∧ @LindelofSpace ℝ RightHalfOpenTopology := by
  have hausdorff := problem_4_1_4_c p044_l13.le (inferInstance : T2Space ℝ)
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  letI := problem_5_3_101
  letI := problem_4_3_103 p044_l11
  exact ⟨inferInstance,inferInstance⟩
abbrev RightHalfOpenNormalLindelof := example_5_3_2

theorem cofiniteDense {S : Set X} (large : S.Infinite) : @Dense X .cofinite S := by
  letI : TopologicalSpace X := .cofinite
  rw [dense_iff_closure_eq]
  exact ((Chapter02.example_2_1_9 _).mp isClosed_closure).resolve_right
    (fun finite => large (finite.subset subset_closure))

theorem problem_5_3_3_a (X : Type*) [Uncountable X] : @SeparableSpace X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  let embedding := Infinite.natEmbedding X
  exact ⟨_,countable_range embedding,cofiniteDense (infinite_range_of_injective embedding.injective)⟩
abbrev UncountableCofiniteSeparable := problem_5_3_3_a
theorem problem_5_3_3_b (X : Type*) [Uncountable X] : ¬ @SecondCountableTopology X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  letI := p067_l08 X
  intro second
  let B := countableBasis X
  have small := (countable_countableBasis X).biUnion (fun U basic =>
    (show Uᶜ.Finite from isOpen_of_mem_countableBasis basic
      (nonempty_of_mem_countableBasis basic)).countable)
  have covers : (univ : Set X) ⊆ ⋃ U ∈ B, Uᶜ := by
    intro x _
    obtain ⟨y,different⟩ := exists_ne x
    obtain ⟨U,basic,_,inside⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show y ∈ ({x}ᶜ : Set X) from different) isOpen_compl_singleton
    exact mem_iUnion₂.2 ⟨_,basic,fun member => inside member rfl⟩
  exact not_countable (countable_univ_iff.1 (small.mono covers))
abbrev UncountableCofiniteNoCountableBasis := problem_5_3_3_b
theorem p099_l29 (X : Type*) [Countable X] : {S : Set X | IsClosed[.cofinite] S}.Countable := by
  apply ((countable_range (fun s : Finset X => (s : Set X))).insert univ).mono
  intro S closed
  rcases (example_2_1_9 S).mp closed with whole | finite
  · exact .inl whole
  · exact .inr ⟨finite.toFinset,by simp⟩
abbrev CountablyManyCofiniteClosedSets := p099_l29

theorem problem_5_3_3_c (X : Type*) [Countable X] : @SecondCountableTopology X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  apply isTopologicalBasis_opens.secondCountableTopology
  apply ((countable_range (fun s : Finset X => (s : Set X)ᶜ)).insert ∅).mono
  intro U opened
  rcases (Chapter02.example_2_1_3 U).mp opened with rfl | finite
  · exact .inl rfl
  · exact .inr ⟨finite.toFinset,by simp⟩
abbrev CountableCofiniteSecondCountable := problem_5_3_3_c

section
variable [TopologicalSpace X]

def p099_l32 (X : Type*) [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧ (U.Nonempty → none ∈ U)
  isOpen_univ := ⟨by simp,fun _ => trivial⟩
  isOpen_inter U V first second := ⟨first.1.inter second.1,fun ⟨x,left,right⟩ =>
    ⟨first.2 ⟨x,left⟩,second.2 ⟨x,right⟩⟩⟩
  isOpen_sUnion family opened := by
    refine ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U member => (opened U member).1,?_⟩
    rintro ⟨x,U,member,inside⟩
    exact ⟨U,member,(opened U member).2 ⟨x,inside⟩⟩
abbrev AdjoinDensePoint := p099_l32

theorem problem_5_3_4_a : @Dense (Option X) (AdjoinDensePoint X) {none} ∧
    @SeparableSpace (Option X) (AdjoinDensePoint X) := by
  letI : TopologicalSpace (Option X) := AdjoinDensePoint X
  have dense : Dense ({none} : Set (Option X)) := fun x => mem_closure_iff.2
    fun U opened inside => ⟨none,opened.2 ⟨x,inside⟩,rfl⟩
  exact ⟨dense,⟨_,countable_singleton _,dense⟩⟩
abbrev AdjoinedSingletonDense := @problem_5_3_4_a
theorem problem_5_3_4_b : @IsEmbedding X (Option X) _ (AdjoinDensePoint X) some := by
  letI : TopologicalSpace (Option X) := AdjoinDensePoint X
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U => ?_⟩,fun _ _ equal => Option.some.inj equal⟩
  constructor
  · intro opened
    have recover : some ⁻¹' (insert none (some '' U)) = U := by ext x; simp [Set.mem_image]
    exact ⟨insert none (some '' U),⟨by rw [recover]; exact opened,fun _ => .inl rfl⟩,recover⟩
  · rintro ⟨V,opened,rfl⟩; exact opened.1
abbrev OriginalSpaceEmbedsAfterAdjunction := @problem_5_3_4_b
theorem problem_5_3_4_c [Uncountable X] [DiscreteTopology X] :
    @SeparableSpace (Option X) (AdjoinDensePoint X) ∧
    @IsEmbedding X (Option X) _ (AdjoinDensePoint X) some ∧ ¬ SeparableSpace X :=
  ⟨problem_5_3_4_a.2,problem_5_3_4_b,p095_l44⟩
abbrev SeparabilityNotHereditary := @problem_5_3_4_c

theorem separatedComplementGDelta {F : Set X} (small : IsLindelof Fᶜ)
    (separates : ∀ x ∉ F, SeparatedNhds {x} F) : IsGδ F := by
  choose U V openU openV member contains apart using fun x : ↥(Fᶜ) => separates x x.property
  obtain ⟨J,countable,covered⟩ := small.elim_countable_subcover U openU
    (fun x outside => mem_iUnion.2 ⟨⟨x,outside⟩,member _ rfl⟩)
  have exactIntersection : F = ⋂ i ∈ J, V i := by
    refine Subset.antisymm (subset_iInter₂ fun i _ => contains i) ?_
    intro x inside
    by_contra outside
    obtain ⟨i,selected,hit⟩ := mem_iUnion₂.1 (covered outside)
    exact disjoint_left.1 (apart i) hit (mem_iInter₂.1 inside i selected)
  rw [exactIntersection]
  exact IsGδ.biInter_of_isOpen countable fun i _ => openV i

theorem problem_5_3_105 [RegularSpace X] {G : Set X} (opened : IsOpen G)
    (small : IsLindelof G) : IsGδ Gᶜ := by
  apply separatedComplementGDelta (by simpa)
  intro x outside
  exact SeparatedNhds.of_isCompact_isClosed isCompact_singleton opened.isClosed_compl
    (disjoint_singleton_left.2 outside)
abbrev OpenLindelofComplementGDelta := @problem_5_3_105
def p100_l22 (X : Type*) [TopologicalSpace X] :=
  NormalSpace X ∧ ∀ F : Set X, IsClosed F → IsGδ F
abbrev PerfectlyNormal := p100_l22
theorem problem_5_3_106 (M : Type*) [PseudoMetricSpace M] : PerfectlyNormal M :=
  ⟨inferInstance,fun _ closed => closed.isGδ⟩
abbrev PerfectNormalityOfSemimetricSpaces := problem_5_3_106
theorem problem_5_3_107 [RegularSpace X] [HereditarilyLindelofSpace X] : PerfectlyNormal X := by
  refine ⟨inferInstance,?_⟩
  intro F closed
  simpa only [compl_compl] using
    problem_5_3_105 closed.isOpen_compl (HereditarilyLindelofSpace.isLindelof Fᶜ)
abbrev PerfectNormalityOfHereditarilyLindelofRegularSpaces := @problem_5_3_107
end

end Wilansky.TopologyForAnalysis.Chapter05
