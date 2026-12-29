import Wilansky.TopologyForAnalysis.Appendix.TopologyChanges
import Wilansky.TopologyForAnalysis.Appendix.LocalExamples
import Wilansky.TopologyForAnalysis.Appendix.Products
import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter12.QuotientGroups
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Wilansky.TopologyForAnalysis.Chapter14.OrdinalIntervals
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter04 Chapter05 Chapter07 Chapter08 Chapter12

theorem p359_l42 {ι : Type*} [Countable ι] (spaces : ι → Type*)
    [∀ i, TopologicalSpace (spaces i)] [∀ i, FirstCountableTopology (spaces i)]
    [∀ i, CountablyCompactSpace (spaces i)] : CountablyCompactSpace (∀ i, spaces i) := by
  haveI : SeqCompactSpace (∀ i, spaces i) := theorem_7_4_2
  infer_instance
abbrev CountablyCompactFirstCountableProduct := @p359_l42

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] {projection : G →* H}

theorem p362_l30 [FirstCountableTopology G] (quotient : IsQuotientMap projection) :
    FirstCountableTopology H :=
  p362_l12 quotient.continuous (theorem_12_3_3_a quotient) quotient.surjective
abbrev FirstCountableGroupQuotient := @p362_l30

theorem p377_l33 [SecondCountableTopology G] (quotient : IsQuotientMap projection) :
    SecondCountableTopology H :=
  p377_l13 quotient.continuous (theorem_12_3_3_a quotient) quotient.surjective
abbrev SecondCountableGroupQuotient := @p377_l33

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem p362_l33 [PseudoMetrizableSpace X] : FirstCountableTopology X := inferInstance
abbrev PseudometrizableCountableCharacter := @p362_l33

theorem p372_l16 {inclusion : X → Y} (extendsTests : CEmbedded inclusion)
    (bounded : Pseudocompact Y) : Pseudocompact X := by
  intro test
  obtain ⟨extension,equal⟩ := extendsTests test
  have inside : range test ⊆ range extension := by
    rintro _ ⟨x,rfl⟩
    exact ⟨inclusion x,congrFun equal x⟩
  exact ⟨(bounded extension).1.mono inside,(bounded extension).2.mono inside⟩
abbrev RealEmbeddedPseudocompactInheritance := @p372_l16

theorem p372_l83 : @Pseudocompact ℕ .cofinite ∧
    (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧ ¬ Pseudocompact ℕ := by
  refine ⟨?_,problem_4_1_5,fun bounded => ?_⟩
  · letI : TopologicalSpace ℕ := .cofinite
    haveI := p359_l98.1
    exact problem_7_1_114
  · haveI := problem_8_6_115_b (problem_8_6_116 ℕ) bounded
    exact problem_5_4_13 (X := ℕ) inferInstance
abbrev DiscretizingCofiniteNaturalsLosesPseudocompactness := p372_l83

theorem p372_l08 : Pseudocompact (Beta ℕ) ∧ DenseRange (eta (X := ℕ)) ∧
    ¬ Pseudocompact ↥(range (eta (X := ℕ))) := by
  refine ⟨problem_7_1_114,etaDense,fun bounded => ?_⟩
  let chart := (etaEmbedding (X := ℕ)).toHomeomorph.symm
  exact p372_l83.2.2 (problem_4_2_104 bounded chart.continuous chart.surjective)
abbrev DenseNaturalCopyNotPseudocompact := p372_l08

theorem p372_l72 : Pseudocompact (Beta ℕ) ∧ IsOpen (range (eta (X := ℕ))) ∧
    ¬ Pseudocompact ↥(range (eta (X := ℕ))) := by
  refine ⟨p372_l08.1,?_,p372_l08.2.2⟩
  exact (etaOpen (X := ℕ)).isOpen_range
abbrev OpenNaturalCopyNotPseudocompact := p372_l72

section
open OnePoint Chapter14
local notation "W" => CountableOrdinals
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2

-- Retain only the natural numbers in the last row of βℕ × W⁺.
def trimmedPlank : Set (Beta ℕ × OnePoint W) :=
  {p | p.2 = ∞ → p.1 ∈ range (eta (X := ℕ))}

private theorem trimmedBounded : Pseudocompact trimmedPlank := by
  let e := Prod.map (id : Beta ℕ → Beta ℕ) ((↑) : W → OnePoint W)
  have inside : range e ⊆ trimmedPlank := by
    rintro _ ⟨p,rfl⟩ equal
    exact (OnePoint.coe_ne_infty p.2 equal).elim
  have dense := liftDense inside (show DenseRange e from denseRange_id.prodMap OnePoint.denseRange_coe)
  have regular : Continuous (liftTo inside) :=
    (show Continuous e from continuous_id.prodMap OnePoint.continuous_coe).subtype_mk _
  haveI := problem_14_5_11_a
  haveI : CountablyCompactSpace (Beta ℕ × W) := p359_l13
  intro f
  obtain ⟨⟨b,upper⟩,⟨a,lower⟩⟩ := problem_7_1_114 (X := Beta ℕ × W) (f.comp ⟨_,regular⟩)
  have bounds (p : trimmedPlank) : f p ∈ Icc a b := by
    apply closure_minimal _ (isClosed_Icc.preimage f.continuous) (dense p)
    rintro _ ⟨q,rfl⟩
    exact ⟨lower (mem_range_self q),upper (mem_range_self q)⟩
  exact ⟨⟨b,by rintro _ ⟨p,rfl⟩; exact (bounds p).2⟩,
    ⟨a,by rintro _ ⟨p,rfl⟩; exact (bounds p).1⟩⟩

theorem p372_l70 : T35Space trimmedPlank ∧ Pseudocompact trimmedPlank ∧
    ∃ S : Set trimmedPlank, IsClosed S ∧ CStarEmbedded (Subtype.val : S → trimmedPlank) ∧
      ¬ Pseudocompact S := by
  let S := {p : trimmedPlank | p.val.2 = ∞}
  let row (n : ℕ) : S := ⟨⟨(eta n,∞),fun _ => mem_range_self n⟩,rfl⟩
  let proj : S → ↥(range (eta (X := ℕ))) := fun p => ⟨p.val.val.1,p.val.property p.property⟩
  have regular : Continuous proj :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have onto : Function.Surjective proj := by
    rintro ⟨_,⟨n,rfl⟩⟩
    exact ⟨row n,rfl⟩
  have closed : IsClosed S :=
    (isClosed_singleton (x := (∞ : OnePoint W))).preimage
      (show Continuous (fun p : trimmedPlank => p.val.2) from continuous_subtype_val.snd)
  refine ⟨inferInstance,trimmedBounded,S,closed,?_,
    fun bounded => p372_l08.2.2 (problem_4_2_104 bounded regular onto)⟩
  intro f bounded
  let g : C(ℕ,ℝ) := ⟨f ∘ row,continuous_of_discreteTopology⟩
  have sub : range g ⊆ range f := range_comp_subset_range row f
  obtain ⟨G,agrees⟩ := example_8_5_2_b g ⟨bounded.1.mono sub,bounded.2.mono sub⟩
  refine ⟨⟨fun p => G p.val.1,G.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩,?_⟩
  funext p
  obtain ⟨n,same⟩ := p.val.property p.property
  have eq : row n = p := Subtype.ext (Subtype.ext (Prod.ext same (Eq.symm p.property)))
  rw [← eq]
  exact congrFun agrees n
abbrev ClosedBoundedRealExtensionSubspaceNeedNotBePseudocompact := p372_l70
end

theorem p379_l13 [PseudoMetrizableSpace X]
    (chainCondition : ∀ (S : Set X) (U : X → Set X), S.PairwiseDisjoint U →
      (∀ x ∈ S, IsOpen (U x)) → (∀ x ∈ S, (U x).Nonempty) → S.Countable) :
    SeparableSpace X := by
  letI := pseudoMetrizableSpacePseudoMetric X
  have approximate (radius : ℝ) (positive : 0 < radius) :
      ∃ S : Set X, S.Countable ∧ ∀ x : X, ∃ y ∈ S, dist y x < radius := by
    let balls := fun x : X => Metric.ball x (radius / 2)
    obtain ⟨centers,disjoint,maximal⟩ := zorn_subset
      {S : Set X | S.PairwiseDisjoint balls} (fun family valid chain =>
        ⟨⋃₀ family,(pairwiseDisjoint_sUnion chain.directedOn).mpr valid,
          fun _ => subset_sUnion_of_mem⟩)
    refine ⟨centers,chainCondition centers balls disjoint (fun _ _ => Metric.isOpen_ball)
      (fun x _ => ⟨x,Metric.mem_ball_self (half_pos positive)⟩),fun x => ?_⟩
    by_contra! far
    have larger : (insert x centers).PairwiseDisjoint balls := by
      refine pairwiseDisjoint_insert.mpr ⟨disjoint,fun y member _ => disjoint_left.mpr ?_⟩
      intro z nearX nearY
      have first : dist z x < radius / 2 := nearX
      have second : dist y z < radius / 2 := by rw [dist_comm]; exact nearY
      linarith [dist_triangle y z x,far y member]
    have chosen : x ∈ centers := maximal larger (subset_insert _ _) (mem_insert _ _)
    exact positive.not_ge (by simpa using far x chosen)
  choose sample few approximates using
    fun n : ℕ => approximate (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨⟨⋃ n, sample n,countable_iUnion few,Metric.dense_iff.mpr ?_⟩⟩
  intro x radius positive
  obtain ⟨n,small⟩ := exists_nat_one_div_lt positive
  obtain ⟨y,inside,near⟩ := approximates n x
  exact ⟨y,near.trans small,mem_iUnion.mpr ⟨n,inside⟩⟩
abbrev PseudometrizableCountableChainConditionGivesSeparability := @p379_l13

theorem p379_l14 : ∃ topology : TopologicalSpace ℝ,
    (∀ S : Set ℝ, @IsClosed ℝ topology S → @IsDiscrete ℝ topology S → S.Countable) ∧
    ¬ @SeparableSpace ℝ topology :=
  ⟨Chapter06.refinedReal,fun _ _ discrete => p387_l33 discrete,p379_l92.2.2.2.2⟩
abbrev CountableClosedDiscreteSubsetsDoNotForceSeparability := p379_l14

theorem p380_l74 : @IsTopologicalAddGroup ℝ ⊤ _ ∧
    @ContinuousSMul ℝ ℝ _ _ ⊤ ∧ ¬ @T0Space ℝ ⊤ := by
  have vector := problem_12_4_2 (E := ℝ)
  exact ⟨vector.1,vector.2,example_4_1_1 ℝ⟩
abbrev IndiscreteRealVectorGroupNotKolmogorov := p380_l74

end Wilansky.TopologyForAnalysis.Appendix
