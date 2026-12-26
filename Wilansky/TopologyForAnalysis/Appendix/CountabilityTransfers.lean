import Wilansky.TopologyForAnalysis.Appendix.TopologyChanges
import Wilansky.TopologyForAnalysis.Appendix.LocalExamples
import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter12.QuotientGroups
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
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
