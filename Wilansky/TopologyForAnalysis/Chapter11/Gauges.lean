import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace
open scoped Uniformity SetRel NNReal
variable {X : Type*}

def equation_11_5_1 (cost : X → X → ℝ≥0) (x y : X) : ℝ≥0 :=
  ⨅ steps : List X, (List.zipWith cost (x :: steps) (steps ++ [y])).sum
abbrev ChainDistance := @equation_11_5_1 -- 248:6-17
theorem lemma_11_5_1 (cost : X → X → ℝ≥0) (x y z : X) :
    ChainDistance cost x z ≤ ChainDistance cost x y + ChainDistance cost y z := by
  unfold ChainDistance equation_11_5_1
  apply NNReal.le_iInf_add_iInf
  intro first last
  apply (ciInf_le (OrderBot.bddBelow _) (first ++ y :: last)).trans
  apply le_of_eq
  rw [← List.sum_append,← List.zipWith_append,List.cons_append,← @List.singleton_append _ y,
    List.append_assoc,List.append_assoc,List.append_assoc]
  simp
abbrev ChainTriangle := @lemma_11_5_1 -- 248:18-36 NNReal.le_iInf_add_iInf
theorem p249_l52 (cost : X → X → ℝ≥0) (zero : ∀ x, cost x x = 0)
    (symmetric : ∀ x y, cost x y = cost y x) :
    ∃ d : PseudoMetricSpace X, ∀ x y, @dist X d.toDist x y = ChainDistance cost x y :=
  ⟨PseudoMetricSpace.ofPreNNDist cost zero symmetric,PseudoMetricSpace.dist_ofPreNNDist cost zero symmetric⟩
abbrev SymmetricChainSemimetric := @p249_l52 -- 249:52-55 PseudoMetricSpace.ofPreNNDist
theorem equation_11_5_7 (cost : X → X → ℝ≥0) (zero : ∀ x, cost x x = 0)
    (symmetric : ∀ x y, cost x y = cost y x)
    (triple : ∀ a b c d, cost a d ≤ 2 * max (cost a b) (max (cost b c) (cost c d))) (x y : X) :
    (ChainDistance cost x y : ℝ) ≤ cost x y ∧ (cost x y : ℝ) ≤ 2 * ChainDistance cost x y :=
  ⟨PseudoMetricSpace.dist_ofPreNNDist_le cost zero symmetric x y,
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist cost zero symmetric triple x y⟩
abbrev ChainCostComparison := @equation_11_5_7 -- 249:56-250:8 PseudoMetricSpace.le_two_mul_dist_ofPreNNDist
theorem equation_11_5_4 (cost : X → X → ℝ≥0) (zero : ∀ x, cost x x = 0)
    (symmetric : ∀ x y, cost x y = cost y x)
    (triple : ∀ a b c d, cost a d ≤ 2 * max (cost a b) (max (cost b c) (cost c d)))
    (x y : X) (steps : List X) :
    (cost x y : ℝ) ≤ 2 * ((List.zipWith cost (x :: steps) (steps ++ [y])).sum : ℝ≥0) := by
  apply (equation_11_5_7 cost zero symmetric triple x y).2.trans
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
    (ciInf_le (OrderBot.bddBelow _) steps)) zero_le_two
abbrev FiniteChainCostBound := @equation_11_5_4 -- 249:14-51

theorem p250_l43 [t : TopologicalSpace X] :
    CompletelyRegularSpace X ↔ ∃ u : UniformSpace X, u.toTopologicalSpace = t :=
  ⟨fun _ => theorem_11_4_5,fun ⟨u,equal⟩ => equal ▸ @UniformSpace.toCompletelyRegularSpace X u⟩
abbrev UniformizabilityCriterion := @p250_l43 -- 250:40-44 UniformSpace.toCompletelyRegularSpace
theorem p239_l44 [t : TopologicalSpace X] :
    T35Space X ↔ ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @T0Space X u.toTopologicalSpace := by
  constructor
  · intro tych
    obtain ⟨u,same⟩ := theorem_11_4_5 (X := X)
    exact ⟨u,same,same.symm ▸ (inferInstance : T0Space X)⟩
  · rintro ⟨u,same,separated⟩
    haveI : CompletelyRegularSpace X := p250_l43.mpr ⟨u,same⟩
    haveI : T0Space X := same ▸ separated
    infer_instance
abbrev SeparatedUniformizabilityCriterion := @p239_l44 -- 239:44-46
variable [u : UniformSpace X]
theorem theorem_11_5_2 : CompletelyRegularSpace X := inferInstance
abbrev UniformSpacesCompletelyRegular := @theorem_11_5_2 -- 250:23-39 =UniformSpace.toCompletelyRegularSpace
abbrev p247_l37 (u : UniformSpace X) := IsCountablyGenerated (𝓤[u])
abbrev CountableUniformBase := @p247_l37 -- 247:32-39 =Filter.IsCountablyGenerated
theorem theorem_11_5_1 [IsCountablyGenerated (𝓤 X)] : SemimetrizableUniformity u :=
  UniformSpace.metrizable_uniformity X
abbrev CountableUniformitySemimetrizable := @theorem_11_5_1 -- 248:37-250:16 =UniformSpace.metrizable_uniformity
theorem p247_l43 (v : UniformSpace X) : SemimetrizableUniformity v ↔ CountableUniformBase v := by
  constructor
  · rintro ⟨d,rfl⟩
    letI := d
    exact inferInstanceAs (IsCountablyGenerated (𝓤 X))
  · intro countable
    exact @theorem_11_5_1 X v countable
abbrev CountableBasisExactlySemimetrizable := @p247_l43 -- 247:42-46
theorem p239_l45 [T0Space X] : (∃ d : MetricSpace X, d.toUniformSpace = u) ↔
    CountableUniformBase u := by
  constructor
  · rintro ⟨d,same⟩
    exact (p247_l43 u).mp ⟨d.toPseudoMetricSpace,same⟩
  · intro countable
    haveI : IsCountablyGenerated (𝓤 X) := countable
    exact ⟨UniformSpace.metricSpace X,rfl⟩
abbrev SeparatedUniformMetrizationCriterion := @p239_l45 -- 239:44-46 UniformSpace.metricSpace
theorem p247_l42 [SecondCountableTopology X] : PseudoMetrizableSpace X :=
  Chapter10.theorem_10_1_1
abbrev SecondCountableUniformTopologySemimetrizable := @p247_l42 -- 247:40-43
theorem p247_l46_a (metric : SemimetrizableUniformity u) : PseudoMetrizableSpace X := by
  haveI : IsCountablyGenerated (𝓤 X) := (p247_l43 _).mp metric
  letI := UniformSpace.pseudoMetricSpace X
  infer_instance
abbrev SemimetricUniformityGivesSemimetricTopology := @p247_l46_a -- 247:46 UniformSpace.pseudoMetricSpace
theorem p247_l46_b [PseudoMetrizableSpace X] : FirstCountableTopology X := by
  letI := pseudoMetrizableSpacePseudoMetric X
  infer_instance
abbrev SemimetricTopologyFirstCountable := @p247_l46_b -- 247:46 TopologicalSpace.pseudoMetrizableSpacePseudoMetric

private theorem countableReduction {U : SetRel X X} (member : U ∈ 𝓤 X) :
    ∃ v : UniformSpace X, u ≤ v ∧ U ∈ 𝓤[v] ∧ CountableUniformBase v := by
  classical
  let index := {V : SetRel X X // V ∈ 𝓤 X ∧ V.IsSymm}
  have refineStep (V : index) : ∃ W : index, W.val ○ W.val ⊆ V.val := by
    obtain ⟨W,known,symmetric,small⟩ := comp_symm_of_uniformity V.property.1
    exact ⟨⟨W,known,⟨fun _ _ => symmetric⟩⟩,small⟩
  choose nextLevel square using refineStep
  obtain ⟨V,known,symmetric,inside⟩ := symm_of_uniformity member
  let levels (n : ℕ) : index := nextLevel^[n] ⟨V,known,symmetric⟩
  let sets (n : ℕ) := (levels n).val
  have shrinks (n : ℕ) : sets (n+1) ○ sets (n+1) ⊆ sets n := by
    unfold sets levels
    rw [Function.iterate_succ_apply']
    exact square _
  have nested : Antitone sets := antitone_nat_of_succ_le fun n pair hit =>
    shrinks n ⟨pair.2,hit,refl_mem_uniformity (levels (n+1)).property.1⟩
  let base : FilterBasis (X × X) :=
    { sets := range sets
      nonempty := ⟨sets 0,mem_range_self _⟩
      inter_sets := by
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact ⟨sets (max i j),mem_range_self _,subset_inter (nested (le_max_left _ _))
          (nested (le_max_right _ _))⟩ }
  let v := UniformSpace.ofCore (UniformSpace.Core.mkOfBasis base
    (by rintro _ ⟨n,rfl⟩ x; exact refl_mem_uniformity (levels n).property.1)
    (by
      rintro _ ⟨n,rfl⟩
      haveI : (sets n).IsSymm := (levels n).property.2
      exact ⟨sets n,mem_range_self _,fun _ hit => SetRel.symm _ hit⟩)
    (by rintro _ ⟨n,rfl⟩; exact ⟨sets (n+1),mem_range_self _,shrinks n⟩))
  have basis : (𝓤[v]).HasBasis (fun _ : ℕ => True) sets := by
    constructor
    intro W
    change W ∈ base.filter ↔ _
    rw [base.hasBasis.mem_iff]
    exact ⟨fun ⟨_,⟨n,rfl⟩,small⟩ => ⟨n,trivial,small⟩,
      fun ⟨n,_,small⟩ => ⟨sets n,mem_range_self _,small⟩⟩
  refine ⟨v,?_,basis.mem_iff.mpr ⟨0,trivial,inside⟩,basis.isCountablyGenerated⟩
  show 𝓤 X ≤ 𝓤[v]
  exact basis.ge_iff.mpr fun n _ => (levels n).property.1

theorem lemma_11_5_2 {U : SetRel X X} (member : U ∈ 𝓤 X) :
    ∃ d : PseudoMetricSpace X, u ≤ d.toUniformSpace ∧ U ∈ 𝓤[d.toUniformSpace] := by
  obtain ⟨v,coarse,contains,countable⟩ := countableReduction member
  obtain ⟨d,rfl⟩ := (p247_l43 v).mpr countable
  exact ⟨d,coarse,contains⟩
abbrev EachEntourageFromOneSemimetric := @lemma_11_5_2 -- 250:45-59
theorem lemma_11_5_3 [T0Space X] {x y : X} (different : x ≠ y) :
    ∃ d : PseudoMetricSpace X, u ≤ d.toUniformSpace ∧ @dist X d.toDist x y ≠ 0 := by
  by_contra! collapsed
  apply different
  apply eq_of_uniformity
  intro U member
  obtain ⟨d,coarse,contains⟩ := lemma_11_5_2 member
  obtain ⟨ε,positive,small⟩ := (@example_11_1_1 X d).mem_iff.mp contains
  exact small (show @dist X d.toDist x y < ε by rw [collapsed d coarse]; exact positive)
abbrev CoarserSemimetricDetectsPair := @lemma_11_5_3 -- 250:60-251:7 eq_of_uniformity

abbrev Gauge (u : UniformSpace X) := {d : PseudoMetricSpace X // u ≤ d.toUniformSpace}
private theorem gaugeSupremum : u = ⨅ d : Gauge u, d.val.toUniformSpace := by
  apply le_antisymm (le_iInf fun d => d.property)
  show 𝓤[⨅ d : Gauge u, d.val.toUniformSpace] ≤ 𝓤 X
  rw [iInf_uniformity]
  intro U member
  obtain ⟨d,coarse,contains⟩ := lemma_11_5_2 member
  exact mem_iInf_of_mem (⟨d,coarse⟩ : Gauge u) contains

theorem problem_11_5_202 :
    UniformSubbase {U | ∃ d : Gauge u, ∃ r : ℝ, 0 < r ∧ U = @DistanceStrip X d.val r} := by
  constructor
  · rintro _ ⟨d,r,positive,rfl⟩
    exact UniformSpace.le_def.mp d.property ((@example_11_1_1 X d.val).mem_of_mem positive)
  intro U member
  obtain ⟨d,coarse,contains⟩ := lemma_11_5_2 member
  obtain ⟨r,positive,small⟩ := (@example_11_1_1 X d).mem_iff.mp contains
  refine ⟨{@DistanceStrip X d r},singleton_subset_iff.mpr ⟨⟨d,coarse⟩,r,positive,rfl⟩,
    finite_singleton _,?_⟩
  rwa [sInter_singleton]
abbrev SemimetricSubbaseRepresentation := @problem_11_5_202 -- 256:6-11

def GaugeCopy (d : Gauge u) := X
instance gaugeSpace (d : Gauge u) : PseudoMetricSpace (GaugeCopy d) := d.val
def gaugeDiagonal (x : X) : ∀ d : Gauge u, GaugeCopy d := fun _ => x
theorem theorem_11_5_3 : IsUniformEmbedding (gaugeDiagonal (X := X)) := by
  refine ⟨isUniformInducing_iff_uniformSpace.mpr ?_,?_⟩
  · rw [Pi.uniformSpace_eq,UniformSpace.comap_iInf]
    simp only [← UniformSpace.comap_comap]
    change (⨅ d : Gauge u, UniformSpace.comap (id : X → X) d.val.toUniformSpace) = u
    simp only [uniformSpace_comap_id,id_eq]
    exact gaugeSupremum.symm
  · obtain ⟨d,coarse,_⟩ := lemma_11_5_2 (X := X) univ_mem
    exact fun _ _ equal => congrFun equal (⟨d,coarse⟩ : Gauge u)
abbrev SemimetricProductEmbedding := @theorem_11_5_3 -- 251:8-39 Pi.uniformSpace_eq
def metricCoordinates (x : X) (d : Gauge u) : SeparationQuotient (GaugeCopy d) :=
  SeparationQuotient.mk (gaugeDiagonal x d)
theorem p252_l33 (z : ∀ d : Gauge u, GaugeCopy d) (d : Gauge u) :
    (fun i => SeparationQuotient.mk (z i)) d = SeparationQuotient.mk (z d) := rfl
abbrev CoordinateQuotientCommutes := @p252_l33 -- 252:19-37 SeparationQuotient.mk
theorem p252_l38 : UniformContinuous (fun z : ∀ d : Gauge u, GaugeCopy d =>
    fun d => SeparationQuotient.mk (z d)) :=
  uniformContinuous_pi.mpr fun d =>
    SeparationQuotient.isUniformInducing_mk.uniformContinuous.comp (Pi.uniformContinuous_proj _ d)
abbrev CoordinateQuotientUniform := @p252_l38 -- 252:38-42 SeparationQuotient.isUniformInducing_mk
theorem theorem_11_5_5 [T0Space X] : IsUniformEmbedding (metricCoordinates (X := X)) := by
  apply isUniformEmbedding_iff_isUniformInducing.mpr
  apply isUniformInducing_iff_uniformSpace.mpr
  refine Eq.trans ?_ (theorem_11_5_3 (X := X)).toIsUniformInducing.comap_uniformSpace
  simp only [Pi.uniformSpace_eq,UniformSpace.comap_iInf,← UniformSpace.comap_comap]
  apply iInf_congr
  intro d
  change UniformSpace.comap (SeparationQuotient.mk ∘ (fun x : X => gaugeDiagonal x d)) _ = _
  rw [UniformSpace.comap_comap,SeparationQuotient.isUniformInducing_mk.comap_uniformSpace]
abbrev MetricProductEmbedding := @theorem_11_5_5 -- 252:10-253:15 SeparationQuotient.isUniformInducing_mk
theorem equation_11_5_8 [T0Space X] {V : SetRel X X} (member : V ∈ 𝓤 X) :
    ∃ U ∈ 𝓤 (∀ d : Gauge u, SeparationQuotient (GaugeCopy d)),
      ∀ x y : X, (metricCoordinates x,metricCoordinates y) ∈ U → (x,y) ∈ V := by
  rw [← theorem_11_5_5.comap_uniformity] at member
  obtain ⟨U,known,inside⟩ := mem_comap.mp member
  exact ⟨U,known,fun _ _ hit => inside hit⟩
abbrev ProductControlsOriginalEntourages := @equation_11_5_8 -- 252:50-253:15 Filter.mem_comap

end Wilansky.TopologyForAnalysis.Chapter11
