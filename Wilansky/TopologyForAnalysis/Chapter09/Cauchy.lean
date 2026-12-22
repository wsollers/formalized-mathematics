import Wilansky.TopologyForAnalysis.Chapter03.Filters
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.ULift

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter03
universe v

theorem p187_l10 {terms : ℕ → ℝ} (absolute : Summable fun n => |terms n|) :
    Summable terms := absolute.of_abs
abbrev AbsoluteSummabilityImpliesSummability := @p187_l10

variable {X : Type*} [PseudoMetricSpace X] {family other : Set (Set X)}

def p187_l16 (_base : IsFilterBase family) :=
  ∀ ε : ℝ, 0 < ε → ∃ member ∈ family, Metric.ediam member ≤ ENNReal.ofReal ε
abbrev CauchyBase {X : Type*} [PseudoMetricSpace X] {family : Set (Set X)}
    (base : IsFilterBase family) := p187_l16 base

theorem problem_9_1_1_generated (base : IsFilterBase family) :
    CauchyBase base ↔ Cauchy (BaseFilter base) := by
  rw [Metric.cauchy_iff]
  constructor
  · intro small
    refine ⟨baseProper base, fun ε positive => ?_⟩
    obtain ⟨member, belongs, bound⟩ := small _ (half_pos positive)
    refine ⟨member, ⟨member, belongs, Subset.rfl⟩, fun x first y second => ?_⟩
    have close := (Metric.ediam_le_iff.mp bound) x first y second
    rw [edist_dist] at close
    exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (half_pos positive).le).mp close)
      (half_lt_self positive)
  · rintro ⟨_, small⟩ ε positive
    obtain ⟨_, ⟨member, belongs, inside⟩, close⟩ := small ε positive
    exact ⟨member, belongs, Metric.ediam_le_of_forall_dist_le fun x first y second =>
      (close x (inside first) y (inside second)).le⟩
abbrev GeneratedFilterCauchyCriterion := @problem_9_1_1_generated

theorem problem_9_1_1 (base : IsFilterBase family) (second : IsFilterBase other)
    (equal : BaseFilter base = BaseFilter second) :
    CauchyBase base ↔ CauchyBase second := by
  rw [problem_9_1_1_generated, problem_9_1_1_generated, equal]
abbrev SameFilterSameCauchyProperty := @problem_9_1_1

theorem theorem_9_1_1 (base : IsFilterBase family) {x : X} (limit : BaseLimit base x) :
    CauchyBase base :=
  (problem_9_1_1_generated base).mpr (cauchy_nhds.mono' (baseProper base) limit)
abbrev ConvergentBaseIsCauchy := @theorem_9_1_1

theorem p187_l23 (x : X) {ε : ℝ} (positive : 0 < ε) :
    Metric.ball x (ε / 2) ∈ 𝓝 x ∧ Metric.ediam (Metric.ball x (ε / 2)) ≤ ENNReal.ofReal ε := by
  refine ⟨Metric.ball_mem_nhds _ (half_pos positive), Metric.ediam_le_of_forall_dist_le ?_⟩
  intro y first z second
  rw [Metric.mem_ball] at first second
  linarith [dist_triangle_right y z x]
abbrev HalfRadiusDiameterBound := @p187_l23

variable {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]

def p188_l27 (net : D → X) :=
  ∀ ε : ℝ, 0 < ε → ∃ start, ∀ i ≥ start, ∀ j ≥ start, dist (net i) (net j) ≤ ε
abbrev CauchyNet := @p188_l27
abbrev equation_9_1_1 (terms : ℕ → X) := p188_l27 terms
abbrev SequenceCauchyTest := @equation_9_1_1

theorem theorem_9_1_2 (net : D → X) :
    p188_l27 net ↔ Cauchy (map net atTop) := by
  rw [Metric.cauchy_iff]
  constructor
  · intro small
    refine ⟨inferInstance, fun ε positive => ?_⟩
    obtain ⟨start, close⟩ := small _ (half_pos positive)
    refine ⟨net '' Ici start, image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨i, later, rfl⟩ _ ⟨j, later', rfl⟩
    exact (close i later j later').trans_lt (half_lt_self positive)
  · rintro ⟨_, small⟩ ε positive
    obtain ⟨member, belongs, close⟩ := small ε positive
    obtain ⟨start, tail⟩ := eventually_atTop.mp (show ∀ᶠ i in atTop, net i ∈ member from belongs)
    exact ⟨start, fun i later j later' => (close _ (tail i later) _ (tail j later')).le⟩
abbrev CauchyNetFilterCriterion := @theorem_9_1_2

def p188_l48 (X : Type*) [PseudoMetricSpace X] :=
  ∀ {family : Set (Set X)} (base : IsFilterBase family), CauchyBase base → ∃ x, BaseLimit base x
abbrev FilterbaseCompleteness := p188_l48

theorem p188_l49 : FilterbaseCompleteness X ↔ CompleteSpace X := by
  constructor
  · intro allBases
    constructor
    intro F small
    letI := small.1
    have equal := originalBase F
    obtain ⟨x, limit⟩ := allBases (p052_l50 F) ((problem_9_1_1_generated _).mpr
      (by rwa [equal]))
    exact ⟨x, equal ▸ (show BaseFilter (p052_l50 F) ≤ 𝓝 x from limit)⟩
  · intro complete _ base small
    exact complete.complete ((problem_9_1_1_generated base).mp small)
abbrev FilterbaseCompletenessCriterion := @p188_l49

theorem theorem_9_1_3_sequences : CompleteSpace X ↔
    ∀ terms : ℕ → X, equation_9_1_1 terms → ∃ x, Tendsto terms atTop (𝓝 x) := by
  constructor
  · exact fun complete terms small => complete.complete ((theorem_9_1_2 terms).mp small)
  · exact fun limits => Metric.complete_of_cauchySeq_tendsto fun terms small =>
      limits terms ((theorem_9_1_2 terms).mpr small)
abbrev SequentialCompletenessCriterion := @theorem_9_1_3_sequences

theorem theorem_9_1_3_nets : CompleteSpace X ↔
    ∀ (D : Type v) [Preorder D] [Nonempty D] [IsDirectedOrder D] (net : D → X),
      p188_l27 net → ∃ x, Tendsto net atTop (𝓝 x) := by
  constructor
  · exact fun complete _ _ _ _ net small => complete.complete ((theorem_9_1_2 net).mp small)
  · intro limits
    apply theorem_9_1_3_sequences.mpr
    intro terms small
    let lifted (n : ULift.{v} ℕ) := terms n.down
    have cauchy : p188_l27 lifted := by
      intro ε positive
      obtain ⟨start, close⟩ := small ε positive
      exact ⟨ULift.up start, fun i later j later' => close i.down later j.down later'⟩
    obtain ⟨x, limit⟩ := limits _ lifted cauchy
    have cofinal : Tendsto (ULift.up : ℕ → ULift.{v} ℕ) atTop atTop :=
      tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨n.down, fun _ later => later⟩
    exact ⟨x, limit.comp cofinal⟩
abbrev NetCompletenessCriterion := @theorem_9_1_3_nets

theorem lemma_9_1_1 (base : IsFilterBase family) (small : CauchyBase base) {x : X}
    (cluster : ClusterPt x (BaseFilter base)) : BaseLimit base x :=
  le_nhds_of_cauchy_adhp ((problem_9_1_1_generated base).mp small) cluster
abbrev CauchyBaseConvergesToCluster := @lemma_9_1_1

theorem theorem_9_1_4 : CompactSpace X ↔ TotallyBounded (univ : Set X) ∧ CompleteSpace X := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    completeSpace_iff_isComplete_univ]
abbrev CompactnessByCompletenessAndTotalBoundedness := @theorem_9_1_4

theorem p190_l16 {Y : Type*} [PseudoMetricSpace Y] (change : X ≃ₜ Y) :
    (TotallyBounded (univ : Set X) ∧ CompleteSpace X) ↔
    (TotallyBounded (univ : Set Y) ∧ CompleteSpace Y) := by
  rw [← theorem_9_1_4, ← theorem_9_1_4]
  exact ⟨fun _ => change.symm.isClosedEmbedding.compactSpace,
    fun _ => change.isClosedEmbedding.compactSpace⟩
abbrev JointPropertyIsTopological := @p190_l16

abbrev p190_l21 (S : Set X) := CompleteSpace S
abbrev CompleteSubspace := @p190_l21

theorem lemma_9_1_2 (base : IsFilterBase family) (small : CauchyBase base)
    {S : Set X} (member : S ∈ family) (complete : IsComplete S) :
    ∃ x ∈ S, BaseLimit base x :=
  complete _ ((problem_9_1_1_generated base).mp small)
    (le_principal_iff.mpr ⟨S, member, Subset.rfl⟩)
abbrev CompleteMemberGivesLimit := @lemma_9_1_2

theorem lemma_9_1_3 (base : IsFilterBase family) (small : CauchyBase base)
    {S : Set X} (member : S ∈ family) (compact : IsCompact S) :
    ∃ x ∈ S, BaseLimit base x := lemma_9_1_2 base small member compact.isComplete
abbrev CompactMemberGivesLimit := @lemma_9_1_3

theorem problem_9_1_2 {F G : Filter X} [G.NeBot] (small : Cauchy F) (finer : G ≤ F)
    {x : X} (limit : G ≤ 𝓝 x) : F ≤ 𝓝 x :=
  le_nhds_of_cauchy_adhp small (neBot_of_le (le_inf limit finer))
abbrev CauchyFilterInheritsRefinementLimit := @problem_9_1_2

theorem problem_9_1_3 {terms : ℕ → X} (small : CauchySeq terms)
    {selection : ℕ → ℕ} (increasing : StrictMono selection)
    {x : X} (limit : Tendsto (terms ∘ selection) atTop (𝓝 x)) : Tendsto terms atTop (𝓝 x) :=
  tendsto_nhds_of_cauchySeq_of_subseq small increasing.tendsto_atTop limit
abbrev CauchySubsequenceLimit := @problem_9_1_3

theorem problem_9_1_4 {net : D → X} (small : p188_l27 net)
    {x : X} (cluster : MapClusterPt x atTop net) : Tendsto net atTop (𝓝 x) :=
  le_nhds_of_cauchy_adhp ((theorem_9_1_2 net).mp small) cluster
abbrev CauchyNetClusterLimit := @problem_9_1_4

end Wilansky.TopologyForAnalysis.Chapter09
