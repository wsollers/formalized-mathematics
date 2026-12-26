import Wilansky.TopologyForAnalysis.Chapter09.Completion
import Wilansky.TopologyForAnalysis.Chapter06.SeparatedQuotients

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology UniformSpace Chapter02
universe u
variable {X : Type*} [PseudoMetricSpace X]

theorem lemma_9_2_1 {S : Set X} (dense : Dense S)
    (limits : ∀ terms : ℕ → X, (∀ n, terms n ∈ S) → CauchySeq terms →
      ∃ x, Tendsto terms atTop (𝓝 x)) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro terms small
  choose approximation inside near using fun n =>
    Metric.mem_closure_iff.mp (dense (terms n)) _ (reciprocalPositive n)
  have vanishes : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cauchy : CauchySeq approximation := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    have third : 0 < ε/3 := by positivity
    obtain ⟨i, late⟩ := eventually_atTop.mp (vanishes.eventually (gt_mem_nhds third))
    obtain ⟨j, close⟩ := Metric.cauchySeq_iff.mp small _ third
    refine ⟨max i j, fun a first b second => ?_⟩
    have boundA : dist (terms a) (approximation a) < ε/3 := (near a).trans
      (late a ((le_max_left ..).trans first))
    have boundB : dist (terms b) (approximation b) < ε/3 := (near b).trans
      (late b ((le_max_left ..).trans second))
    linarith [close a ((le_max_right ..).trans first) b ((le_max_right ..).trans second),
      dist_triangle_left (approximation a) (approximation b) (terms a),
      dist_triangle (terms a) (terms b) (approximation b)]
  obtain ⟨x, limit⟩ := limits approximation inside cauchy
  exact ⟨x, limit.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    vanishes (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (near n).le))⟩
abbrev DenseSubspaceSequenceTest := @lemma_9_2_1

def p196_l35 (X : Type*) [PseudoMetricSpace X] := {terms : ℕ → X // CauchySeq terms}
abbrev CauchyWords := p196_l35

def wordTerms (word : CauchyWords X) : ℕ → X := Subtype.val word

theorem wordConverges (word : CauchyWords X) :
    ∃ point : Completion X, Tendsto (((↑) : X → Completion X) ∘ wordTerms word) atTop (𝓝 point) :=
  cauchySeq_tendsto_of_complete
    (Completion.coe_isometry.uniformContinuous.comp_cauchySeq (Subtype.property word))

def anchor (word : CauchyWords X) := (wordConverges word).choose

theorem anchorLimit (word : CauchyWords X) :
    Tendsto (((↑) : X → Completion X) ∘ wordTerms word) atTop (𝓝 (anchor word)) :=
  (wordConverges word).choose_spec

instance wordSpace : PseudoMetricSpace (CauchyWords X) :=
  PseudoMetricSpace.induced anchor inferInstance

theorem p196_l43 (left right : CauchyWords X) :
    Tendsto (fun n => dist (wordTerms left n) (wordTerms right n)) atTop (𝓝 (dist left right)) := by
  change Tendsto _ atTop (𝓝 (dist (anchor left) (anchor right)))
  exact ((anchorLimit left).dist (anchorLimit right)).congr fun n =>
    Completion.dist_eq (wordTerms left n) (wordTerms right n)
abbrev SequenceDistanceIsLimitOfDistances := @p196_l43

theorem p196_l39 (left right : CauchyWords X) :
    CauchySeq (fun n => dist (wordTerms left n) (wordTerms right n)) :=
  (p196_l43 left right).cauchySeq
abbrev PairedDistancesCauchy := @p196_l39

theorem p196_l46 : IsSemimetric (dist : CauchyWords X → CauchyWords X → ℝ) := distSemimetric
abbrev LimitDistanceSemimetricLaw := @p196_l46

def p196_l52 (x : X) : CauchyWords X :=
  (⟨fun _ => x, cauchySeq_const x⟩ : {terms : ℕ → X // CauchySeq terms})
abbrev ConstantWord := @p196_l52

theorem p196_l54 : IsometryInto (p196_l52 : X → CauchyWords X) := by
  refine ⟨fun x y equal => congrArg (fun word => wordTerms word 0) equal,
    isometry_iff_dist_eq.mpr fun x y => ?_⟩
  exact tendsto_nhds_unique (p196_l43 (p196_l52 x) (p196_l52 y)) tendsto_const_nhds
abbrev ConstantWordsIsometricCopy := @p196_l54

theorem p196_l26 {terms : ℕ → X} (small : CauchySeq terms) (a : X) :
    CauchySeq (fun n => dist a (terms n)) ∧
      ∃ r : ℝ, Tendsto (fun n => dist a (terms n)) atTop (𝓝 r) := by
  let word : CauchyWords X := ⟨terms, small⟩
  exact ⟨p196_l39 (p196_l52 a) word, _, p196_l43 (p196_l52 a) word⟩
abbrev DistancesToFixedPointConverge := @p196_l26

theorem lemma_9_2_2 {terms : ℕ → X} (small : CauchySeq terms) :
    ∃ limits : ℕ → ℝ, (∀ k, Tendsto (fun n => dist (terms k) (terms n)) atTop (𝓝 (limits k))) ∧
      Tendsto limits atTop (𝓝 0) := by
  let word : CauchyWords X := ⟨terms, small⟩
  refine ⟨fun k => dist (p196_l52 (terms k)) word, fun k => p196_l43 _ _, ?_⟩
  have agree (k : ℕ) : anchor (p196_l52 (terms k)) = (terms k : Completion X) :=
    tendsto_nhds_unique (anchorLimit _) tendsto_const_nhds
  change Tendsto (fun k => dist (anchor (p196_l52 (terms k))) (anchor word)) _ _
  simp_rw [agree]
  exact tendsto_iff_dist_tendsto_zero.mp (anchorLimit word)
abbrev IteratedDistanceLimitZero := @lemma_9_2_2

theorem p197_l04 (word : CauchyWords X) :
    Tendsto (p196_l52 ∘ wordTerms word) atTop (𝓝 word) := by
  obtain ⟨limits, inner, outer⟩ := lemma_9_2_2 (terms := wordTerms word) (Subtype.property word)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact outer.congr fun k =>
    tendsto_nhds_unique (inner k) (p196_l43 (p196_l52 (wordTerms word k)) word)
abbrev ConstantWordApproximationsConverge := @p197_l04

theorem p196_l56 : DenseRange (p196_l52 : X → CauchyWords X) :=
  fun word => mem_closure_of_tendsto (p197_l04 word)
    (Eventually.of_forall fun n => mem_range_self (wordTerms word n))
abbrev ConstantWordsDense := @p196_l56

theorem theorem_9_2_2 (X : Type u) [PseudoMetricSpace X] :
    Completes (p196_l52 : X → CauchyWords X) := by
  refine ⟨lemma_9_2_1 p196_l56 ?_, p196_l54, p196_l56⟩
  intro words constants small
  choose terms agrees using constants
  have cauchy : CauchySeq terms := by
    apply p196_l54.2.isUniformInducing.cauchy_map_iff.mp
    rw [map_map, show p196_l52 ∘ terms = words from funext agrees]
    exact small
  exact ⟨⟨terms, cauchy⟩, (p197_l04 (X := X) ⟨terms, cauchy⟩).congr agrees⟩
abbrev InternalSemimetricCompletion := theorem_9_2_2

theorem theorem_9_2_3 (M : Type u) [MetricSpace M] :
    MetricCompletion ((SeparationQuotient.mk : CauchyWords M → _) ∘ p196_l52) := by
  haveI := (theorem_9_2_2 M).1
  have projection : Isometry (SeparationQuotient.mk : CauchyWords M → _) :=
    isometry_iff_dist_eq.mpr SeparationQuotient.dist_mk
  have preserves := projection.comp p196_l54.2
  exact ⟨example_9_1_5, ⟨preserves.injective, preserves⟩,
    SeparationQuotient.surjective_mk.denseRange.comp p196_l56 projection.continuous⟩
abbrev MetricCompletionByIdentifyingWords := theorem_9_2_3

theorem problem_9_2_1 [Nontrivial X] :
    ∃ left right : CauchyWords X, left ≠ right ∧ dist left right = 0 := by
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  let terms (n : ℕ) := if n = 0 then y else x
  have limit : Tendsto terms atTop (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n later
    simp [terms, later.ne']
  let altered : CauchyWords X := ⟨terms, limit.cauchySeq⟩
  refine ⟨p196_l52 x, altered, fun equal => different
    (congrArg (fun word => wordTerms word 0) equal), ?_⟩
  apply tendsto_nhds_unique (p196_l43 (p196_l52 x) altered)
  change Tendsto (fun n => dist x (terms n)) atTop (𝓝 0)
  simpa only [dist_self] using (tendsto_const_nhds (x := x)).dist limit
abbrev DistinctWordsAtZeroDistance := @problem_9_2_1

end Wilansky.TopologyForAnalysis.Chapter09
