import Hunter.AnIntroductionToRealAnalysis.Chapter07.Sets
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set Filter Topology
open scoped ENNReal

abbrev p103_l29 (X : Type*) := ℕ → X

abbrev MetricSequence := p103_l29

variable {X : Type*} [MetricSpace X]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

lemma strictTail (P : ℕ → Prop) :
    (∀ᶠ i in atTop, P i) ↔ ∃ N : ℕ, 0 < N ∧ ∀ i, N < i + 1 → P i := by
  rw [eventually_atTop]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos _, fun i hi => hn i (by omega)⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, fun i hi => hn i (by omega)⟩

theorem definition_7_31 (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → dist (u i) x < ε := by
  rw [Metric.tendsto_nhds]
  exact forall₂_congr fun ε _ => strictTail _

abbrev MetricSequenceCutoff := @definition_7_31

theorem p103_l37 (u : ℕ → X) (x : X) :
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (fun i => dist (u i) x) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 x) ↔ ∀ U ∈ 𝓝 x, ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → u i ∈ U) := by
  refine ⟨tendsto_iff_dist_tendsto_zero, ?_⟩
  rw [tendsto_def]
  exact forall₂_congr fun U _ => strictTail (fun i => u i ∈ U)

abbrev DistanceAndNeighborhoodLimits := @p103_l37

theorem example_7_32 (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → |u i - x| < ε := definition_7_31 u x

abbrev AbsoluteSequenceLimit := example_7_32

theorem example_7_33 (u : ℕ → C(K, ℝ)) (f : C(K, ℝ)) :
    Tendsto u atTop (𝓝 f) ↔ TendstoUniformly (fun i x => u i x) f atTop := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  refine forall₂_congr fun ε hε => eventually_congr (Eventually.of_forall fun i => ?_)
  rw [dist_comm (u i) f, ContinuousMap.dist_lt_iff hε]

abbrev UniformConvergenceAsMetricLimit := @example_7_33

abbrev definition_7_34 (F : Set X) := IsSeqClosed F

abbrev ClosedUnderLimits := @definition_7_34

theorem p104_l09 (F : Set X) :
    (definition_7_34 F ↔ ∀ (u : ℕ → X) x, (∀ i, u i ∈ F) →
      Tendsto u atTop (𝓝 x) → x ∈ F) ∧ (definition_7_34 F ↔ IsClosed F) :=
  ⟨Iff.rfl, isSeqClosed_iff_isClosed⟩

abbrev SequentialClosedCriterion := @p104_l09

theorem example_7_35 (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsClosed (unitFunctions K) := by
  rw [(example_7_28 K).1]
  exact Metric.isClosed_closedBall

abbrev ClosedUniformUnitSet := example_7_35

abbrev definition_7_36 (S : Set X) := IsSeqCompact S

abbrev SequentialCompactSet := @definition_7_36

theorem p104_l18 (S : Set X) :
    definition_7_36 S ↔ ∀ u : ℕ → X, (∀ i, u i ∈ S) →
      ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := Iff.rfl

abbrev SubsequenceWithInternalLimit := @p104_l18

theorem theorem_7_37 (S : Set X) : IsSeqCompact S ↔ IsCompact S :=
  isCompact_iff_isSeqCompact.symm

abbrev MetricCompactEquivalence := @theorem_7_37

theorem definition_7_38 (u : ℕ → X) :
    CauchySeq u ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m + 1 → N < n + 1 → dist (u m) (u n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨n, hn⟩ := h ε hε
    exact ⟨n + 1, Nat.succ_pos _, fun i j hi hj => hn i (by omega) j (by omega)⟩
  · intro h ε hε
    obtain ⟨n, _, hn⟩ := h ε hε
    exact ⟨n, fun i hi j hj => hn i j (by omega) (by omega)⟩

abbrev PairwiseMetricCutoff := @definition_7_38

theorem definition_7_39 (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) := by
  refine ⟨?_, Metric.complete_of_cauchySeq_tendsto⟩
  intro h u hu
  letI : CompleteSpace X := h
  exact cauchySeq_tendsto_of_complete hu

abbrev MetricCompletenessBySequences := definition_7_39

theorem p104_l28 :
    CompleteSpace ℝ ↔ ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ x, IsLUB S x :=
  ⟨fun _ _ hn hb => ⟨_, isLUB_csSup hn hb⟩, fun _ => inferInstance⟩

abbrev TwoRealCompletenessProperties := p104_l28

abbrev definition_7_40 (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :=
  CompleteSpace B

abbrev BanachProperty := definition_7_40

theorem example_7_41 (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    definition_7_40 ℝ ∧ definition_7_40 (V p n) :=
  ⟨inferInstance, inferInstance⟩

abbrev CompleteCoordinateSpaces := example_7_41

theorem example_7_42 (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    definition_7_40 C(K, ℝ) ∧ ∀ u : ℕ → C(K, ℝ),
      CauchySeq u ↔ UniformCauchySeqOn (fun n x => u n x) atTop univ := by
  refine ⟨inferInstance, fun u => ?_⟩
  rw [Metric.cauchySeq_iff, Metric.uniformCauchySeqOn_iff]
  refine forall₂_congr fun ε hε => ?_
  simp only [ContinuousMap.dist_lt_iff hε, mem_univ, forall_const]

abbrev UniformCauchyOnCompactSpace := example_7_42

theorem p104_l36 (u : ℕ → C(K, ℝ))
    (h : UniformCauchySeqOn (fun n x => u n x) atTop univ) :
    ∃ f : C(K, ℝ), TendstoUniformly (fun n x => u n x) f atTop := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (((example_7_42 K).2 u).mpr h)
  exact ⟨f, (example_7_33 u f).mp hf⟩

abbrev ContinuousUniformCauchyLimit := @p104_l36

end Hunter.AnIntroductionToRealAnalysis.Chapter07
