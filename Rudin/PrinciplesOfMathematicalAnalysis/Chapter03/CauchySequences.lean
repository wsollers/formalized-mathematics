import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Convergence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Rat

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
open scoped ENNReal
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

def definition_3_8 {X : Type*} [MetricSpace X] (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε
abbrev MetricCauchySequence := @definition_3_8

theorem helper_cauchy_iff {X : Type*} [MetricSpace X] (u : ℕ → X) :
    definition_3_8 u ↔ CauchySeq u := Metric.cauchySeq_iff.symm
abbrev SourceCauchyAgreesWithMathlib := @helper_cauchy_iff

noncomputable def definition_3_9 {X : Type*} [MetricSpace X] (E : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ E, ⨆ y ∈ E, ENNReal.ofReal (dist x y)
noncomputable abbrev DiameterAsSupremumOfPairwiseDistances := @definition_3_9

theorem helper_diameter_eq {X : Type*} [MetricSpace X] (E : Set X) :
    definition_3_9 E = Metric.ediam E := by
  simp only [definition_3_9,Metric.ediam,edist_dist]
abbrev SourceDiameterAgreesWithExtendedDiameter := @helper_diameter_eq

def sequence_tail {X : Type*} (u : ℕ → X) (N : ℕ) : Set X := u '' Ici N
abbrev SequenceTailRange := @sequence_tail

theorem cauchy_tail_diameter {X : Type*} [MetricSpace X] (u : ℕ → X) :
    definition_3_8 u ↔ Tendsto (fun N => definition_3_9 (sequence_tail u N)) atTop (𝓝 0) := by
  simp only [helper_cauchy_iff,helper_diameter_eq]
  constructor
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N,hN⟩ := EMetric.cauchySeq_iff.mp h ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Metric.ediam_le_iff.mpr
    rintro x ⟨i,hi,rfl⟩ y ⟨j,hj,rfl⟩
    exact (hN i (hn.trans hi) j (hn.trans hj)).le
  · intro h
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp h) δ hδ)
    refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ hδε⟩
    exact (Metric.edist_le_ediam_of_mem (mem_image_of_mem u hm) (mem_image_of_mem u hn)).trans (hN N le_rfl)
abbrev CauchyExactlyWhenTailDiametersVanish := @cauchy_tail_diameter

theorem theorem_3_10a {X : Type*} [MetricSpace X] (E : Set X) :
    definition_3_9 (definition_2_26 E) = definition_3_9 E := by
  simp only [helper_diameter_eq,helper_closure_iff,Metric.ediam_closure]
abbrev ClosurePreservesDiameter := @theorem_3_10a

theorem theorem_3_10 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hc : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty) (hn : Antitone K)
    (hd : Tendsto (fun n => definition_3_9 (K n)) atTop (𝓝 0)) :
    ∃ p, (⋂ n, K n) = {p} := by
  have hnon : (⋂ n, K n).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n => hn (Nat.le_succ n)) hne (hc 0) (fun n => (hc n).isClosed)
  obtain ⟨p,hp⟩ := hnon
  refine ⟨p,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hp)⟩
  intro q hq
  apply mem_singleton_iff.mpr
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  have hle : ∀ n, edist q p ≤ definition_3_9 (K n) := by
    intro n
    rw [helper_diameter_eq]
    exact Metric.edist_le_ediam_of_mem (mem_iInter.mp hq n) (mem_iInter.mp hp n)
  exact ge_of_tendsto' hd hle
abbrev ClosureDiameterAndNestedCompactSingleton := @theorem_3_10

theorem theorem_3_11a {X : Type*} [MetricSpace X] (u : ℕ → X) (h : converges u) :
    definition_3_8 u := by
  obtain ⟨p,hp⟩ := h
  exact (helper_cauchy_iff _).mpr ((helper_limit_iff _ _).mp hp).cauchySeq
abbrev ConvergentMetricSequencesAreCauchy := @theorem_3_11a

theorem theorem_3_11b {X : Type*} [MetricSpace X] [CompactSpace X] (u : ℕ → X)
    (h : definition_3_8 u) : converges u := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete ((helper_cauchy_iff _).mp h)
  exact ⟨p,(helper_limit_iff _ _).mpr hp⟩
abbrev CompactMetricCauchySequencesConverge := @theorem_3_11b

theorem theorem_3_11 {k : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin k))
    (h : definition_3_8 u) : converges u := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete ((helper_cauchy_iff _).mp h)
  exact ⟨p,(helper_limit_iff _ _).mpr hp⟩
abbrev ConvergentSequencesAreCauchyAndCompleteExamples := @theorem_3_11

theorem euclidean_cauchy_criterion {k : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin k)) :
    converges u ↔ definition_3_8 u := ⟨theorem_3_11a u,theorem_3_11 u⟩
abbrev EuclideanConvergenceEquivalentToCauchy := @euclidean_cauchy_criterion

theorem cauchy_bounded {X : Type*} [MetricSpace X] (u : ℕ → X) (h : definition_3_8 u) :
    sequence_bounded u := by
  letI : Nonempty X := ⟨u 0⟩
  exact (helper_bounded_iff _).mpr ((helper_cauchy_iff _).mp h).isBounded_range
abbrev CauchySequencesAreBounded := @cauchy_bounded

def definition_3_12 (X : Type*) [MetricSpace X] : Prop :=
  ∀ u : ℕ → X, definition_3_8 u → converges u
abbrev CompleteMetricSpace := @definition_3_12

theorem helper_complete_iff (X : Type*) [MetricSpace X] :
    definition_3_12 X ↔ CompleteSpace X := by
  constructor
  · intro h
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨p,hp⟩ := h u ((helper_cauchy_iff _).mpr hu)
    exact ⟨p,(helper_limit_iff _ _).mp hp⟩
  · intro h
    letI := h
    intro u hu
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete ((helper_cauchy_iff _).mp hu)
    exact ⟨p,(helper_limit_iff _ _).mpr hp⟩
abbrev SourceCompletenessAgreesWithMathlib := @helper_complete_iff

theorem complete_compact (X : Type*) [MetricSpace X] [CompactSpace X] : definition_3_12 X :=
  (helper_complete_iff X).mpr inferInstance
abbrev CompactMetricSpacesAreComplete := @complete_compact

theorem complete_euclidean (k : ℕ) : definition_3_12 (EuclideanSpace ℝ (Fin k)) :=
  (helper_complete_iff _).mpr inferInstance
abbrev EuclideanSpacesAreComplete := @complete_euclidean

theorem complete_closed {X : Type*} [MetricSpace X] (hX : definition_3_12 X)
    (E : Set X) (hE : IsClosed E) : definition_3_12 E := by
  letI := (helper_complete_iff X).mp hX
  exact (helper_complete_iff E).mpr hE.isComplete.completeSpace_coe
abbrev ClosedSubspacesOfCompleteSpacesAreComplete := @complete_closed

theorem rationals_incomplete : ¬ definition_3_12 ℚ := by
  intro h
  letI := (helper_complete_iff ℚ).mp h
  have hc := Rat.isUniformEmbedding_coe_real.isUniformInducing.isComplete_range.isClosed
  have he : Set.range (fun q : ℚ => (q : ℝ)) = Set.univ :=
    hc.closure_eq.symm.trans Rat.denseRange_cast.closure_eq
  have hm : Real.sqrt 2 ∈ Set.range (fun q : ℚ => (q : ℝ)) := he ▸ mem_univ _
  obtain ⟨q,hq⟩ := hm
  exact irrational_sqrt_two.ne_rat q hq.symm
abbrev RationalMetricSpaceIsNotComplete := @rationals_incomplete

def definition_3_13 (u : ℕ → ℝ) : Prop :=
  (∀ n, u n ≤ u (n+1)) ∨ (∀ n, u (n+1) ≤ u n)
abbrev MonotoneRealSequences := @definition_3_13

theorem theorem_3_14 (u : ℕ → ℝ) (h : definition_3_13 u) :
    converges u ↔ sequence_bounded u := by
  refine ⟨theorem_3_2c u,?_⟩
  intro hb
  have hb' := (helper_bounded_iff _).mp hb
  rcases h with h|h
  · exact ⟨⨆ n, u n,(helper_limit_iff _ _).mpr (tendsto_atTop_ciSup (monotone_nat_of_le_succ h) hb'.bddAbove)⟩
  · exact ⟨⨅ n, u n,(helper_limit_iff _ _).mpr (tendsto_atTop_ciInf (antitone_nat_of_succ_le h) hb'.bddBelow)⟩
abbrev MonotoneConvergenceExactlyWhenBounded := @theorem_3_14

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
