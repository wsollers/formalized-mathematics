import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ExercisesBaire
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

def definition_3_1 {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (u n) p < ε
abbrev MetricSequenceConvergence := @definition_3_1

def converges {X : Type*} [MetricSpace X] (u : ℕ → X) : Prop := ∃ p, definition_3_1 u p
abbrev SequenceHasALimit := @converges

def diverges {X : Type*} [MetricSpace X] (u : ℕ → X) : Prop := ¬ converges u
abbrev SequenceDivergence := @diverges

theorem helper_limit_iff {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) :
    definition_3_1 u p ↔ Tendsto u atTop (𝓝 p) := Metric.tendsto_atTop.symm
abbrev SourceSequenceLimitAgreesWithTendsto := @helper_limit_iff

def sequence_bounded {X : Type*} [MetricSpace X] (u : ℕ → X) : Prop :=
  definition_2_18i (Set.range u)
abbrev SequenceBoundednessIsRangeBoundedness := @sequence_bounded

theorem theorem_3_2a {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) :
    definition_3_1 u p ↔ ∀ V ∈ 𝓝 p, {n | u n ∉ V}.Finite := by
  rw [helper_limit_iff,tendsto_def]
  simp only [← Nat.cofinite_eq_atTop,Filter.mem_cofinite]
  rfl
abbrev ConvergenceByCofiniteNeighborhoodMembership := @theorem_3_2a

theorem theorem_3_2b {X : Type*} [MetricSpace X] {u : ℕ → X} {p q : X}
    (hp : definition_3_1 u p) (hq : definition_3_1 u q) : q = p :=
  tendsto_nhds_unique ((helper_limit_iff _ _).mp hq) ((helper_limit_iff _ _).mp hp)
abbrev SequenceLimitIsUnique := @theorem_3_2b

theorem theorem_3_2c {X : Type*} [MetricSpace X] (u : ℕ → X) (h : converges u) :
    sequence_bounded u := by
  obtain ⟨p,hp⟩ := h
  letI : Nonempty X := ⟨p⟩
  apply (helper_bounded_iff _).mpr
  exact ((helper_limit_iff _ _).mp hp).isCompact_insert_range.isBounded.subset (Set.subset_insert _ _)
abbrev ConvergentSequenceIsBounded := @theorem_3_2c

theorem theorem_3_2d {X : Type*} [MetricSpace X] (E : Set X) (p : X)
    (hp : definition_2_18b E p) : ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧ definition_3_1 u p := by
  have hc : p ∈ closure E := by
    rw [← helper_closure_iff]
    exact Or.inr hp
  obtain ⟨u,hu,hp⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨u,hu,(helper_limit_iff _ _).mpr hp⟩
abbrev LimitPointsAreLimitsOfSequencesInTheSet := @theorem_3_2d

theorem theorem_3_2 {X : Type*} [MetricSpace X] (u : ℕ → X) :
    (∀ p, definition_3_1 u p ↔ ∀ V ∈ 𝓝 p, {n | u n ∉ V}.Finite) ∧
    (∀ p q, definition_3_1 u p → definition_3_1 u q → q = p) ∧
    (converges u → sequence_bounded u) ∧
    (∀ E p, definition_2_18b E p → ∃ v : ℕ → X, (∀ n, v n ∈ E) ∧ definition_3_1 v p) :=
  ⟨theorem_3_2a u,fun _ _ => theorem_3_2b,theorem_3_2c u,theorem_3_2d⟩
abbrev BasicMetricSequenceLimitProperties := @theorem_3_2

theorem theorem_3_3 (s t : ℕ → ℂ) (a b c : ℂ)
    (hs : definition_3_1 s a) (ht : definition_3_1 t b) :
    definition_3_1 (fun n => s n + t n) (a+b) ∧
    definition_3_1 (fun n => c*s n) (c*a) ∧
    definition_3_1 (fun n => c+s n) (c+a) ∧
    definition_3_1 (fun n => s n*t n) (a*b) ∧
    ((∀ n, s n ≠ 0) → a ≠ 0 → definition_3_1 (fun n => (s n)⁻¹) a⁻¹) := by
  have hs' := (helper_limit_iff _ _).mp hs
  have ht' := (helper_limit_iff _ _).mp ht
  exact ⟨(helper_limit_iff _ _).mpr (hs'.add ht'),
    (helper_limit_iff _ _).mpr (tendsto_const_nhds.mul hs'),
    (helper_limit_iff _ _).mpr (tendsto_const_nhds.add hs'),
    (helper_limit_iff _ _).mpr (hs'.mul ht'),
    fun _ ha => (helper_limit_iff _ _).mpr (hs'.inv₀ ha)⟩
abbrev ComplexSequenceLimitAlgebra := @theorem_3_3

theorem product_error_identity (s t a b : ℂ) :
    s*t-a*b = (s-a)*(t-b)+a*(t-b)+b*(s-a) := by ring
abbrev ProductLimitErrorDecomposition := @product_error_identity

theorem theorem_3_4a {k : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin k)) (p : EuclideanSpace ℝ (Fin k)) :
    definition_3_1 u p ↔ ∀ i, definition_3_1 (fun n => u n i) (p i) := by
  simp only [helper_limit_iff]
  constructor
  · intro h i
    exact ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).continuous.tendsto p |>.comp h).apply_nhds i
  · intro h
    exact (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.tendsto _ |>.comp (tendsto_pi_nhds.mpr h)
abbrev EuclideanConvergenceIsCoordinatewise := @theorem_3_4a

theorem theorem_3_4 {k : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin k))
    (p q : EuclideanSpace ℝ (Fin k)) (b : ℕ → ℝ) (a : ℝ)
    (hu : definition_3_1 u p) (hv : definition_3_1 v q) (hb : definition_3_1 b a) :
    (definition_3_1 u p ↔ ∀ i, definition_3_1 (fun n => u n i) (p i)) ∧
    definition_3_1 (fun n => u n+v n) (p+q) ∧
    definition_3_1 (fun n => inner ℝ (u n) (v n)) (inner ℝ p q) ∧
    definition_3_1 (fun n => b n • u n) (a • p) := by
  have hu' := (helper_limit_iff _ _).mp hu
  have hv' := (helper_limit_iff _ _).mp hv
  exact ⟨theorem_3_4a u p,(helper_limit_iff _ _).mpr (hu'.add hv'),
    (helper_limit_iff _ _).mpr (hu'.inner hv'),
    (helper_limit_iff _ _).mpr (((helper_limit_iff _ _).mp hb).smul hu')⟩
abbrev EuclideanCoordinateAndAlgebraicLimits := @theorem_3_4

def definition_3_5 {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ definition_3_1 (u ∘ φ) p
abbrev SubsequenceAndSubsequentialLimit := @definition_3_5

theorem all_subsequences_converge {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) :
    definition_3_1 u p ↔ ∀ φ : ℕ → ℕ, StrictMono φ → definition_3_1 (u ∘ φ) p := by
  constructor
  · intro h φ hφ
    exact (helper_limit_iff _ _).mpr (((helper_limit_iff _ _).mp h).comp hφ.tendsto_atTop)
  · intro h
    exact h id strictMono_id
abbrev ConvergenceEquivalentToAllSubsequences := @all_subsequences_converge

theorem theorem_3_6a {X : Type*} [MetricSpace X] [CompactSpace X] (u : ℕ → X) :
    ∃ p, definition_3_5 u p := by
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq u
  exact ⟨p,φ,hφ,(helper_limit_iff _ _).mpr hp⟩
abbrev CompactMetricSequencesHaveConvergentSubsequences := @theorem_3_6a

theorem theorem_3_6 {k : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin k)) (h : sequence_bounded u) :
    ∃ p, definition_3_5 u p := by
  have hc := ((helper_bounded_iff _).mp h).isCompact_closure
  obtain ⟨p,_,φ,hφ,hp⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨p,φ,hφ,(helper_limit_iff _ _).mpr hp⟩
abbrev CompactAndBoundedSequencesHaveConvergentSubsequences := @theorem_3_6

theorem helper_subsequential_iff {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X) :
    definition_3_5 u p ↔ MapClusterPt p atTop u := by
  constructor
  · rintro ⟨φ,hφ,hp⟩
    exact ((helper_limit_iff _ _).mp hp).mapClusterPt.of_comp hφ.tendsto_atTop
  · intro hp
    obtain ⟨φ,hφ,hp⟩ := hp.tendsto_subseq
    exact ⟨φ,hφ,(helper_limit_iff _ _).mpr hp⟩
abbrev SubsequentialLimitsAreClusterPoints := @helper_subsequential_iff

theorem theorem_3_7 {X : Type*} [MetricSpace X] (u : ℕ → X) :
    IsClosed {p | definition_3_5 u p} := by
  simp only [helper_subsequential_iff,MapClusterPt]
  exact isClosed_setOf_clusterPt
abbrev SubsequentialLimitSetIsClosed := @theorem_3_7

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
