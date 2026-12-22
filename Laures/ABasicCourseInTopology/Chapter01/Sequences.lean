import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.Sequences

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Topology Filter MeasureTheory

variable {X Y : Type*}

theorem p015_l22 [TopologicalSpace X] (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ V ∈ 𝓝 x, ∃ N, ∀ n ≥ N, u n ∈ V := by
  simp only [tendsto_def, mem_atTop_sets, mem_preimage]
abbrev SequenceLimit := @p015_l22

abbrev p015_l24 [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) := SeqContinuous f
abbrev SequenceContinuity := @p015_l24

theorem p015_l26 [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Continuous f) : SeqContinuous f := hf.seqContinuous
abbrev ContinuousPreservesLimits := @p015_l26

theorem p015_l28 [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    (f : X → Y) : Continuous f ↔ SeqContinuous f := continuous_iff_seqContinuous
abbrev SequenceCriterion := @p015_l28

theorem p015_l29 [MetricSpace X] [TopologicalSpace Y] (f : X → Y) (x : X)
    (h : ¬ ContinuousAt f x) :
    ∃ V ∈ 𝓝 (f x), ∃ u : ℕ → X, (∀ n, f (u n) ∉ V) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => dist (u n) x) atTop (𝓝 0) := by
  rw [continuousAt_def] at h
  push Not at h
  obtain ⟨V, hV, hbad⟩ := h
  have hc : x ∈ closure (f ⁻¹' V)ᶜ := by
    rwa [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨V, hV, u, hu, ht, tendsto_iff_dist_tendsto_zero.mp ht⟩
abbrev SequenceEscapingNeighbourhood := @p015_l29

abbrev p015_l33 (X : Type*) [TopologicalSpace X] := FirstCountableTopology X
abbrev FirstCountability := p015_l33

theorem p015_l36 [MetricSpace X] (x : X) :
    FirstCountableTopology X ∧
    (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => Metric.ball x (1 / (↑n + 1))) :=
  ⟨inferInstance, Metric.nhds_basis_ball_inv_nat_succ⟩
abbrev ReciprocalBallBasis := @p015_l36

open scoped unitInterval

/-- Even prescribing only sequence convergence at zero rules out a countable base. -/
theorem p016_l06 (F : Filter (I → ℝ))
    (h : ∀ u : ℕ → I → ℝ, Tendsto u atTop F ↔
      ∀ x, Tendsto (fun n => u n x) atTop (𝓝 0)) : ¬ F.IsCountablyGenerated := by
  classical
  intro hc
  obtain ⟨U, hU⟩ := F.exists_antitone_basis
  let spike (x y : I) : ℝ := if x = y then 1 else 0
  let bad (n : ℕ) := {x : I | spike x ∉ U n}
  have fin (n : ℕ) : (bad n).Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding (bad n) hinf
    let u (k : ℕ) := spike (e k).val
    have ht : Tendsto u atTop F := by
      apply (h u).mpr
      intro x
      apply tendsto_nhds_of_eventually_eq
      have hinj : Function.Injective (fun k => (e k).val) :=
        Subtype.val_injective.comp e.injective
      filter_upwards [(hinj.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
        (eventually_cofinite_ne x)] with k hk
      exact if_neg hk
    obtain ⟨k, hk⟩ := (ht.eventually (hU.mem n)).exists
    exact (e k).property hk
  have cover : (univ : Set I) ⊆ ⋃ n, bad n := by
    intro x _
    by_contra hx
    have hx' : ∀ n, spike x ∈ U n := by simpa [bad] using hx
    have ht : Tendsto (fun _ : ℕ => spike x) atTop F := by
      apply tendsto_def.mpr
      intro V hV
      obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
      exact Eventually.of_forall fun _ => hn (hx' n)
    have eq := tendsto_nhds_unique ((h _).mp ht x) tendsto_const_nhds
    simp [spike] at eq
  have z := ((countable_iUnion fun n => (fin n).countable).mono cover).measure_zero volume
  simp at z
abbrev NoCountablePointwiseBase := p016_l06

theorem p016_l10 : ¬ ∃ m : MetricSpace (I → ℝ),
    letI := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ u : ℕ → I → ℝ, Tendsto u atTop (𝓝 0) ↔
      ∀ x, Tendsto (fun n => u n x) atTop (𝓝 0) := by
  rintro ⟨m, hm⟩
  letI := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI := (@p015_l36 (I → ℝ) m 0).1
  exact p016_l06 (𝓝 0) hm inferInstance
abbrev NoPointwiseMetric := p016_l10

end Laures.ABasicCourseInTopology.Chapter01
