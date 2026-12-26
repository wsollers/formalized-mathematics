import Wilansky.TopologyForAnalysis.Chapter09.Local
import Wilansky.TopologyForAnalysis.Chapter09.Boundaries
import Wilansky.TopologyForAnalysis.Chapter08.Remainders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology TopologicalSpace Chapter02 Chapter08
universe v u

def problem_9_1_206_def (X : Type*) [TopologicalSpace X] :=
  ∀ {M : Type v} [MetricSpace M] (f : X → M), IsEmbedding f → IsGδ (range f)
abbrev AbsoluteGDelta := @problem_9_1_206_def.{v,u}

theorem completeImageDelta {X Y : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (embedding : IsEmbedding f)
    (closedLocus : IsGδ (closure (range f))) : IsGδ (range f) := by
  let good (n : ℕ) := {y : Y | ∃ U ∈ 𝓝 y,
    ∀ a b, f a ∈ U → f b ∈ U → dist a b < reciprocal n}
  have opened (n : ℕ) : IsOpen (good n) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨U, near, small⟩
    exact mem_of_superset (interior_mem_nhds.mpr near) fun z inside =>
      ⟨U, mem_interior_iff_mem_nhds.mp inside, small⟩
  have description : range f = closure (range f) ∩ ⋂ n, good n := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨subset_closure (mem_range_self x), mem_iInter.mpr fun n => ?_⟩
      have near := Metric.ball_mem_nhds x (half_pos (reciprocalPositive n))
      rw [embedding.isInducing.nhds_eq_comap] at near
      obtain ⟨U, around, inside⟩ := near
      refine ⟨U, around, fun a b first second => ?_⟩
      have left := Metric.mem_ball.mp (inside (show a ∈ f ⁻¹' U from first))
      have right := Metric.mem_ball.mp (inside (show b ∈ f ⁻¹' U from second))
      linarith [dist_triangle_right a b x]
    · rintro y ⟨adherent, small⟩
      let F := comap f (𝓝 y)
      have proper : F.NeBot := by
        apply forall_mem_nonempty_iff_neBot.mp
        rintro _ ⟨U, near, inside⟩
        obtain ⟨_, belongs, x, rfl⟩ := mem_closure_iff_nhds.mp adherent _ near
        exact ⟨x, inside belongs⟩
      have cauchy : Cauchy F := by
        refine Metric.cauchy_iff.mpr ⟨proper, fun ε positive => ?_⟩
        obtain ⟨n, short⟩ := smallReciprocal positive
        obtain ⟨U, near, close⟩ := mem_iInter.mp small n
        exact ⟨f ⁻¹' U, preimage_mem_comap near, fun a first b second =>
          (close a b first second).trans short⟩
      obtain ⟨x, limit⟩ := CompleteSpace.complete cauchy
      exact ⟨x, tendsto_nhds_unique ((embedding.continuous.tendsto x).mono_left limit)
        (show Tendsto f F (𝓝 y) from map_comap_le)⟩
  rw [description]
  exact closedLocus.inter (IsGδ.iInter_of_isOpen opened)

theorem problem_9_1_206 {X M : Type*} [TopologicalSpace X] [TopologicallyComplete X]
    [MetricSpace M] {f : X → M} (embedding : IsEmbedding f) : IsGδ (range f) := by
  letI := upgradeIsCompletelyPseudoMetrizable X
  exact completeImageDelta embedding isClosed_closure.isGδ
abbrev CompleteCopyIsAbsoluteGDelta := @problem_9_1_206

theorem problem_9_1_206_hausdorff :
    T2Space (Beta ℕ) ∧ ∃ S : Set (Beta ℕ), TopologicallyComplete S ∧ ¬ IsGδ S := by
  have proper : range (eta (X := ℕ)) ≠ univ := by
    intro full
    apply noncompact_univ ℕ
    rw [etaEmbedding.isCompact_iff, image_univ, full]
    exact isCompact_univ
  obtain ⟨z, outside⟩ := (ne_univ_iff_exists_notMem _).mp proper
  refine ⟨inferInstance, {z}, ?_, problem_8_3_112 outside⟩
  haveI : DiscreteTopology (↥({z} : Set (Beta ℕ))) := inferInstance
  infer_instance
abbrev CompleteSingletonNeedNotBeGDeltaInHausdorffSpace := problem_9_1_206_hausdorff

theorem problem_9_1_208_forward {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CechComplete X := by
  refine ⟨Beta X, inferInstance, inferInstance, inferInstance, eta, etaEmbedding,
    completeImageDelta etaEmbedding ?_⟩
  rw [etaDense.closure_range]
  exact isOpen_univ.isGδ
abbrev CompleteMetricImpliesCechComplete := @problem_9_1_208_forward

theorem problem_9_1_208_counterexample :
    CechComplete SymmetricInterval ∧ ¬ CompleteSpace SymmetricInterval := by
  haveI := problem_9_1_101.1
  exact ⟨problem_8_4_105, p188_l50⟩
abbrev CechCompletenessDoesNotFixTheGivenMetric := problem_9_1_208_counterexample

end Wilansky.TopologyForAnalysis.Chapter09
