import Wilansky.TopologyForAnalysis.Chapter10.Sums
import Wilansky.TopologyForAnalysis.Chapter06.GraphContinuity
import Wilansky.TopologyForAnalysis.Chapter09.Countable
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology Filter TopologicalSpace Chapter04 Chapter05 Chapter06
variable {X : Type*} [TopologicalSpace X]

theorem problem_10_1_110_hint [T2Space X] {u : ℕ → X} {x : X}
    (limit : Tendsto u atTop (𝓝 x)) :
    IsCompact (insert x (range u)) ∧ MetrizableSpace (↥(insert x (range u))) := by
  haveI := ((countable_range u).insert x).to_subtype
  haveI := isCompact_iff_compactSpace.mp limit.isCompact_insert_range
  exact ⟨limit.isCompact_insert_range, problem_10_1_109_b⟩
abbrev ConvergentSequenceAndLimitCompactMetrizable := @problem_10_1_110_hint

theorem problem_10_1_110 [T2Space X] (S : Set X) : IsSeqClosed S ↔
    ∀ K : Set X, IsCompact K → MetrizableSpace K → IsClosed (S ∩ K) := by
  constructor
  · intro sequential K compact compatible
    have relative := (sequential.preimage
      (continuous_subtype_val (p := (· ∈ K))).seqContinuous).isClosed
    simpa [image_preimage_eq_inter_range, inter_comm] using
      compact.isClosed.isClosedMap_subtype_val _ relative
  · intro test u x inside limit
    obtain ⟨compact, compatible⟩ := problem_10_1_110_hint limit
    exact (test _ compact compatible |>.mem_of_tendsto limit
      (Eventually.of_forall fun n => ⟨inside n, mem_insert_of_mem _ (mem_range_self n)⟩)).1
abbrev SequentialClosednessByCompactMetricTraces := @problem_10_1_110

theorem problem_10_1_111 [T2Space X] : SequentialSpace X ↔
    ∀ S : Set X, (∀ K : Set X, IsCompact K → MetrizableSpace K → IsClosed (S ∩ K)) →
      IsClosed S :=
  ⟨fun _ S test => ((problem_10_1_110 S).mpr test).isClosed,
    fun criterion => ⟨fun S sequential => criterion S ((problem_10_1_110 S).mp sequential)⟩⟩
abbrev SequentialSpacesByCompactMetricTraces := @problem_10_1_111

theorem diagonalSeparation (pin : IsGδ (diagonal X)) : T1Space X := by
  obtain ⟨opens, opened, equal⟩ := isGδ_iff_eq_iInter_nat.mp pin
  apply t1Space_iff_specializes_imp_eq.mpr
  intro x y specializes
  change (x,y) ∈ diagonal X
  rw [equal]
  apply mem_iInter.mpr
  intro n
  exact specializes.mem_open ((opened n).preimage (continuous_id.prodMk
    (continuous_const (y := y)))) (mem_iInter.mp (equal ▸ (show (y,y) ∈ diagonal X from rfl)) n)

theorem problem_10_1_115_a [CompactSpace X] [RegularSpace X] (pin : IsGδ (diagonal X)) :
    PseudoMetrizableSpace X := by
  haveI := diagonalSeparation pin
  haveI := problem_6_7_209 pin
  exact theorem_10_1_1
abbrev CompactRegularGDeltaDiagonalPseudometrization := @problem_10_1_115_a

theorem problem_10_1_115_b [T2Space X] [PseudoMetrizableSpace X] : IsGδ (diagonal X) := by
  letI := metrizableSpaceMetric X
  exact isClosed_diagonal.isGδ
abbrev HausdorffPseudometrizableDiagonalGDelta := @problem_10_1_115_b

theorem problem_10_1_115_c :
    letI : TopologicalSpace Bool := ⊤
    CompactSpace Bool ∧ RegularSpace Bool ∧ PseudoMetrizableSpace Bool ∧ ¬ IsGδ (diagonal Bool) := by
  letI : TopologicalSpace Bool := ⊤
  haveI : IndiscreteTopology Bool := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, inferInstance, fun pin => ?_⟩
  haveI := diagonalSeparation pin
  have closed := isClosed_singleton (x := false)
  rcases (isOpen_top_iff _).mp closed.isOpen_compl with empty | full
  · exact (show true ∈ ({false}ᶜ : Set Bool) by simp) |> fun hit => by simp [empty] at hit
  · exact (show false ∈ ({false}ᶜ : Set Bool) by rw [full]; trivial) rfl
abbrev IndiscreteDiagonalNeedNotBeGDelta := problem_10_1_115_c

theorem problem_10_1_116 :
    letI : TopologicalSpace ℕ := .cofinite
    CompactSpace ℕ ∧ T1Space ℕ ∧ IsGδ (diagonal ℕ) ∧ ¬ PseudoMetrizableSpace ℕ := by
  letI : TopologicalSpace ℕ := .cofinite
  haveI := p067_l08 ℕ
  exact ⟨isCompact_univ_iff.mp (problem_5_4_14 _), inferInstance,
    by simpa using (to_countable (diagonal ℕ)ᶜ).isGδ_compl,
    fun compatible => p067_l26 ℕ inferInstance⟩
abbrev CofiniteGDeltaDiagonalDoesNotSuffice := problem_10_1_116

end Wilansky.TopologyForAnalysis.Chapter10
