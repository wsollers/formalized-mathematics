import Wilansky.TopologyForAnalysis.Chapter09.Transfers
import Wilansky.TopologyForAnalysis.Chapter08.CechComplete
import Mathlib.Topology.GDelta.MetrizableSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology TopologicalSpace Chapter02 Chapter04

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {S : Set X}

def problem_9_1_115_def (X : Type*) [PseudoMetricSpace X] :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsComplete V
abbrev LocallyComplete := problem_9_1_115_def

theorem problem_9_1_115_open (locality : LocallyComplete X) (opened : IsOpen S) :
    LocallyComplete S := by
  intro point U near
  obtain ⟨V, around, inside⟩ := (mem_nhds_subtype S point U).mp near
  obtain ⟨K, neighborhood, smaller, complete⟩ := locality point.val _
    (inter_mem around (opened.mem_nhds point.property))
  refine ⟨Subtype.val ⁻¹' K, continuous_subtype_val.continuousAt.preimage_mem_nhds neighborhood,
    fun _ member => inside (smaller member).1, Subtype.isComplete_iff.mpr ?_⟩
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact smaller.trans inter_subset_right)]
  exact complete
abbrev OpenLocalCompleteness := @problem_9_1_115_open

theorem problem_9_1_115_closed (locality : LocallyComplete X) (closed : IsClosed S) :
    LocallyComplete S := by
  intro point U near
  obtain ⟨V, around, inside⟩ := (mem_nhds_subtype S point U).mp near
  obtain ⟨K, neighborhood, smaller, complete⟩ := locality point.val V around
  refine ⟨Subtype.val ⁻¹' K, continuous_subtype_val.continuousAt.preimage_mem_nhds neighborhood,
    fun _ member => inside (smaller member), Subtype.isComplete_iff.mpr ?_⟩
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  intro F small supported
  have belongs := le_principal_iff.mp supported
  obtain ⟨x, member, limit⟩ := complete F small
    (le_principal_iff.mpr (mem_of_superset belongs inter_subset_left))
  haveI := small.1
  exact ⟨x, ⟨member, closed.mem_of_tendsto (tendsto_id.mono_left limit)
    (mem_of_superset belongs inter_subset_right)⟩, limit⟩
abbrev ClosedLocalCompleteness := @problem_9_1_115_closed

theorem problem_9_1_115_complete [CompleteSpace X] : LocallyComplete X := by
  intro x U near
  obtain ⟨K, around, closed, inside⟩ := exists_mem_nhds_isClosed_subset near
  exact ⟨K, around, inside, closed.isComplete⟩
abbrev CompleteImpliesLocallyComplete := @problem_9_1_115_complete

theorem localIsometricImage {f : X → Y} (preserves : Isometry f) (injective : Function.Injective f)
    (locality : LocallyComplete X) : LocallyComplete (range f) := by
  let change : X ≃ᵢ range f :=
    { toEquiv := Equiv.ofInjective f injective
      isometry_toFun := fun _ _ => preserves _ _ }
  intro point U near
  obtain ⟨x, rfl⟩ := change.surjective point
  obtain ⟨K, around, inside, complete⟩ := locality x _ (change.continuous.continuousAt.preimage_mem_nhds near)
  exact ⟨_, change.toHomeomorph.isOpenMap.image_mem_nhds around, image_subset_iff.mpr inside,
    (isComplete_image_iff change.isometry.isUniformInducing).mpr complete⟩

theorem problem_9_1_116 {M : Type*} [MetricSpace M] {S : Set M}
    (dense : Dense S) (locality : LocallyComplete S) : IsOpen S := by
  apply isOpen_iff_mem_nhds.mpr
  intro x member
  let point : S := ⟨x, member⟩
  obtain ⟨K, near, _, complete⟩ := locality point univ univ_mem
  obtain ⟨V, around, inside⟩ := (mem_nhds_subtype S point K).mp near
  obtain ⟨U, smaller, opened, contains⟩ := mem_nhds_iff.mp around
  apply mem_of_superset (opened.mem_nhds contains)
  have closed := (Subtype.isComplete_iff.mp complete).isClosed
  intro y belongs
  have image : y ∈ Subtype.val '' K := by
    apply closed.closure_subset
    exact closure_mono (show U ∩ S ⊆ Subtype.val '' K from
      fun z selected => ⟨⟨z, selected.2⟩, inside (smaller selected.1), rfl⟩)
      (opened.inter_closure ⟨belongs, dense y⟩)
  obtain ⟨z, _, rfl⟩ := image
  exact z.property
abbrev DenseLocallyCompleteMetricSubspaceOpen := @problem_9_1_116

theorem problem_9_1_117 [LocallyCompactSpace X] : LocallyComplete X := by
  intro x U near
  obtain ⟨K, around, inside, compact⟩ := local_compact_nhds near
  exact ⟨K, around, inside, compact.isComplete⟩
abbrev LocallyCompactImpliesLocallyComplete := @problem_9_1_117

abbrev problem_9_1_203_def (A : Type*) [TopologicalSpace A] := IsCompletelyPseudoMetrizableSpace A
abbrev TopologicallyComplete := problem_9_1_203_def

open Classical in
private def barrier (U : Set X) (x : X) : ℝ :=
  if _ : Uᶜ.Nonempty then Metric.infDist x Uᶜ else 1

private theorem barrierContinuous (U : Set X) : Continuous (barrier U) := by
  classical
  change Continuous (fun x => barrier U x)
  by_cases inhabited : Uᶜ.Nonempty
  · simp only [barrier, dif_pos inhabited]
    exact Metric.continuous_infDist_pt Uᶜ
  · simp only [barrier, dif_neg inhabited]
    exact continuous_const

private theorem barrierTest {U : Set X} (opened : IsOpen U) (x : X) : barrier U x ≠ 0 ↔ x ∈ U := by
  classical
  by_cases inhabited : Uᶜ.Nonempty
  · simp only [barrier, dif_pos inhabited, ← opened.isClosed_compl.mem_iff_infDist_zero inhabited,
      ne_eq, mem_compl_iff, not_not]
  · have member : x ∈ U := by by_contra absent; exact inhabited ⟨x, absent⟩
    simp [barrier, inhabited, member]

theorem problem_9_1_204 [CompleteSpace X] (delta : IsGδ S) : TopologicallyComplete S := by
  obtain ⟨U, opened, formula⟩ := isGδ_iff_eq_iInter_nat.mp delta
  have nonzero (x : S) (n : ℕ) : barrier (U n) x.val ≠ 0 :=
    (barrierTest (opened n) _).mpr (mem_iInter.mp (formula ▸ x.property) n)
  let graph : S → X × (ℕ → ℝ) := fun x => (x.val, fun n => (barrier (U n) x.val)⁻¹)
  have continuousGraph : Continuous graph := continuous_subtype_val.prodMk (continuous_pi fun n =>
    ((barrierContinuous _).comp continuous_subtype_val).inv₀ fun x => nonzero x n)
  have embedding : IsEmbedding graph := IsEmbedding.of_comp continuousGraph continuous_fst
    IsEmbedding.subtypeVal
  have equality : range graph = ⋂ n, {p : X × (ℕ → ℝ) | barrier (U n) p.1 * p.2 n = 1} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · rintro ⟨x, rfl⟩ n
      exact mul_inv_cancel₀ (nonzero x n)
    · intro eq
      have member : p.1 ∈ S := by
        rw [formula]
        exact mem_iInter.mpr fun n => (barrierTest (opened n) _).mp
          (left_ne_zero_of_mul_eq_one (eq n))
      exact ⟨⟨p.1, member⟩, Prod.ext rfl (funext fun n => inv_eq_of_mul_eq_one_right (eq n))⟩
  have closed : IsClosed (range graph) := by
    rw [equality]
    exact isClosed_iInter fun n => isClosed_eq
      (((barrierContinuous _).comp continuous_fst).mul ((continuous_apply n).comp continuous_snd))
      continuous_const
  exact (show IsClosedEmbedding graph from ⟨embedding, closed⟩).IsCompletelyPseudoMetrizableSpace
abbrev CountableOpenIntersectionCompletelySemimetrizable := @problem_9_1_204

theorem problem_9_1_203 [CompleteSpace X] (opened : IsOpen S) : TopologicallyComplete S :=
  problem_9_1_204 opened.isGδ
abbrev OpenSubspaceCompletelySemimetrizable := @problem_9_1_203

theorem problem_9_1_205_complement : IsGδ ((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ) := by
  rw [show range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q:ℝ)} by ext; simp, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun _ => isClosed_singleton.isOpen_compl
abbrev RationalLineCountableClosedUnion := problem_9_1_205_complement

theorem problem_9_1_205 : TopologicallyComplete (↥((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ)) :=
  problem_9_1_204 problem_9_1_205_complement
abbrev IrrationalLineTopologicallyComplete := problem_9_1_205

end Wilansky.TopologyForAnalysis.Chapter09
