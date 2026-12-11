import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Definitions
import Kaplansky.SetTheoryAndMetricSpaces.Section4_2.Exercises
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set
universe u v

theorem exercise_10 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (e : α ≃ β) :
    (∃ f : ℝ → ℝ, Continuous f ∧ ¬IsOpenMap f) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ ¬IsClosedMap f) ∧
    (∃ m : MetricSpace (ULift.{0} ℝ),
      @IsOpenMap ℝ (ULift.{0} ℝ) inferInstance m.toUniformSpace.toTopologicalSpace ULift.up ∧
      @IsClosedMap ℝ (ULift.{0} ℝ) inferInstance m.toUniformSpace.toTopologicalSpace ULift.up ∧
      ¬@Continuous ℝ (ULift.{0} ℝ) inferInstance m.toUniformSpace.toTopologicalSpace ULift.up) ∧
    (IsOpenMap e ↔ Continuous e.symm) ∧ (IsClosedMap e ↔ Continuous e.symm) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro ho
    have hh := ho univ isOpen_univ
    have he : (fun _ : ℝ => (0 : ℝ)) '' univ = {0} := by simp
    exact not_isOpen_singleton (0 : ℝ) (he ▸ hh)
  · refine ⟨Real.exp, Real.continuous_exp, ?_⟩
    intro hc
    have hh : IsClosed (Ioi (0 : ℝ)) := by simpa [Real.range_exp] using hc univ isClosed_univ
    have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp only [closure_Ioi, mem_Ici, le_refl]
    exact (lt_irrefl (0 : ℝ)) (hh.closure_subset hz)
  · obtain ⟨m, hm⟩ := Section4_1.discreteMetric (ULift.{0} ℝ)
    letI : MetricSpace (ULift.{0} ℝ) := m
    letI : TopologicalSpace (ULift.{0} ℝ) := m.toUniformSpace.toTopologicalSpace
    letI : DiscreteTopology (ULift.{0} ℝ) := Section4_2.exercise_4 _ hm
    refine ⟨m, fun U _ => isOpen_discrete _, fun F _ => isClosed_discrete _, ?_⟩
    intro hc
    have ho : IsOpen ({ULift.up (0 : ℝ)} : Set (ULift.{0} ℝ)) := isOpen_discrete _
    have hh := ho.preimage hc
    have he : ULift.up ⁻¹' ({ULift.up (0 : ℝ)} : Set (ULift.{0} ℝ)) = {0} := by ext x; simp
    exact not_isOpen_singleton (0 : ℝ) (he ▸ hh)
  · rw [continuous_def]
    constructor
    · intro h U hU
      simpa only [Equiv.image_eq_preimage_symm] using h U hU
    · intro h U hU
      simpa only [Equiv.image_eq_preimage_symm] using h U hU
  · rw [continuous_iff_isClosed]
    constructor
    · intro h F hF
      simpa only [Equiv.image_eq_preimage_symm] using h F hF
    · intro h F hF
      simpa only [Equiv.image_eq_preimage_symm] using h F hF
abbrev OpenClosedAndContinuousMaps := @exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
