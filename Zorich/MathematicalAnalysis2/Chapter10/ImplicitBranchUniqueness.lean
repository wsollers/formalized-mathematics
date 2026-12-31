import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology

-- PDF 121:64–69. Use the graph conclusion of the implicit function
-- theorem on U × V. The competing branch g need not map its whole
-- domain into V. Continuity at x₀ puts its nearby values there.
theorem exercise_10_7_1_a {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Z]
    {F : X × Y → Z} {x₀ : X} {y₀ : Y} {U W : Set X} {V : Set Y} {f g : X → Y}
    (parameters : U ∈ 𝓝 x₀) (values : V ∈ 𝓝 y₀)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (domain : W ∈ 𝓝 x₀) (through : y₀ = g x₀)
    (solution : ∀ x ∈ W, F (x,g x) = 0) (continuous : ContinuousWithinAt g W x₀) :
    ∃ N ∈ 𝓝 x₀, N ⊆ U ∩ W ∧ EqOn f g N := by
  have atCenter : ContinuousAt g x₀ := continuous.continuousAt domain
  have near : g ⁻¹' V ∈ 𝓝 x₀ := atCenter.preimage_mem_nhds (through ▸ values)
  refine ⟨(U ∩ W) ∩ g ⁻¹' V, inter_mem (inter_mem parameters domain) near,
    inter_subset_left, ?_⟩
  intro x member
  have inRange : g x ∈ V := member.2
  exact ((graph x member.1.1 (g x) inRange).mp (solution x member.1.2)).symm

abbrev LocalUniquenessOfContinuousImplicitBranch := @exercise_10_7_1_a

end Zorich.MathematicalAnalysis2.Chapter10
