import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentialsByOrder
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousPartialsCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set
open scoped ENNReal

universe u
variable {K : Type*} [RCLike K] {E Y Z : Type u} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]

section LinearOperations
variable {U : Set E} {f g : E → Y}

-- PDF 102:46–58. Restricting a linear operator to a coordinate
-- and composing with a projection are fixed continuous linear
-- operations. Differentiation passes through them by §10.3.
theorem continuousStages.postcompose (domain : IsOpen U) (L : continuousLinearSubspace K Y Z)
    {n : ℕ} (regular : continuousStages K U n f) : continuousStages K U n (L.val ∘ f) := by
  induction n generalizing Y Z with
  | zero =>
    rw [continuousStages] at regular ⊢
    exact (show Continuous L.val from L.property).comp_continuousOn regular
  | succ n previous =>
    rw [continuousStages] at regular ⊢
    obtain ⟨D, tangent, higher⟩ := regular
    refine ⟨_, ?_, previous (composeAfter E L) higher⟩
    intro x point
    have derivative := tangent x point
    have d : definition_10_3_1 U f x K := ⟨derivative.1, D x, derivative.2⟩
    obtain ⟨composite, chain⟩ := example_10_3_3 domain d L
    have value := differentialAt_spec composite
    rw [chain, (proposition_10_3_1 d).unique (differentialAt_spec d) derivative] at value
    exact value

theorem continuousStages.add {n : ℕ} (first : continuousStages K U n f)
    (second : continuousStages K U n g) : continuousStages K U n (f + g) := by
  induction n generalizing Y with
  | zero =>
    rw [continuousStages] at first second ⊢
    exact first.add second
  | succ n previous =>
    rw [continuousStages] at first second ⊢
    obtain ⟨A, left, higherLeft⟩ := first
    obtain ⟨B, right, higherRight⟩ := second
    refine ⟨A + B, ?_, previous higherLeft higherRight⟩
    intro x point
    obtain ⟨inside, α, equation, small⟩ := left x point
    obtain ⟨_, β, other, smallOther⟩ := right x point
    refine ⟨inside, fun h => α h + β h, ?_, small.add smallOther⟩
    intro h member
    change f (x + h) + g (x + h) - (f x + g x) =
      (A x).val h + (B x).val h + (α h + β h)
    rw [add_sub_add_comm, equation h member, other h member, add_add_add_comm]

theorem continuousStages.zero (K : Type*) [RCLike K] [NormedSpace K E] [NormedSpace K Y]
    (domain : IsOpen U) (n : ℕ) : continuousStages K U n (0 : E → Y) := by
  induction n generalizing Y with
  | zero => rw [continuousStages]; exact continuousOn_const
  | succ n previous =>
    rw [continuousStages]
    refine ⟨0, fun x point => ?_, previous⟩
    obtain ⟨d, zero⟩ := example_10_3_2 (0 : continuousLinearSubspace K E Y) x
    have tangent := differentialAt_spec d
    rw [zero] at tangent
    exact localTangent tangent (domain.mem_nhds point) EventuallyEq.rfl

end LinearOperations

variable {m : ℕ} {X : Fin m → Type u}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (PiLp p X)} {f : PiLp p X → Y}

-- The ith partial is the restriction of the total derivative to
-- the ith axis. The restriction map is continuous by (10.28).
theorem restrictStagesToAxes (domain : IsOpen U) (n : ℕ)
    (regular : continuousStages K U (n + 1) f) :
    ∃ P : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y,
      hasPartialDerivativesOn U f P ∧ ∀ i, continuousStages K U n (P i) := by
  rw [continuousStages] at regular
  obtain ⟨D, tangent, higher⟩ := regular
  let axis (i : Fin m) : continuousLinearSubspace K (X i) (PiLp p X) :=
    ⟨(WithLp.linearEquiv p K (∀ i, X i)).symm.toLinearMap.comp (LinearMap.single K X i),
      (show Isometry (PiLp.single p i : X i → PiLp p X) from
        Isometry.of_dist_eq (PiLp.dist_single_same p X i)).continuous⟩
  let P := fun i => (composeBefore Y (axis i)).val ∘ D
  refine ⟨P, ?_, fun i => higher.postcompose domain (composeBefore Y (axis i))⟩
  intro i x point
  have derivative := tangent x point
  have d : definition_10_3_1 U f x K := ⟨derivative.1, D x, derivative.2⟩
  obtain ⟨part, restriction⟩ := proposition_10_3_3 d i
  have same : definition_10_3_4 part = P i x := by
    apply Subtype.ext
    rw [restriction, p088_l07, (proposition_10_3_1 d).unique (differentialAt_spec d) derivative]
    rfl
  rw [← same]
  exact differentialAt_spec part

-- Conversely reconstruct the total differential as the sum of
-- the partials composed with the corresponding projections.
theorem combineContinuousStages (domain : IsOpen U)
    {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}
    {n : ℕ} (higher : ∀ i, continuousStages K U n (D i)) :
    continuousStages K U n (p095_l32 D) := by
  let projection (i : Fin m) : continuousLinearSubspace K (PiLp p X) (X i) :=
    ⟨{ toFun := fun h => h i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, PiLp.continuous_apply p X i⟩
  let term (i : Fin m) := (composeBefore Y (projection i)).val ∘ D i
  have each (i : Fin m) : continuousStages K U n (term i) :=
    (higher i).postcompose domain _
  have summed (s : Finset (Fin m)) : continuousStages K U n (∑ i ∈ s, term i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact continuousStages.zero K domain n
    | @insert i s fresh previous =>
      rw [Finset.sum_insert fresh]
      exact (each i).add previous
  have combined : p095_l32 D = ∑ i, term i := by
    funext y
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rw [Finset.sum_apply, Submodule.coe_sum, LinearMap.sum_apply]
    rfl
  rw [combined]
  exact summed _

-- The first step is the corollary of Example 2 and Theorem 2
-- of §10.4. At higher orders use the two linear operations above.
theorem continuousStagesOnProduct (domain : IsOpen U) (n : ℕ) :
    continuousStages K U (n + 1) f ↔
      ∃ D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y,
        hasPartialDerivativesOn U f D ∧ ∀ i, continuousStages K U n (D i) := by
  cases n with
  | zero =>
    rw [firstContinuousStage domain, corollary_10_4_2 domain]
    simp only [continuousStages]
  | succ n =>
    refine ⟨restrictStagesToAxes domain _, ?_⟩
    rintro ⟨D, partials, higher⟩
    rw [continuousStages]
    refine ⟨p095_l32 D, ?_, combineContinuousStages domain higher⟩
    intro x point
    exact (theorem_10_4_2 (domain.mem_nhds point) partials
      (fun i => (higher i).continuous x point)).2

end
end Zorich.MathematicalAnalysis2.Chapter10
