import Zorich.MathematicalAnalysis2.Chapter10.LocallyBoundedPartials

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set

universe u
variable {K : Type*} [RCLike K] {E Y Z : Type u} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]
  {x : E} {f g : E → Y}

-- PDF 102:40–45. For the induction keep a local representative
-- at each intermediate order. The final tangent need only exist
-- at x itself. An index n records n+1 differentiations.
def byStages (K : Type*) [RCLike K] [NormedSpace K E] (x : E) :
    ℕ → ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace K Y], (E → Y) → Prop
  | 0, _, _, _, f => definition_10_3_1 univ f x K
  | n + 1, Y, _, _, f =>
    ∃ D : E → continuousLinearSubspace K E Y,
      (∀ᶠ y in 𝓝 x, definition_10_3_2 univ f y (D y)) ∧ byStages K x n D

-- The operator multiplying each new derivative is continuous
-- by the composition norm estimate of §10.2.
def composeAfter (E : Type u) [NormedAddCommGroup E] [NormedSpace K E]
    (L : continuousLinearSubspace K Y Z) :
    continuousLinearSubspace K (continuousLinearSubspace K E Y) (continuousLinearSubspace K E Z) :=
  let T : continuousLinearSubspace K E Y →ₗ[K] continuousLinearSubspace K E Z :=
    { toFun := composeContinuousLinear L
      map_add' := fun A B => Subtype.ext (LinearMap.ext fun h => map_add L.val (A.val h) (B.val h))
      map_smul' := fun c A => Subtype.ext (LinearMap.ext fun h => map_smul L.val c (A.val h)) }
  ⟨T, (T.mkContinuous ‖L‖ fun A => supplement_10_2_2 A L).continuous⟩

def composeBefore (Y : Type u) [NormedAddCommGroup Y] [NormedSpace K Y]
    (P : continuousLinearSubspace K E Z) :
    continuousLinearSubspace K (continuousLinearSubspace K Z Y) (continuousLinearSubspace K E Y) :=
  let T : continuousLinearSubspace K Z Y →ₗ[K] continuousLinearSubspace K E Y :=
    { toFun := fun A => composeContinuousLinear A P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ⟨T, (T.mkContinuous ‖P‖ fun A => by rw [mul_comm]; exact supplement_10_2_2 P A).continuous⟩

theorem byStages.postcompose (L : continuousLinearSubspace K Y Z) {n : ℕ}
    (regular : byStages K x n f) : byStages K x n (L.val ∘ f) := by
  induction n generalizing Y Z with
  | zero =>
    rw [byStages] at regular ⊢
    exact (example_10_3_3 isOpen_univ regular L).choose
  | succ n previous =>
    rw [byStages] at regular ⊢
    obtain ⟨D, tangent, higher⟩ := regular
    refine ⟨_, ?_, previous (composeAfter E L) higher⟩
    filter_upwards [tangent] with y derivative
    have existsDerivative : definition_10_3_1 univ f y K :=
      ⟨derivative.1, D y, derivative.2⟩
    obtain ⟨d, chain⟩ := example_10_3_3 isOpen_univ existsDerivative L
    rw [(proposition_10_3_1 existsDerivative).unique
      (differentialAt_spec existsDerivative) derivative] at chain
    have tangent := differentialAt_spec d
    rw [chain] at tangent
    exact tangent

theorem byStages.add {n : ℕ} (first : byStages K x n f) (second : byStages K x n g) :
    byStages K x n (f + g) := by
  induction n generalizing Y with
  | zero =>
    rw [byStages] at first second ⊢
    simpa only [one_smul] using
      (p080_l03 isOpen_univ (mem_univ x) first second 1 1).choose
  | succ n previous =>
    rw [byStages] at first second ⊢
    obtain ⟨A, left, higherLeft⟩ := first
    obtain ⟨B, right, higherRight⟩ := second
    refine ⟨A + B, ?_, previous higherLeft higherRight⟩
    filter_upwards [left, right] with y first second
    obtain ⟨inside, α, equation, small⟩ := first
    obtain ⟨_, β, other, smallOther⟩ := second
    refine ⟨inside, fun h => α h + β h, ?_, small.add smallOther⟩
    intro h member
    change f (y + h) + g (y + h) - (f y + g y) =
      (A y).val h + (B y).val h + (α h + β h)
    rw [add_sub_add_comm, equation h member, other h member, add_add_add_comm]

theorem byStages.zero (K : Type*) [RCLike K] [NormedSpace K E] [NormedSpace K Y] (n : ℕ) :
    byStages K x n (0 : E → Y) := by
  induction n generalizing Y with
  | zero =>
    rw [byStages]
    exact (example_10_3_2 (0 : continuousLinearSubspace K E Y) x).choose
  | succ n previous =>
    rw [byStages]
    refine ⟨0, Eventually.of_forall fun y => ?_, previous⟩
    obtain ⟨d, zero⟩ := example_10_3_2 (0 : continuousLinearSubspace K E Y) y
    have tangent := differentialAt_spec d
    rw [zero] at tangent
    exact tangent

-- Recover the natural domains of Definition 1 by uniqueness
-- of each successive tangent on the common neighborhood.
theorem byStages.domain {U : Set E} {F : E → Y} (j n : ℕ)
    {g : E → (derivativeRange K E Y j).carrier}
    (regular : byStages K x n g) (near : (definition_10_5_1 K U F j).domain ∈ 𝓝 x)
    (same : g =ᶠ[𝓝 x] (definition_10_5_1 K U F j).representative) :
    x ∈ (definition_10_5_1 K U F (j + n + 1)).domain := by
  induction n generalizing j with
  | zero =>
    rw [byStages] at regular
    have derivative := localTangent (differentialAt_spec regular) near same
    exact ⟨derivative.1, _, derivative.2⟩
  | succ n previous =>
    rw [byStages] at regular
    obtain ⟨D, derivatives, higher⟩ := regular
    have step : ∀ᶠ y in 𝓝 x, y ∈ (definition_10_5_1 K U F (j + 1)).domain ∧
        D y = (definition_10_5_1 K U F (j + 1)).representative y := by
      filter_upwards [derivatives, eventually_eventually_nhds.mpr near,
        eventually_eventually_nhds.mpr same] with y derivative around agrees
      have tangent := localTangent derivative around agrees
      have member : y ∈ (definition_10_5_1 K U F (j + 1)).domain :=
        ⟨tangent.1, _, tangent.2⟩
      exact ⟨member, (formula_10_60 K U F j member).2 _ tangent⟩
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact previous (j + 1) higher (step.mono fun _ h => h.1) (step.mono fun _ h => h.2)

end
end Zorich.MathematicalAnalysis2.Chapter10
