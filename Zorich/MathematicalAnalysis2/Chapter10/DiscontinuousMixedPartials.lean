import Zorich.MathematicalAnalysis2.Chapter10.OscillatingSecondDerivative
import Zorich.MathematicalAnalysis2.Chapter10.MixedDirectionsAtPoint
import Zorich.MathematicalAnalysis2.Chapter10.LinearPostcomposition
import Zorich.MathematicalAnalysis2.Chapter10.SuccessiveVectorDerivatives

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Set Topology

-- PDF 103:22–25. When the second differential exists, evaluate
-- it first on the two coordinate vectors and then in reverse order.
theorem mixedPartialsAtSecondDifferential {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (domain : IsOpen U) (twice : z ∈ (definition_10_5_1 ℝ U f 2).domain) :
    let V := interior (definition_10_5_1 ℝ U f 1).domain
    ∃ value, definition_10_5_2 V (directionalRepresentative U f (0, 1)) z (1, 0) value ∧
      definition_10_5_2 V (directionalRepresentative U f (1, 0)) z (0, 1) value := by
  refine ⟨_, p099_l33 domain twice (1, 0) (0, 1), ?_⟩
  rw [p101_l03 ℝ twice (1, 0) (0, 1)]
  exact p099_l33 domain twice (0, 1) (1, 0)

def coordinateSum : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ :=
  ⟨LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, continuous_fst.add continuous_snd⟩

-- Pull a numerical function g back along x+y. The chain rule gives
-- g′(x+y) times the coordinate sum as the linear part.
theorem derivativeAlongSum {g : ℝ → ℝ} {z : ℝ × ℝ} {v : ℝ}
    (slope : HasDerivAt g v (coordinateSum.val z)) :
    ∃ d : definition_10_3_1 univ (g ∘ coordinateSum.val) z ℝ,
      differentialAt d = v • coordinateSum := by
  let s := coordinateSum.val z
  have expansion : formula_10_31 univ g s (velocityOperator v)
      (fun t => g (s + t) - g s - t • v) :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (hasDerivAt_iff_isLittleO_nhds_zero.mp slope).mono nhdsWithin_le_nhds⟩
  obtain ⟨second, operator⟩ := differentialOfExpansion (by simp) expansion
  obtain ⟨first, linear⟩ := example_10_3_2 coordinateSum z
  have maps : MapsTo coordinateSum.val univ univ := fun _ _ => mem_univ _
  obtain ⟨d, chain⟩ := p080_l10 isOpen_univ isOpen_univ maps (mem_univ z) first second
  refine ⟨d, ?_⟩
  rw [chain, operator, linear]
  exact Subtype.ext (LinearMap.ext fun h => mul_comm (coordinateSum.val h) v)

-- Its derivative mapping is itself a fixed linear image of
-- g′(x+y). Thus g″ gives a second differential without a
-- continuity assumption on g″.
theorem twiceAlongSum (z : ℝ × ℝ) :
    z ∈ (definition_10_5_1 ℝ univ (oscillatingQuartic ∘ coordinateSum.val) 2).domain := by
  let F := definition_10_5_1 ℝ univ (oscillatingQuartic ∘ coordinateSum.val) 1
  have first (w : ℝ × ℝ) : w ∈ F.domain ∧
      F.representative w = oscillatingSlope (coordinateSum.val w) • coordinateSum := by
    obtain ⟨d, value⟩ := derivativeAlongSum (z := w) (oscillatingQuarticDerivative _)
    exact ⟨d, (firstDifferentialOperator d).trans value⟩
  have whole : F.domain = univ := eq_univ_of_forall fun w => (first w).1
  have same : F.representative =
      (velocityOperator coordinateSum).val ∘ (oscillatingSlope ∘ coordinateSum.val) :=
    funext fun w => (first w).2
  obtain ⟨slope, _⟩ := derivativeAlongSum (z := z) (oscillatingSlopeDerivative _)
  obtain ⟨d, _⟩ := example_10_3_3 isOpen_univ slope (velocityOperator coordinateSum)
  change definition_10_3_1 F.domain F.representative z ℝ
  rw [whole, same]
  exact d

-- In both coordinate directions the increment of the argument is t.
private theorem bothDirections {g : ℝ → ℝ} {v : ℝ} {z : ℝ × ℝ}
    (slope : HasDerivAt g v (coordinateSum.val z)) :
    definition_10_5_2 univ (g ∘ coordinateSum.val) z (1, 0) v ∧
      definition_10_5_2 univ (g ∘ coordinateSum.val) z (0, 1) v := by
  obtain ⟨d, value⟩ := derivativeAlongSum (z := z) slope
  have one (h : ℝ × ℝ) (unit : coordinateSum.val h = 1) :
      definition_10_5_2 univ (g ∘ coordinateSum.val) z h v := by
    have result := formula_10_62 isOpen_univ d h
    rw [value] at result
    change definition_10_5_2 _ _ _ _ (v * coordinateSum.val h) at result
    rwa [unit, mul_one] at result
  exact ⟨one (1, 0) (add_zero 1), one (0, 1) (zero_add 1)⟩

-- A single field gives both mixed derivatives, but it fails
-- continuity at the origin already along the horizontal line.
theorem exercise_10_5_3_c :
    let f := oscillatingQuartic ∘ coordinateSum.val
    let first := oscillatingSlope ∘ coordinateSum.val
    let mixed := oscillatingSecond ∘ coordinateSum.val
    (0 : ℝ × ℝ) ∈ (definition_10_5_1 ℝ univ f 2).domain ∧
    (∀ z, definition_10_5_2 univ f z (1, 0) (first z) ∧
      definition_10_5_2 univ f z (0, 1) (first z) ∧
      definition_10_5_2 univ first z (1, 0) (mixed z) ∧
      definition_10_5_2 univ first z (0, 1) (mixed z)) ∧
    ¬ ContinuousAt mixed 0 := by
  intro _ _ mixed
  refine ⟨twiceAlongSum 0, ?_, ?_⟩
  · intro z
    have first := bothDirections (z := z) (oscillatingQuarticDerivative _)
    exact ⟨first.1, first.2, bothDirections (z := z) (oscillatingSlopeDerivative _)⟩
  intro continuous
  have axis : ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have along : ContinuousAt (fun t : ℝ => mixed (t, 0)) 0 :=
    continuous.tendsto.comp axis.tendsto
  have identity : (fun t : ℝ => mixed (t, 0)) = oscillatingSecond := by
    funext t
    change oscillatingSecond (t + 0) = _
    rw [add_zero]
  exact oscillatingSecondNotContinuous (identity ▸ along)

abbrev SecondDifferentialWithDiscontinuousMixedPartials := exercise_10_5_3_c

end
end Zorich.MathematicalAnalysis2.Chapter10
