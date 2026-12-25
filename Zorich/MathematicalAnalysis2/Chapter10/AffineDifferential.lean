import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAtPoint
import Mathlib.Analysis.Normed.Affine.AddTorsor

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y A B : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [MetricSpace A] [NormedAddTorsor X A] [MetricSpace B] [NormedAddTorsor Y B]
  (f : A → B) (a : A) (L : continuousLinearSubspace K X Y)

-- PDF 79:30–37. Only the differences of pairs of points are vectors.
-- As in Definition 1 the linear map is fixed at the point a.
def affineExpansion : Prop :=
  ∃ α : A → Y, (∀ x, f x -ᵥ f a = L.val (x -ᵥ a) + α x) ∧
    α =o[𝓝[≠] a] (fun x => x -ᵥ a)

-- The substitutions x = a + h and h = x − a take punctured
-- neighborhoods to punctured neighborhoods in both directions.
private theorem translateIncrement :
    Tendsto (fun h : X => h +ᵥ a) (𝓝[≠] 0) (𝓝[≠] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have cont : Continuous (fun h : X => h +ᵥ a) := continuous_id.vadd continuous_const
    simpa only [zero_vadd] using cont.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with h away
  change h +ᵥ a ≠ a
  intro same
  have zero : h = 0 := by rw [← vadd_vsub h a, same, vsub_self]
  exact away zero

private theorem recoverIncrement :
    Tendsto (fun x : A => x -ᵥ a) (𝓝[≠] a) (𝓝[≠] (0 : X)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have cont : Continuous (fun x : A => x -ᵥ a) := continuous_id.vsub continuous_const
    simpa only [vsub_self] using cont.continuousWithinAt (x := a) (s := {a}ᶜ) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with x away
  exact fun zero => away (vsub_eq_zero_iff_eq.mp zero)

-- Translate a and f(a) to the two origins. This proves equivalence
-- with the vector-space definition for the very same operator L.
theorem p079_l30 :
    affineExpansion f a L ↔
      definition_10_3_2 Set.univ (fun h : X => f (h +ᵥ a) -ᵥ f a) 0 L := by
  have increments : admissibleIncrements (Set.univ : Set X) 0 = {0}ᶜ := by
    ext h
    simp [admissibleIncrements]
  constructor
  · rintro ⟨α, equation, small⟩
    refine ⟨by simp, fun h => α (h +ᵥ a), ?_, ?_⟩
    · intro h _
      simpa only [zero_add, zero_vadd, vsub_self, sub_zero, vadd_vsub] using equation (h +ᵥ a)
    rw [increments]
    simpa only [Function.comp_def, vadd_vsub] using
      small.comp_tendsto (translateIncrement (X := X) a)
  rintro ⟨_, β, equation, small⟩
  refine ⟨fun x => β (x -ᵥ a), ?_, ?_⟩
  · intro x
    simpa only [zero_add, zero_vadd, vsub_self, sub_zero, vsub_vadd] using
      equation (x -ᵥ a) (Set.mem_univ _)
  rw [increments] at small
  exact small.comp_tendsto (recoverIncrement (X := X) a)

abbrev DifferentialInAffineCoordinates := @p079_l30

end Zorich.MathematicalAnalysis2.Chapter10
