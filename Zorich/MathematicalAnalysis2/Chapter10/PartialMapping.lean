import Zorich.MathematicalAnalysis2.Chapter10.FromProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {m : ℕ} {X : Fin m → Type*} {Y : Type*} {p : ℝ≥0∞} (f : PiLp p X → Y)

-- PDF 87:29–34. In the finite product the components of x are
-- exactly the arguments of the corresponding function of m variables.
def evaluateOnComponents (x : ∀ i, X i) : Y := f (WithLp.toLp p x)

theorem formula_10_43 (x : PiLp p X) : f x = evaluateOnComponents f x.ofLp := rfl

variable [∀ i, NormedAddCommGroup (X i)] (a : PiLp p X) (i : Fin m)

-- Insert u in slot i. The displacement vanishes outside slot i.
def coordinateSlice (u : X i) : PiLp p X := a + PiLp.single p i (u - a i)

theorem coordinateSliceAtBase : coordinateSlice a i (a i) = a := by
  simp [coordinateSlice]

variable [Fact (1 ≤ p)]

theorem coordinateSliceIsometry : Isometry (coordinateSlice a i) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [coordinateSlice, coordinateSlice, dist_add_left, PiLp.dist_single_same, dist_sub_right]

-- PDF 87:39. Take the full inverse image of U along this slice.
def partialDomain (U : Set (PiLp p X)) (a : PiLp p X) (i : Fin m) : Set (X i) :=
  coordinateSlice a i ⁻¹' U

theorem p087_l39 {U : Set (PiLp p X)} (openU : IsOpen U) (point : a ∈ U) :
    IsOpen (partialDomain U a i) ∧ a i ∈ partialDomain U a i := by
  refine ⟨openU.preimage (coordinateSliceIsometry a i).continuous, ?_⟩
  change coordinateSlice a i (a i) ∈ U
  rwa [coordinateSliceAtBase]

-- PDF 87:40–41. As with (10.31), only values on the stated domain
-- enter the definition of the partial differential.
def definition_10_3_3 (u : X i) : Y := f (coordinateSlice a i u)

-- PDF 87:35–38. This is exactly the function obtained by fixing
-- every variable other than the ith one at its value at a.
omit [Fact (1 ≤ p)] in
theorem formula_10_44 (u : X i) :
    definition_10_3_3 f a i u = evaluateOnComponents f (Function.update a.ofLp i u) := by
  rw [definition_10_3_3, formula_10_43 f]
  apply congrArg (evaluateOnComponents f)
  funext j
  by_cases same : j = i
  · subst j
    simp [coordinateSlice]
  simp [coordinateSlice, same]

abbrev EvaluationInProductCoordinates := @formula_10_43
abbrev FixAllOtherArguments := @formula_10_44
abbrev NeighborhoodForPartialMapping := @p087_l39
abbrev PartialMapping := @definition_10_3_3

end
end Zorich.MathematicalAnalysis2.Chapter10
