import Zorich.MathematicalAnalysis2.Chapter10.ImplicitTranslation
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Zorich.MathematicalAnalysis2.Chapter10.SumOfPartialDifferentials

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 114:38–41. The binary product form of Proposition 3
-- of §10.3. Keep x fixed and restrict the expansion to (0,k).
-- In the maximum norm on X × Y this preserves the size of k.
theorem secondPartialOfImplicitExpansion {p : X × Y}
    (derivative : ∀ q ∈ implicitRectangle p α β,
      definition_10_3_2 (implicitRectangle p α β) F q (textbookOperator (D q)))
    {x : X} (first : x ∈ ball p.1 α) {y : Y} (second : y ∈ ball p.2 β) :
    definition_10_3_2 (ball p.2 β) (fun u => F (x,u)) y
      (textbookOperator (secondPartialOperator (D (x,y)))) := by
  obtain ⟨inside, remainder, expansion⟩ := derivative (x,y) ⟨first, second⟩
  refine ⟨by rw [isOpen_ball.interior_eq]; exact second, fun k => remainder (0,k), ?_, ?_⟩
  · intro k member
    have shifted : (x,y) + (0,k) = (x, y + k) := by simp
    have admissible : (x,y) + (0,k) ∈ implicitRectangle p α β := by
      rw [shifted]
      exact ⟨first, member⟩
    have value := expansion.1 (0,k) admissible
    rw [shifted] at value
    exact value
  · have axis : Tendsto (fun k : Y => ((0 : X),k)) (𝓝 0) (𝓝 0) :=
      (show Continuous (fun k : Y => ((0 : X),k)) from continuous_const.prodMk continuous_id).tendsto 0
    have small := (remainderLittleONhds inside expansion).comp_tendsto axis
    apply Asymptotics.IsLittleO.of_bound
    intro ε positive
    filter_upwards [mem_nhdsWithin_of_mem_nhds (small.bound positive)] with k bound
    simpa [Prod.norm_def] using bound

theorem ImplicitHypotheses.secondPartial {p : X × Y}
    (data : ImplicitHypotheses p α β F D)
    {x : X} (first : x ∈ ball p.1 α) {y : Y} (second : y ∈ ball p.2 β) :
    definition_10_3_2 (ball p.2 β) (fun u => F (x,u)) y
      (textbookOperator (secondPartialOperator (D (x,y)))) :=
  secondPartialOfImplicitExpansion data.derivative first second

-- PDF 116:28–45. The construction after translation uses
-- only continuity of the second partial derivative at zero.
-- Keeping these data separate allows step 5 to be repeated
-- at a nearby zero without assuming continuity of the full
-- derivative there.
structure ImplicitIterationData (α β : ℝ) (F : X × Y → Z)
    (D : X × Y → (X × Y) →L[K] Z) : Prop where
  firstRadius : 0 < α
  secondRadius : 0 < β
  vanishes : F 0 = 0
  continuous : ContinuousAt F 0
  derivative : ∀ q ∈ implicitRectangle 0 α β,
    definition_10_3_2 (implicitRectangle 0 α β) F q (textbookOperator (D q))
  secondPartialContinuous : ContinuousAt (fun q => secondPartialOperator (D q)) 0
  invertible : secondPartialOperator (D 0) ∈ invertibleOperators K Y Z

theorem ImplicitIterationData.secondPartial (data : ImplicitIterationData α β F D)
    {x : X} (first : x ∈ ball (0 : X) α) {y : Y} (second : y ∈ ball (0 : Y) β) :
    definition_10_3_2 (ball (0 : Y) β) (fun u => F (x,u)) y
      (textbookOperator (secondPartialOperator (D (x,y)))) :=
  secondPartialOfImplicitExpansion data.derivative first second

end
end Zorich.MathematicalAnalysis2.Chapter10
