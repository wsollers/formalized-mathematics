import Zorich.MathematicalAnalysis2.Chapter10.InitialDescentGraph
import Zorich.MathematicalAnalysis2.Chapter10.DescentTrackParameter
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {g b z : ℝ}

-- PDF 112:50–52. The parametrized time agrees with (10.85)
-- when the graph can be parametrized by its depth.
def graphAsDescentTrack (f : differentiableCurves 0 b) : descentTrack :=
  fun x => (x, curveIntegrand f.val.1 x)

theorem graphTrackRegularity (ordered : 0 < b) (f : differentiableCurves 0 b) :
    ContDiffOn ℝ 1 (graphAsDescentTrack f) (Icc 0 b) ∧
      ∀ x ∈ Icc 0 b, derivWithin (graphAsDescentTrack f) (Icc 0 b) x =
        (1, curveIntegrand f.val.2 x) := by
  have derivative (x : ℝ) (member : x ∈ Icc 0 b) :
      HasDerivWithinAt (graphAsDescentTrack f) (1, curveIntegrand f.val.2 x) (Icc 0 b) x := by
    rw [curveIntegrandAt _ member]
    exact (hasDerivWithinAt_id x _).prodMk (f.property ⟨x, member⟩)
  have value (x : ℝ) (member : x ∈ Icc 0 b) :=
    (derivative x member).derivWithin (uniqueDiffOn_Icc ordered x member)
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc ordered)).mpr
    ⟨fun x hx => (derivative x hx).differentiableWithinAt, ?_⟩, value⟩
  have continuous : ContinuousOn (fun x => ((1 : ℝ), curveIntegrand f.val.2 x)) (Icc 0 b) :=
    continuousOn_const.prodMk (curveIntegrandContinuous f.val.2)
  exact continuous.congr (fun x hx => value x hx)

theorem graphTrackTime (gravity : 0 < g) (ordered : 0 < b) (f : differentiableCurves 0 b) :
    AdmissibleDescent g 0 b (graphAsDescentTrack f) ∧
      descentTrackTime g 0 b (graphAsDescentTrack f) = travelTime g f := by
  obtain ⟨smooth, slope⟩ := graphTrackRegularity ordered f
  obtain ⟨integrable, time⟩ := formula_10_85 gravity ordered f
  have same : EqOn (descentTimeElement g (graphAsDescentTrack f))
      (fun x => derivWithin (descentArc f) (Icc 0 b) x / Real.sqrt (2 * g * x)) (uIoo 0 b) := by
    rw [uIoo_of_le ordered.le]
    intro x member
    have inside := Ioo_subset_Icc_self member
    rw [descentTimeElement, ← derivWithin_of_mem_nhds (Icc_mem_nhds member.1 member.2),
      slope x inside]
    simp only [one_pow, (descentArcDerivative f inside).derivWithin
      (uniqueDiffOn_Icc ordered x inside)]
    rfl
  refine ⟨⟨smooth.continuousOn, fun _ hx => hx.1, ?_, integrable.congr_uIoo same.symm⟩,
    (intervalIntegral.integral_congr_uIoo same).trans time⟩
  exact ⟨∅, finite_empty, fun x hx _ => ⟨hx.1,
    smooth.contDiffAt (Icc_mem_nhds hx.1 hx.2)⟩⟩

theorem initialTrackAgrees (member : z ∈ Icc 0 b) (f : differentiableCurves 0 b) :
    EqOn (graphAsDescentTrack (initialDescentGraph member.2 f)) (graphAsDescentTrack f) (Icc 0 z) :=
  fun _ hx => Prod.ext rfl (initialCurveValue member.2 f.val.1 hx)

end
end Zorich.MathematicalAnalysis2.Chapter10
