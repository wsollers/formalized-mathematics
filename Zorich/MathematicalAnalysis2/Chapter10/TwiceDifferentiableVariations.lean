import Zorich.MathematicalAnalysis2.Chapter10.EulerLagrangeEquation
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ} {L : LagrangianPoint → ℝ}

-- A C² curve is a pair (f,v) of C¹ curves with v = f′. The
-- product norm controls exactly f, f′ and f″ in the uniform norm.
abbrev curvePair (a b : ℝ) := ↥(differentiableCurves a b) × ↥(differentiableCurves a b)

def twiceDifferentiableEndpointCurves (ordered : a ≤ b) (A B : ℝ) :
    AffineSubspace ℝ (curvePair a b) where
  carrier := {p | p.1 ∈ fixedEndpointCurves ordered A B ∧ p.2.val.1 = p.1.val.2}
  smul_vsub_vadd_mem' c := by
    intro f g k hf hg hk
    refine ⟨(fixedEndpointCurves ordered A B).smul_vsub_vadd_mem' c hf.1 hg.1 hk.1, ?_⟩
    change c • (f.2.val.1 - g.2.val.1) + k.2.val.1 =
      c • (f.1.val.2 - g.1.val.2) + k.1.val.2
    rw [hf.2, hg.2, hk.2]

-- PDF 112:35–38. Only C² tangent directions are now admissible.
-- The functional factors through the projection (f,v) ↦ f.
theorem stationaryTwiceDifferentiableVariation {p : curvePair a b} (ordered : a ≤ b)
    (smooth : definition_10_4_1 ℝ univ L)
    (fixed : p ∈ twiceDifferentiableEndpointCurves ordered A B)
    (extremum : affineExtremum (formula_10_71 a b L ∘ Prod.fst)
      (twiceDifferentiableEndpointCurves ordered A B) p)
    (h : differentiableCurves a b) (regular : twiceContinuouslyDifferentiableCurve h)
    (left : curveIntegrand h.val.1 a = 0) (right : curveIntegrand h.val.1 b = 0) :
    (∫ x in a..b, lagrangianPartial L (trajectory p.1 x) 1 * curveIntegrand h.val.1 x +
      lagrangianPartial L (trajectory p.1 x) 2 * curveIntegrand h.val.2 x) = 0 := by
  obtain ⟨w, slope⟩ := regular
  have tangent : (h, w) ∈ (twiceDifferentiableEndpointCurves ordered A B).direction := by
    rw [← AffineSubspace.vadd_mem_iff_mem_direction (h,w) fixed]
    have endpoints : p.1 ∈ fixedEndpointCurves ordered A B := fixed.1
    refine ⟨AffineSubspace.vadd_mem_of_mem_direction
      ((p108_l12 endpoints h).mpr ⟨left, right⟩) endpoints, ?_⟩
    change w.val.1 + p.2.val.1 = h.val.2 + p.1.val.2
    rw [slope, fixed.2]
  let project : continuousLinearSubspace ℝ (curvePair a b) (differentiableCurves a b) :=
    ⟨LinearMap.fst ℝ _ _, continuous_fst⟩
  obtain ⟨first, projection⟩ := example_10_3_2 project p
  obtain ⟨second, variation⟩ := formula_10_78_corrected ordered smooth p.1
  obtain ⟨d, derivative⟩ := p080_l10 isOpen_univ isOpen_univ
    (g := formula_10_71 a b L) (fun _ _ => mem_univ _) (mem_univ p) first second
  have zero : (differentialAt d).val (h,w) = 0 :=
    stationaryOnAffineSubspace fixed extremum d (h,w) tangent
  rw [derivative, projection] at zero
  exact (variation h).symm.trans zero

end
end Zorich.MathematicalAnalysis2.Chapter10
