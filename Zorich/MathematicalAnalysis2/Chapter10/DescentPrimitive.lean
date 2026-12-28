import Zorich.MathematicalAnalysis2.Chapter10.DescentAngleParameter

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 110:55–59. Integrate 2 sin² φ/c² using the double-angle
-- identity. The coefficient here differs from the printed one.
def descentPrimitive (c φ : ℝ) : ℝ :=
  1 / (2 * c ^ 2) * (2 * φ - Real.sin (2 * φ))

theorem descentPrimitiveDerivative (c φ : ℝ) :
    HasDerivAt (descentPrimitive c) (2 * Real.sin φ ^ 2 / c ^ 2) φ := by
  have twice : HasDerivAt (fun t => 2 * t) 2 φ := by
    simpa using (hasDerivAt_id' φ).const_mul 2
  have derivative := (twice.sub twice.sin).const_mul (1 / (2 * c ^ 2))
  rw [Real.cos_two_mul_eq_one_sub] at derivative
  have identity : 1 / (2 * c ^ 2) * (2 - (1 - 2 * Real.sin φ ^ 2) * 2) =
      2 * Real.sin φ ^ 2 / c ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [identity] at derivative
  exact derivative

-- The values of φ form an interval in either orientation.
-- Integrate the zero derivative of y minus the primitive
-- between any two angles attained on the arc.
theorem constantOnDescentAngles {x₁ : ℝ} (down : 0 < x₁)
    {f : differentiableCurves 0 x₁} {F : ℝ → ℝ}
    (flat : ∀ φ ∈ descentAngles f, HasDerivWithinAt F 0 (descentAngles f) φ)
    {a b : ℝ} (first : a ∈ descentAngles f) (second : b ∈ descentAngles f) :
    F a = F b := by
  have interval : OrdConnected (descentAngles f) :=
    (isPreconnected_Icc.image _ (descentAngleContinuous down f)).ordConnected
  have increasing {u v : ℝ} (left : u ∈ descentAngles f) (right : v ∈ descentAngles f)
      (ordered : u ≤ v) : F u = F v := by
    have segment : Icc u v ⊆ descentAngles f := interval.out left right
    have continuous : ContinuousOn F (Icc u v) :=
      fun _ member => (flat _ (segment member)).continuousWithinAt.mono segment
    have derivative (t : ℝ) (inside : t ∈ Ioo u v) : HasDerivAt F 0 t := by
      have slope := flat t (segment (Ioo_subset_Icc_self inside))
      exact (slope.mono segment).hasDerivAt (Icc_mem_nhds inside.1 inside.2)
    have difference := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ => (0 : ℝ)) ordered continuous derivative intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at difference
    exact (sub_eq_zero.mp difference.symm).symm
  rcases le_total a b with ordered | ordered
  · exact increasing first second ordered
  exact (increasing second first ordered).symm

end
end Zorich.MathematicalAnalysis2.Chapter10
