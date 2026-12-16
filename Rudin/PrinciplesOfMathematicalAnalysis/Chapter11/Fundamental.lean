import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Envelopes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}

theorem theorem_11_33_derivative (ab : a ≤ b) (i : IntegrableOn f (Icc a b)) :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (theorem_11_33_notation f a) (f x) x := by
  have h := ((intervalIntegrable_iff_integrableOn_Icc_of_le ab).mpr i).ae_hasDerivAt_integral
  rw [uIcc_of_le ab] at h
  rw [← restrict_Ioo_eq_restrict_Icc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h] with x e j
  apply (e (Ioo_subset_Icc_self j) a (left_mem_Icc.mpr ab)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds j.1] with y l
  rw [theorem_11_33_notation,intervalIntegral.integral_of_le l.le,integral_Icc_eq_integral_Ioc]
noncomputable abbrev PrimitiveDerivative := @theorem_11_33_derivative

theorem theorem_11_33_primitive {F : ℝ → ℝ} (c : ContinuousOn F (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (i : IntegrableOn f (Icc a b))
    (j : x ∈ Icc a b) : F x - F a = theorem_11_33_notation f a x := by
  have z : Icc a x ⊆ Icc a b := Icc_subset_Icc_right j.2
  have t := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le j.1 (c.mono z)
    (fun y hy => h y ⟨hy.1,hy.2.trans_le j.2⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le j.1).mpr (i.mono_set z))
  rw [← t,intervalIntegral.integral_of_le j.1,theorem_11_33_notation,integral_Icc_eq_integral_Ioc]
noncomputable abbrev IntegrableDerivative := @theorem_11_33_primitive

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
