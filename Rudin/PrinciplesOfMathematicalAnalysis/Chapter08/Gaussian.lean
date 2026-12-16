import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gamma

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem gamma_half : Gamma (1/2) = √π := Gamma_one_half_eq
noncomputable abbrev GammaHalfValue := @gamma_half

theorem gamma_square {x : ℝ} (hx : 0 < x) :
    Gamma x = 2 * ∫ t in Ioi (0:ℝ), t^(2*x-1)*exp (-(t^2)) := by
  rw [Gamma_eq_integral hx,← integral_comp_rpow_Ioi_of_pos zero_lt_two,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  rw [smul_eq_mul,← rpow_mul ht.le,show 2*x-1 = (2-1)+2*(x-1) by ring,
    rpow_add ht,Real.rpow_two]
  ring
noncomputable abbrev GaussianGammaSubstitution := @gamma_square

theorem gaussian : (∫ t : ℝ, exp (-(t^2))) = √π := by
  simpa using integral_gaussian 1
noncomputable abbrev GaussianIntegral := @gaussian

theorem duplication {x : ℝ} (hx : 0 < x) :
    Gamma x = 2^(x-1)/√π * (Gamma (x/2) * Gamma ((x+1)/2)) := by
  rw [show (x+1)/2 = x/2+1/2 by ring,Gamma_mul_Gamma_add_half_of_pos (half_pos hx),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),show 1-x = -(x-1) by ring,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
noncomputable abbrev GammaDuplication := @duplication

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
