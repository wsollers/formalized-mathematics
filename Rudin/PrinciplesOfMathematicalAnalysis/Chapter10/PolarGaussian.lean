import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PolarChange
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gaussian

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory

theorem exercise_10_10_gaussian : (∫ t : ℝ, exp (-(t^2))) = √π := by
  let g := fun t : ℝ => exp (-(t^2))
  have i : Integrable g := by simpa [g] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have j : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) := i.mul_prod i
  have w := exercise_10_10 j
  have e (t θ : ℝ) : g (polarCoord.symm (t,θ)).1 * g (polarCoord.symm (t,θ)).2 = g t := by
    rw [(exercise_10_9_det _).1]
    dsimp [g]
    rw [← exp_add,← neg_add,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have a : (∫ t in Ioi (0:ℝ), t * g t) = 1 / 2 := by
    have q := Chapter08.gamma_square (x := 1) one_pos
    norm_num at q
    unfold g
    linarith
  have b : (∫ t, g t) * (∫ t, g t) = π := by
    rw [← integral_prod_mul]
    refine w.trans ?_
    simp_rw [e,setIntegral_const,Real.volume_real_Icc,sub_zero,
      max_eq_left (by positivity : 0 ≤ 2 * π),smul_eq_mul]
    rw [integral_const_mul,integral_Ici_eq_integral_Ioi,a]
    ring
  rw [← b,Real.sqrt_mul_self (integral_nonneg (fun x => (exp_pos _).le) : 0 ≤ ∫ t, g t)]
noncomputable abbrev GaussianByPolarIntegration := @exercise_10_10_gaussian

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
