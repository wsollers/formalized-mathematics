import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.PartialEnergy

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real Chapter06 MeasureTheory

def definition_8_13_kernel (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) N, Mode n x
noncomputable abbrev DirichletKernel := @definition_8_13_kernel

theorem helper_mode_shift (n : ℤ) (x t : ℝ) :
    Mode n (x-t) = Mode (-n) t * Mode n x := by
  unfold Mode definition_8_9_mode
  rw [← Complex.exp_add]; congr 1; push_cast; ring
noncomputable abbrev TranslatedMode := @helper_mode_shift

theorem definition_8_13_convolution {f : ℝ → ℂ} (P : PeriodicFourierSeries f)
    (N : ℕ) (x : ℝ) :
    FourierPartialSum f N x =
      (∫ t in -π..π, f t * DirichletKernel N (x-t))/(2*π:ℂ) ∧
    FourierPartialSum f N x =
      (∫ t in -π..π, f (x-t) * DirichletKernel N t)/(2*π:ℂ) := by
  have A : FourierPartialSum f N x =
      (∫ t in -π..π, f t * DirichletKernel N (x-t))/(2*π:ℂ) := by
    unfold DirichletKernel definition_8_13_kernel
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (f := fun n t => f t * Mode n (x-t))
      (fun i _ => P.2.mul_continuousOn (by unfold Mode definition_8_9_mode; fun_prop)),
      Finset.sum_div]
    unfold FourierPartialSum definition_8_9_fourier TrigPartial definition_8_9_partial
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [FourierCoefficient,definition_8_9_coeff,helper_mode_shift,← mul_assoc,
      intervalIntegral.integral_mul_const]
    ring
  let g := fun t => f t * DirichletKernel N (x-t)
  have Q : Function.Periodic g (2*π) := by
    intro t
    unfold g DirichletKernel definition_8_13_kernel
    rw [P.1 t,← sub_sub]
    exact congrArg (f t * ·) (Finset.sum_congr rfl (fun i _ => (definition_8_9_period i).sub_eq _))
  refine ⟨A,A.trans ?_⟩
  have W := intervalIntegral.integral_comp_sub_left (a := -π) (b := π) g x
  rw [show x - -π = x-π+2*π by ring,period_integral Q] at W
  simp only [g,sub_sub_cancel] at W
  rw [W]
noncomputable abbrev DirichletConvolution := @definition_8_13_convolution

theorem definition_8_13_sine (N : ℕ) (x : ℝ) (p : sin (x/2) ≠ 0) :
    DirichletKernel N x = (sin ((N+(1/2:ℝ))*x) : ℂ) / sin (x/2) := by
  have A (n : ℤ) :
      Mode n x * (sin (x/2):ℂ) =
      (CirclePoint (((n:ℝ)+1/2)*x) - CirclePoint (((n:ℝ)-1/2)*x))/(2*Complex.I) := by
    rw [(trig_definitions _).2.1,← mul_div_assoc,mul_sub,helper_mode_circle]
    unfold CirclePoint helper_circle
    rw [← Complex.exp_add,← Complex.exp_add]
    push_cast
    ring_nf
  rw [eq_div_iff (by exact_mod_cast p : (sin (x/2):ℂ) ≠ 0), (trig_definitions ((N+(1/2:ℝ))*x)).2.1]
  unfold DirichletKernel definition_8_13_kernel
  rw [Finset.sum_mul]
  simp_rw [A]
  rw [← Finset.sum_div]
  congr 1
  let g := fun n : ℤ => CirclePoint (((n:ℝ)-1/2)*x)
  have R (n : ℤ) : CirclePoint (((n:ℝ)+1/2)*x) = g (n+1) := by
    unfold g; push_cast; ring_nf
  simp_rw [R]
  change ∑ i ∈ Finset.Icc (-(N:ℤ)) N, (g (i+1) - g i) = _
  have T : Finset.Icc (-(N:ℤ)) N = insert (N:ℤ) (Finset.Ico (-(N:ℤ)) N) := by
    ext; simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ico]; omega
  rw [T,Finset.sum_insert (by simp)]
  have U : ∑ i ∈ Finset.Ico (-(N:ℤ)) N, (g (i+1) - g i) = g N - g (-N) := by
    rw [← neg_inj,← Finset.sum_neg_distrib,neg_sub]
    simp_rw [neg_sub]
    exact Finset.sum_Ico_int_sub N g
  rw [U,sub_add_sub_cancel]
  unfold g
  push_cast
  ring_nf
noncomputable abbrev DirichletSineQuotient := @definition_8_13_sine
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
