import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Pulse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def helper_cosine_sum (N : ℕ) (x : ℝ) :=
  1 + ∑ k ∈ Finset.range N, 2*cos ((k+1)*x)
noncomputable abbrev CosineKernel := @helper_cosine_sum

theorem helper_dirichlet_real (N : ℕ) (x : ℝ) :
    DirichletKernel N x = ↑(CosineKernel N x) := by
  have A (n : ℕ) : Mode (n+1:ℤ) x + Mode (-(n+1:ℤ)) x = ↑(2*cos ((n+1)*x)) := by
    simp only [helper_mode_circle,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      neg_mul,(trig_definitions _).2.2.1,cos_neg,sin_neg]
    push_cast
    ring
  unfold DirichletKernel definition_8_13_kernel CosineKernel helper_cosine_sum
  rw [helper_symmetric _ _ A]
  simp [Mode,definition_8_9_mode]
noncomputable abbrev DirichletCosineExpansion := @helper_dirichlet_real

theorem helper_cosine_difference (n : ℕ) (x : ℝ) :
    (1-cos x)*CosineKernel n x = cos (n*x)-cos ((n+1)*x) := by
  unfold CosineKernel helper_cosine_sum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,mul_add,ih]
    push_cast
    rw [show ((n:ℝ)+1+1)*x = (n+1)*x+x by ring,cos_add]
    have E := cos_sub (((n:ℝ)+1)*x) x
    rw [show ((n:ℝ)+1)*x-x = n*x by ring] at E
    linear_combination E
noncomputable abbrev DirichletCosineDifference := @helper_cosine_difference

def exercise_8_15_kernel (N : ℕ) (x : ℝ) :=
  (∑ k ∈ Finset.range (N+1), CosineKernel k x)/(N+1)
noncomputable abbrev FejerKernel := @exercise_8_15_kernel

theorem exercise_8_15_formula (N : ℕ) {x : ℝ} (h : cos x ≠ 1) :
    FejerKernel N x = (1-cos ((N+1)*x))/(1-cos x)/(N+1) := by
  unfold FejerKernel exercise_8_15_kernel
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm h))).mpr
  rw [mul_comm,Finset.mul_sum]
  simp_rw [helper_cosine_difference,← Nat.cast_succ]
  rw [Finset.sum_range_sub',Nat.cast_zero,zero_mul,cos_zero,Nat.cast_succ]
noncomputable abbrev FejerKernelFormula := @exercise_8_15_formula

theorem exercise_8_15_nonneg (N : ℕ) (x : ℝ) : 0 ≤ FejerKernel N x := by
  by_cases h : cos x = 1
  · obtain ⟨n,rfl⟩ := (cos_eq_one_iff x).mp h
    have A (k : ℕ) : cos ((k+1:ℝ)*(n*(2*π))) = 1 := by
      convert! cos_int_mul_two_pi (((k:ℤ)+1)*n) using 2
      push_cast
      ring
    simp only [FejerKernel,exercise_8_15_kernel,CosineKernel,helper_cosine_sum,A]
    positivity
  rw [exercise_8_15_formula N h]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _))
    (sub_nonneg.mpr (cos_le_one _))) (by positivity)
noncomputable abbrev FejerKernelPositive := @exercise_8_15_nonneg

theorem exercise_8_15_tail (N : ℕ) {δ t : ℝ} (p : 0 < δ) (D : δ ≤ |t|) (T : |t| ≤ π) :
    FejerKernel N t ≤ (2/(1-cos δ))/(N+1) := by
  have B := cos_le_cos_of_nonneg_of_le_pi p.le T D
  rw [cos_abs] at B
  have A : cos δ < 1 := by
    simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ⟨p.le,D.trans T⟩ p
  rw [exercise_8_15_formula N (B.trans_lt A).ne]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact div_le_div₀ (by norm_num) (by linarith [neg_one_le_cos (((N:ℝ)+1)*t)])
    (sub_pos.mpr A) (by linarith)
noncomputable abbrev FejerTailBound := @exercise_8_15_tail

theorem helper_fejer_average (N : ℕ) (x : ℝ) :
    (FejerKernel N x:ℂ) = (∑ k ∈ Finset.range (N+1), DirichletKernel k x)/(N+1) := by
  simp only [FejerKernel,exercise_8_15_kernel,helper_dirichlet_real]
  push_cast
  rfl
noncomputable abbrev FejerAsAverage := @helper_fejer_average

theorem helper_fejer_cont (N : ℕ) : Continuous (FejerKernel N) := by
  unfold FejerKernel exercise_8_15_kernel CosineKernel helper_cosine_sum
  fun_prop
noncomputable abbrev FejerContinuous := @helper_fejer_cont

theorem exercise_8_15_mass (N : ℕ) :
    (∫ x in -π..π, FejerKernel N x) = 2*π := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [helper_fejer_average]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum
    (f := DirichletKernel) (fun k _ => Continuous.intervalIntegrable
      (by unfold DirichletKernel definition_8_13_kernel Mode definition_8_9_mode;fun_prop) _ _)]
  simp only [dirichlet_error,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  have A : (N:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  field_simp
noncomputable abbrev FejerKernelMass := @exercise_8_15_mass

def exercise_8_15_mean (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :=
  (∑ k ∈ Finset.range (N+1), FourierPartialSum f k x)/(N+1:ℂ)
noncomputable abbrev FejerMean := @exercise_8_15_mean

theorem exercise_8_15_convolution {f : ℝ → ℂ} (P : PeriodicFourierSeries f)
    (x : ℝ) (I : IntervalIntegrable (fun t => f (x-t)) volume (-π) π) (N : ℕ) :
    FejerMean f N x = (∫ t in -π..π, f (x-t)*FejerKernel N t)/(2*π:ℂ) := by
  unfold FejerMean exercise_8_15_mean
  simp_rw [fun k => (definition_8_13_convolution P k x).2,helper_fejer_average,
    ← mul_div_assoc,Finset.mul_sum]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum
    (f := fun k t => f (x-t)*DirichletKernel k t)
    (fun k _ => I.mul_continuousOn (by
      unfold DirichletKernel definition_8_13_kernel Mode definition_8_9_mode;fun_prop)),
    ← Finset.sum_div]
  ring
noncomputable abbrev FejerConvolution := @exercise_8_15_convolution

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
