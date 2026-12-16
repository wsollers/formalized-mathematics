import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.DirichletKernel

import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
local notation "μ" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 μ

variable {f : ℝ → ℂ} {x δ M : ℝ}

theorem helper_decay (hf : MemLp f 2 μ) {k : ℕ → ℤ} (K : Function.Injective k) :
    Tendsto (fun n => FourierCoefficient f (k n)) atTop (𝓝 0) := by
  have A := (theorem_8_12 (definition_8_10_complex.comp k K) (hf.toLp f)).2.2
  have T := A.div_const ((√(2*π):ℝ):ℂ)
  rw [zero_div] at T
  apply T.congr
  intro n
  simp only [RelativeCoefficient,definition_8_10_coeff,Function.comp_apply,NormalizedMode,
    definition_8_10_modes,inner_smul_left,map_inv₀,Complex.conj_ofReal,helper_inner_mode,
    FourierCoefficient,definition_8_9_coeff]
  rw [← helper_root_square,div_eq_mul_inv,div_eq_mul_inv,← inv_pow,sq]
  ring
noncomputable abbrev DecayAlongDistinctModes := @helper_decay

theorem helper_mode_lower {t : ℝ} (ht : |t| ≤ π) :
    2/π * |t| ≤ ‖Mode 1 t - 1‖ := by
  simp only [Mode,definition_8_9_mode,Int.cast_one,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have B := mul_abs_le_abs_sin (x := t/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at B
  linarith
noncomputable abbrev ModeDenominatorEstimate := @helper_mode_lower

def helper_quotient (f : ℝ → ℂ) (x t : ℝ) :=
  (f (x-t)-f x)/(Mode 1 t - 1)
noncomputable abbrev FourierQuotient := @helper_quotient

theorem helper_quotient_mem (C : AEMeasurable f volume) {B : ℝ} (D : ∀ t, ‖f t‖ ≤ B)
    (p : 0 < δ) (L : ∀ t : ℝ, |t| < δ → ‖f (x+t)-f x‖ ≤ M*|t|) :
    MemLp (FourierQuotient f x) 2 μ := by
  let K := max |M| (2*B/δ)
  have P : 0 ≤ K := (abs_nonneg M).trans (le_max_left _ _)
  have Q : AEMeasurable (FourierQuotient f x) volume := by
    unfold FourierQuotient helper_quotient Mode definition_8_9_mode
    exact ((C.comp_quasiMeasurePreserving (volume.measurePreserving_sub_left x).quasiMeasurePreserving).sub
      aemeasurable_const).div (by fun_prop)
  apply MemLp.of_bound Q.restrict.aestronglyMeasurable (K*(π/2))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have U : ‖f (x-t)-f x‖ ≤ K*|t| := by
    rcases lt_or_ge |t| δ with l|l
    · have A := L (-t) (by simpa)
      rw [abs_neg,← sub_eq_add_neg] at A
      exact A.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) (abs_nonneg _))
    apply (norm_sub_le _ _).trans
    have G := (div_le_iff₀ p).mp (show 2*B/δ ≤ K from le_max_right _ _)
    linarith [D (x-t),D x,mul_le_mul_of_nonneg_left l P]
  by_cases e : Mode 1 t - 1 = 0
  · simp [FourierQuotient,helper_quotient,e]; positivity
  rw [FourierQuotient,helper_quotient,norm_div,div_le_iff₀ (norm_pos_iff.mpr e)]
  apply U.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (helper_mode_lower (abs_le.mpr ht)) (by positivity : 0 ≤ K*(π/2)))
  apply le_of_eq
  field_simp
noncomputable abbrev FourierQuotientSquareIntegrable := @helper_quotient_mem

theorem helper_kernel_product (N : ℕ) (t : ℝ) :
    (Mode 1 t - 1)*DirichletKernel N t = Mode (N+1:ℕ) t - Mode (-(N:ℤ)) t := by
  have A (i : ℤ) : (Mode 1 t - 1)*Mode i t = Mode (i+1) t - Mode i t := by
    rw [sub_mul,one_mul,mul_comm,show Mode 1 t = Mode (-(-1)) t by simp,helper_modes]
    simp
  let g := fun n : ℤ => Mode n t
  have T : Finset.Icc (-(N:ℤ)) N = insert (N:ℤ) (Finset.Ico (-(N:ℤ)) N) := by
    ext; simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ico]; omega
  have U : ∑ i ∈ Finset.Ico (-(N:ℤ)) N, (g (i+1) - g i) = g N - g (-N) := by
    rw [← neg_inj,← Finset.sum_neg_distrib,neg_sub]
    simp_rw [neg_sub]
    exact Finset.sum_Ico_int_sub N g
  unfold DirichletKernel definition_8_13_kernel
  rw [Finset.mul_sum]
  simp_rw [A]
  rw [T,Finset.sum_insert (by simp)]
  unfold g at U
  rw [U,sub_add_sub_cancel,Nat.cast_add_one]
noncomputable abbrev KernelTelescopingIdentity := @helper_kernel_product

theorem dirichlet_error (N : ℕ) : (∫ t in -π..π, DirichletKernel N t) = (2*π:ℂ) := by
  unfold DirichletKernel definition_8_13_kernel
  rw [intervalIntegral.integral_finsetSum (f := Mode)
    (fun n _ => (show Continuous (Mode n) by unfold Mode definition_8_9_mode; fun_prop).intervalIntegrable _ _)]
  simp [definition_8_9_mean]
noncomputable abbrev DirichletMass := @dirichlet_error
theorem helper_bounded_interval (C : AEMeasurable f volume) {B : ℝ} (D : ∀ t, ‖f t‖ ≤ B) :
    IntervalIntegrable f volume (-π) π :=
  intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    C.aestronglyMeasurable (Eventually.of_forall D))
noncomputable abbrev BoundedPeriodIntegrability := @helper_bounded_interval

theorem theorem_8_14_error (P : Function.Periodic f (2*π)) (C : AEMeasurable f volume)
    {B : ℝ} (D : ∀ t, ‖f t‖ ≤ B) (V : MemLp (FourierQuotient f x) 2 μ) (N : ℕ) :
    FourierPartialSum f N x - f x =
      FourierCoefficient (FourierQuotient f x) (-(↑(N+1:ℕ):ℤ)) -
      FourierCoefficient (FourierQuotient f x) N := by
  let g := FourierQuotient f x
  let d := DirichletKernel N
  have G : IntervalIntegrable g volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
      (V.integrable (by norm_num))
  have F : IntervalIntegrable (fun t => f (x-t)) volume (-π) π :=
    helper_bounded_interval (C.comp_quasiMeasurePreserving (volume.measurePreserving_sub_left x).quasiMeasurePreserving) (fun _ => D _)
  have A : Continuous d := by unfold d DirichletKernel definition_8_13_kernel Mode definition_8_9_mode; fun_prop
  have M (i) : Continuous (Mode i) := by unfold Mode definition_8_9_mode; fun_prop
  have R := (definition_8_13_convolution (f := f) ⟨P,helper_bounded_interval C D⟩ N x).2
  have W : (∫ t in -π..π, f x * d t)/(2*π:ℂ) = f x := by
    rw [intervalIntegral.integral_const_mul,dirichlet_error,mul_div_cancel_right₀ _ (by simp [pi_ne_zero])]
  rw [R]
  change _ - f x = FourierCoefficient g _ - FourierCoefficient g _
  conv_lhs => rhs; rw [← W]
  unfold FourierCoefficient definition_8_9_coeff
  rw [← sub_div,← sub_div,neg_neg,← intervalIntegral.integral_sub (F.mul_continuousOn A.continuousOn)
    (intervalIntegrable_const.mul_continuousOn A.continuousOn),
    ← intervalIntegral.integral_sub (G.mul_continuousOn (M _).continuousOn)
    (G.mul_continuousOn (M _).continuousOn)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
  intro t ht
  change f (x-t)*d t - f x*d t = g t * Mode (N+1:ℕ) t - g t * Mode (-(N:ℤ)) t
  rw [← sub_mul,← mul_sub,← helper_kernel_product,← mul_assoc]
  by_cases e : t = 0
  · subst t; simp [g,FourierQuotient,helper_quotient]
  have L : Mode 1 t - 1 ≠ 0 := norm_pos_iff.mp
    ((mul_pos (by positivity : 0 < 2/π) (abs_pos.mpr e)).trans_le (helper_mode_lower (abs_le.mpr ht)))
  unfold g FourierQuotient helper_quotient
  rw [div_mul_cancel₀ _ L]
noncomputable abbrev FourierErrorFormula := @theorem_8_14_error

theorem theorem_8_14 (P : Function.Periodic f (2*π)) (C : AEMeasurable f volume)
    {B : ℝ} (D : ∀ t, ‖f t‖ ≤ B) (p : 0 < δ)
    (L : ∀ t : ℝ, |t| < δ → ‖f (x+t)-f x‖ ≤ M*|t|) :
    Tendsto (fun n => FourierPartialSum f n x) atTop (𝓝 (f x)) := by
  have V := helper_quotient_mem C D p L
  have A := helper_decay V (k := fun n => -(↑(n+1:ℕ):ℤ)) (by intro n m h; simpa using h)
  have G := helper_decay V (k := fun n => (n:ℤ)) (by intro n m h; simpa using h)
  have T := (A.sub G).add (tendsto_const_nhds (x := f x))
  rw [sub_zero,zero_add] at T
  apply T.congr
  intro n
  exact (sub_eq_iff_eq_add.mp (theorem_8_14_error P C D V n)).symm
noncomputable abbrev LocalFourierConvergence := @theorem_8_14
theorem localization_zero (P : Function.Periodic f (2*π)) (C : AEMeasurable f volume)
    {B : ℝ} (D : ∀ t, ‖f t‖ ≤ B) (Z : ∀ᶠ y in 𝓝 x, f y = 0) :
    Tendsto (fun n => FourierPartialSum f n x) atTop (𝓝 0) := by
  obtain ⟨δ,p,U⟩ := Metric.eventually_nhds_iff.mp Z
  have L (t : ℝ) (ht : |t| < δ) : ‖f (x+t)-f x‖ ≤ 0*|t| := by
    rw [U (by simpa [Real.dist_eq] using ht),Z.self_of_nhds]
    simp
  simpa only [Z.self_of_nhds] using theorem_8_14 P C D p L
noncomputable abbrev LocalVanishing := @localization_zero

theorem localization {g : ℝ → ℂ} (P : Function.Periodic f (2*π))
    (Q : Function.Periodic g (2*π)) (C : AEMeasurable f volume) (E : AEMeasurable g volume)
    {B K : ℝ} (D : ∀ t, ‖f t‖ ≤ B) (J : ∀ t, ‖g t‖ ≤ K)
    (Z : f =ᶠ[𝓝 x] g) :
    Tendsto (fun n => FourierPartialSum f n x - FourierPartialSum g n x) atTop (𝓝 0) := by
  have T := localization_zero (x := x) (f := fun y => f y - g y)
    (fun y => by dsimp; rw [P y,Q y]) (C.sub E)
    (fun y => (norm_sub_le _ _).trans (add_le_add (D y) (J y)))
    (Z.mono fun _ h => sub_eq_zero.mpr h)
  have A (m : ℤ) : FourierCoefficient (fun y => f y - g y) m =
      FourierCoefficient f m - FourierCoefficient g m := by
    have M : Continuous (Mode (-m)) := by unfold Mode definition_8_9_mode; fun_prop
    unfold FourierCoefficient definition_8_9_coeff
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub ((helper_bounded_interval C D).mul_continuousOn M.continuousOn)
      ((helper_bounded_interval E J).mul_continuousOn M.continuousOn),sub_div]
  simpa only [FourierPartialSum,definition_8_9_fourier,TrigPartial,definition_8_9_partial,
    A,sub_mul,Finset.sum_sub_distrib] using T
noncomputable abbrev FourierLocalization := @localization
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
