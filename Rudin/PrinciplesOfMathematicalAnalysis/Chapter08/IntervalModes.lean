import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Projection

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
local notation "μ" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 μ

theorem helper_mem_mode (n : ℤ) : MemLp (Mode n) 2 μ := by
  apply MemLp.of_bound (show Continuous (Mode n) by unfold Mode definition_8_9_mode; fun_prop).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by rw [helper_mode_circle,(trig_definitions _).2.2.2]
noncomputable abbrev ModeSquareIntegrable := @helper_mem_mode

def helper_vector (n : ℤ) : H := (helper_mem_mode n).toLp (Mode n)
noncomputable abbrev ModeVector := @helper_vector

theorem helper_inner_mode (f : ℝ → ℂ) (hf : MemLp f 2 μ) (m : ℤ) :
    inner ℂ (ModeVector m) (hf.toLp f) = ∫ x in -π..π, f x * Mode (-m) x := by
  rw [definition_8_10_integral,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [pi_pos]),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,(helper_mem_mode m).coeFn_toLp] with x hx hy
  unfold ModeVector helper_vector
  rw [hx,hy,helper_conj_mode]
noncomputable abbrev IntervalModeInnerProduct := @helper_inner_mode

theorem helper_gram (m n : ℤ) :
    inner ℂ (ModeVector m) (ModeVector n) = if m = n then (2*π:ℂ) else 0 := by
  rw [show ModeVector n = (helper_mem_mode n).toLp (Mode n) from rfl,
    helper_inner_mode]
  simp_rw [helper_modes,definition_8_9_mean,sub_eq_zero,eq_comm]
noncomputable abbrev ModeGramMatrix := @helper_gram

def definition_8_10_modes (n : ℤ) : H := ((√(2*π):ℝ):ℂ)⁻¹ • ModeVector n
noncomputable abbrev NormalizedMode := @definition_8_10_modes

theorem helper_root_square : ((√(2*π):ℝ):ℂ)^2 = 2*π := by
  exact_mod_cast Real.sq_sqrt two_pi_pos.le
noncomputable abbrev PeriodRootSquare := @helper_root_square

theorem definition_8_10_complex : Orthonormal ℂ NormalizedMode := by
  rw [orthonormal_iff_ite]
  intro m n
  unfold NormalizedMode definition_8_10_modes
  rw [inner_smul_left,inner_smul_right,helper_gram,map_inv₀,Complex.conj_ofReal,
    ← mul_assoc,← sq,inv_pow,helper_root_square]
  split
  · exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero])
  · exact mul_zero _
noncomputable abbrev ComplexTrigonometricSystem := @definition_8_10_complex

theorem helper_interval_energy (f : ℝ → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x in -π..π, ‖f x‖^2 := by
  have A := definition_8_10_integral (a := -π) (b := π) (hf.toLp f) (hf.toLp f)
  rw [inner_self_eq_norm_sq_to_K] at A
  change ((‖hf.toLp f‖:ℝ):ℂ)^2 = _ at A
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,A,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← integral_Icc_eq_integral_Ioc,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,Complex.mul_conj,Complex.normSq_eq_norm_sq]
noncomputable abbrev IntervalSquareNorm := @helper_interval_energy

theorem definition_8_13_bound (f : ℝ → ℂ) (hf : MemLp f 2 μ) (s : Finset ℤ) :
    ∑ m ∈ s, ‖FourierCoefficient f m‖^2 ≤ (∫ x in -π..π, ‖f x‖^2) / (2*π) := by
  have A := definition_8_10_complex.sum_inner_products_le (s := s) (hf.toLp f)
  rw [helper_interval_energy f hf] at A
  rw [le_div_iff₀ two_pi_pos,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun m _ => le_of_eq ?_)) A
  unfold NormalizedMode definition_8_10_modes FourierCoefficient definition_8_9_coeff
  rw [inner_smul_left,helper_inner_mode,norm_mul,RCLike.norm_conj,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt two_pi_pos.le,norm_div,← helper_root_square,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sq_sqrt two_pi_pos.le]
  field_simp
noncomputable abbrev FourierEnergyBound := @definition_8_13_bound
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
