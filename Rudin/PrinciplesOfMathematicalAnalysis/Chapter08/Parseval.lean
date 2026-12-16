import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.PartialEnergy
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Density

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
local notation "μ" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 μ
variable {f g : ℝ → ℂ}

def quadratic_mean (f : ℝ → ℂ) := √((∫ t in -π..π, ‖f t‖^2)/(2*π))
noncomputable abbrev QuadraticMean := @quadratic_mean

theorem helper_band : Tendsto (fun n : ℕ => Finset.Icc (-(n:ℤ)) n) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with n hn
  intro i hi
  have U := (Finset.le_sup (f := Int.natAbs) hi).trans hn
  rw [Finset.mem_Icc]; omega
noncomputable abbrev ExhaustIntegerFrequencies := @helper_band

theorem helper_coeff_match (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (show -π < π by linarith [pi_pos]) f n = FourierCoefficient f n := by
  rw [fourierCoeffOn_eq_integral]
  rw [show π - -π = 2*π by ring]
  simp only [helper_fourier_mode,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold FourierCoefficient definition_8_9_coeff
  simp [div_eq_mul_inv,mul_comm]
noncomputable abbrev IntervalCoefficientNormalization := @helper_coeff_match

theorem theorem_8_16_square (hf : MemLp f 2 μ) :
    HasSum (fun n => ‖FourierCoefficient f n‖^2)
      ((∫ t in -π..π, ‖f t‖^2)/(2*π)) := by
  have Q := hasSum_sq_fourierCoeffOn (f := f) (show -π < π by linarith [pi_pos])
    (by rw [restrict_Ioc_eq_restrict_Icc]; exact hf)
  simpa only [helper_coeff_match,show π - -π = 2*π by ring,smul_eq_mul,div_eq_inv_mul] using Q
noncomputable abbrev ParsevalSquareSum := @theorem_8_16_square

def helper_section (f : ℝ → ℂ) (s : Finset ℤ) : H :=
  ∑ n ∈ s, FourierCoefficient f n • ModeVector n
noncomputable abbrev FourierSection := @helper_section

theorem helper_projection (hf : MemLp f 2 μ) (s : Finset ℤ) :
    OrthogonalPartialSum NormalizedMode (hf.toLp f) s = FourierSection f s := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold RelativeCoefficient definition_8_10_coeff NormalizedMode definition_8_10_modes
  rw [inner_smul_left,helper_inner_mode,map_inv₀,Complex.conj_ofReal,smul_smul]
  unfold FourierCoefficient definition_8_9_coeff
  rw [← helper_root_square,div_eq_mul_inv,← inv_pow,sq]
  congr 1
  ring
noncomputable abbrev FourierOrthogonalProjection := @helper_projection

theorem parseval_finite (hg : MemLp g 2 μ) (f : ℝ → ℂ) (s : Finset ℤ) :
    inner ℂ (hg.toLp g) (FourierSection f s) =
      (∑ n ∈ s, FourierCoefficient f n * conj (FourierCoefficient g n)) * (2*π:ℂ) := by
  unfold FourierSection helper_section
  rw [inner_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [inner_smul_right,← inner_conj_symm,helper_inner_mode]
  unfold FourierCoefficient definition_8_9_coeff
  rw [map_div₀,map_mul,Complex.conj_ofReal,map_ofNat]
  field_simp
noncomputable abbrev ParsevalFinitePairing := @parseval_finite

theorem helper_section_norm (hf : MemLp f 2 μ) (s : Finset ℤ) :
    ‖FourierSection f s‖^2 = (∑ i ∈ s, ‖FourierCoefficient f i‖^2) * (2*π) := by
  rw [← helper_projection hf,(theorem_8_11_finite definition_8_10_complex _ s).1,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold RelativeCoefficient definition_8_10_coeff NormalizedMode definition_8_10_modes
    FourierCoefficient definition_8_9_coeff
  rw [inner_smul_left,helper_inner_mode,norm_mul,RCLike.norm_conj,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt two_pi_pos.le,norm_div,← helper_root_square,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sq_sqrt two_pi_pos.le]
  field_simp
noncomputable abbrev SectionEnergy := @helper_section_norm

theorem helper_section_limit (hf : MemLp f 2 μ) :
    Tendsto (FourierSection f) atTop (𝓝 (hf.toLp f)) := by
  have T := (theorem_8_16_square hf).mul_right (2*π)
  rw [div_mul_cancel₀ _ two_pi_pos.ne',← helper_interval_energy f hf] at T
  have U : Tendsto (fun s => ‖FourierSection f s‖^2) atTop (𝓝 (‖hf.toLp f‖^2)) := by
    simp_rw [helper_section_norm hf,Finset.sum_mul]
    exact T
  have A := ((tendsto_const_nhds (x := ‖hf.toLp f‖^2)).sub U).sqrt
  rw [sub_self,Real.sqrt_zero] at A
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply A.congr
  intro s
  have R := theorem_8_11_identity definition_8_10_complex (hf.toLp f) s (fun _ => 0)
  simp only [zero_smul,Finset.sum_const_zero,sub_zero,helper_projection hf] at R
  rw [R,add_sub_cancel_right,Real.sqrt_sq (norm_nonneg _),dist_comm,dist_eq_norm]
noncomputable abbrev FourierSectionsConvergeInMean := @helper_section_limit
theorem theorem_8_16 (hf : MemLp f 2 μ) :
    Tendsto (fun n => (∫ t in -π..π, ‖f t - FourierPartialSum f n t‖^2)/(2*π))
      atTop (𝓝 0) := by
  have T := (helper_section_limit hf).comp helper_band
  have V := (((tendsto_const_nhds (x := hf.toLp f)).sub T).norm.pow 2).div_const (2*π)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div] at V
  apply V.congr
  intro n
  let s := Finset.Icc (-(n:ℤ)) n
  let u := hf.toLp f - FourierSection f s
  have A := helper_interval_energy u (Lp.memLp u)
  rw [Lp.toLp_coeFn] at A
  change ‖u‖^2/(2*π) = _
  rw [A]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos]),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (FourierSection f s),hf.coeFn_toLp,
    helper_l2_sum (FourierCoefficient f) n] with x hx h k
  change FourierSection f s x = FourierPartialSum f n x at k
  unfold u
  rw [hx,Pi.sub_apply,h,k]
noncomputable abbrev MeanSquareConvergence := @theorem_8_16

theorem theorem_8_16_mixed (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun n => FourierCoefficient f n * conj (FourierCoefficient g n))
      ((∫ t in -π..π, f t * conj (g t))/(2*π:ℂ)) := by
  have T := ((tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℂ) (helper_section_limit hf)).div_const (2*π:ℂ)
  have W : inner ℂ (hg.toLp g) (hf.toLp f) = ∫ t in -π..π, f t * conj (g t) := by
    rw [definition_8_10_integral,intervalIntegral.integral_of_le (by linarith [pi_pos]),
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h k
    rw [h,k]
  rw [W] at T
  exact T.congr fun s => by rw [parseval_finite hg,mul_div_cancel_right₀ _ (by simp [pi_ne_zero])]
noncomputable abbrev MixedParsevalIdentity := @theorem_8_16_mixed
theorem periodic_density (hf : MemLp f 2 μ) {ε : ℝ} (p : 0 < ε) :
    (∃ g : ℝ → ℂ, Continuous g ∧ Function.Periodic g (2*π) ∧
      QuadraticMean (fun t => f t - g t) < ε) ∧
    ∀ n, QuadraticMean (FourierPartialSum f n) ≤ QuadraticMean f := by
  constructor
  · obtain ⟨n,hn⟩ := ((theorem_8_16 hf).sqrt.eventually
      (gt_mem_nhds (show Real.sqrt 0 < ε by simpa using p))).exists
    refine ⟨FourierPartialSum f n, ?_, definition_8_9_periodic
      (helper_trig_reverse (FourierCoefficient f) n), hn⟩
    unfold FourierPartialSum definition_8_9_fourier TrigPartial definition_8_9_partial Mode definition_8_9_mode
    fun_prop
  · intro n
    exact Real.sqrt_le_sqrt ((definition_8_13_energy f n).trans_le (definition_8_13_bound f hf _))
noncomputable abbrev PeriodicMeanApproximation := @periodic_density

theorem theorem_8_16_error (u v : H) (s : Finset ℤ) (f : ℝ → ℂ) :
    ‖inner ℂ v u - inner ℂ v (FourierSection f s)‖ ≤ ‖v‖ * ‖u - FourierSection f s‖ := by
  rw [← inner_sub_right]
  exact norm_inner_le_norm _ _
noncomputable abbrev ParsevalPairingError := @theorem_8_16_error

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
