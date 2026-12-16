import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SeparatedSines

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory Chapter08 Real
open scoped ComplexConjugate InnerProductSpace
local notation "M" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 M
local notation "N" => definition_11_34_norm
variable {f g : ℝ → ℂ}
variable {A : Set ℝ} {n : ℕ → ℤ}

theorem helper_vanishing_modes (h : Function.Injective n) (m : MeasurableSet A)
    (a : A ⊆ Icc (-π) π) :
    Tendsto (fun k => ∫ x in A, Mode (n k) x) atTop (𝓝 0) := by
  let u := A.indicator (fun _ => (1:ℂ))
  have p : MemLp u 2 M := memLp_indicator_const _ m _ (.inr (measure_ne_top _ _))
  have o := definition_8_10_complex.comp (fun k => -n k)
    (fun _ _ t => h (neg_injective t))
  have t := (theorem_8_12 o (p.toLp u)).2.2
  have r := t.const_mul ((√(2*π):ℝ):ℂ)
  rw [mul_zero] at r
  apply r.congr
  intro k
  simp only [RelativeCoefficient,definition_8_10_coeff,Function.comp_apply,
    NormalizedMode,definition_8_10_modes,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    helper_inner_mode,neg_neg]
  rw [mul_inv_cancel_left₀ (by exact_mod_cast (sqrt_pos.mpr two_pi_pos).ne'),
    intervalIntegral.integral_of_le (by linarith [pi_pos]),← integral_Icc_eq_integral_Ioc]
  have e (x : ℝ) : u x * Mode (n k) x = A.indicator (Mode (n k)) x := by
    by_cases j : x ∈ A <;> simp [u,j]
  simp_rw [e]
  rw [integral_indicator m,Measure.restrict_restrict_of_subset a]
noncomputable abbrev VanishingModeMoments := @helper_vanishing_modes

theorem exercise_11_16_first (h : Function.Injective n) (m : MeasurableSet A)
    (a : A ⊆ Icc (-π) π) :
    Tendsto (fun k => ∫ x in A, sin (n k * x)) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x in A, cos (n k * x)) atTop (𝓝 0) := by
  have i (k : ℕ) : IntegrableOn (Mode (n k)) A :=
    IntegrableOn.mono_set ((helper_mem_mode (n k)).integrable (by norm_num)) a
  have t := helper_vanishing_modes h m a
  constructor
  · have l := (Complex.continuous_im.tendsto _).comp t
    rw [Complex.zero_im] at l
    apply l.congr
    intro k
    change RCLike.im (∫ x in A, Mode (n k) x) = _
    rw [← integral_im (i k)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [helper_mode_circle]
      exact Complex.exp_ofReal_mul_I_im _
  · have l := (Complex.continuous_re.tendsto _).comp t
    rw [Complex.zero_re] at l
    apply l.congr
    intro k
    change RCLike.re (∫ x in A, Mode (n k) x) = _
    rw [← integral_re (i k)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [helper_mode_circle]
      exact Complex.exp_ofReal_mul_I_re _
noncomputable abbrev SineCosineMoments := @exercise_11_16_first

theorem exercise_11_16_second (h : Function.Injective n) (m : MeasurableSet A)
    (a : A ⊆ Icc (-π) π) :
    Tendsto (fun k => 2 * ∫ x in A, sin (n k * x)^2) atTop (𝓝 (volume.real A)) := by
  have t := (exercise_11_16_first (n := fun k => 2*n k) (fun _ _ e =>
    h (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) e)) m a).2
  have l := (tendsto_const_nhds (x := volume.real A)).sub t
  rw [sub_zero] at l
  apply l.congr
  intro k
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ];exact lt_of_le_of_lt (measure_mono a) measure_Icc_lt_top⟩
  have i : IntegrableOn (fun x : ℝ => cos (((2*n k:ℤ):ℝ)*x)) A :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set a
  rw [← integral_const_mul]
  have e (x : ℝ) : 2 * sin (n k * x)^2 = 1 - cos (((2*n k:ℤ):ℝ)*x) := by
    push_cast
    rw [mul_assoc,cos_two_mul]
    linarith [sin_sq_add_cos_sq (n k*x)]
  simp_rw [e]
  rw [integral_sub (integrable_const _) i,setIntegral_const,smul_eq_mul,mul_one]
noncomputable abbrev SineSquareMoments := @exercise_11_16_second

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
