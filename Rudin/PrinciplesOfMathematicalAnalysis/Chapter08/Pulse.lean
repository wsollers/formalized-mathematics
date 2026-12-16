import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.LocalFourier
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Parseval

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
variable {δ : ℝ}
local notation "μ" => volume.restrict (Icc (-π) π)

def exercise_8_12_function (δ x : ℝ) : ℂ := if cos δ ≤ cos x then 1 else 0
noncomputable abbrev PeriodicPulse := @exercise_8_12_function

theorem exercise_8_12_values (p : 0 < δ) (h : δ < π) :
    Function.Periodic (PeriodicPulse δ) (2*π) ∧
    ∀ x : ℝ, |x| ≤ π → PeriodicPulse δ x = if |x| ≤ δ then 1 else 0 := by
  constructor
  · intro x
    simp [PeriodicPulse,exercise_8_12_function]
  · intro x hx
    have E := strictAntiOn_cos.le_iff_ge (show δ ∈ Icc 0 π from ⟨p.le,h.le⟩)
      (show |x| ∈ Icc 0 π from ⟨abs_nonneg _,hx⟩)
    rw [cos_abs] at E
    simp [PeriodicPulse,exercise_8_12_function,E]
noncomputable abbrev PeriodicPulseValues := @exercise_8_12_values

theorem helper_pulse_integral (p : 0 < δ) (h : δ < π) (f : ℝ → ℂ) :
    (∫ x in -π..π, PeriodicPulse δ x * f x) = ∫ x in -δ..δ, f x := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  have E : EqOn (fun x => PeriodicPulse δ x * f x) ((Icc (-δ) δ).indicator f) (Icc (-π) π) := by
    intro x hx
    simp only [(exercise_8_12_values p h).2 x (abs_le.mpr hx),indicator,mem_Icc,abs_le]
    split <;> simp
  rw [setIntegral_congr_fun measurableSet_Icc E, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc (neg_le_neg h.le) h.le)]
noncomputable abbrev PulseIntegralRestriction := @helper_pulse_integral

theorem exercise_8_12 (p : 0 < δ) (h : δ < π) (n : ℤ) :
    FourierCoefficient (PeriodicPulse δ) n =
      ↑(if n = 0 then δ/π else sin (n*δ)/(n*π)) := by
  unfold FourierCoefficient definition_8_9_coeff
  rw [helper_pulse_integral p h]
  by_cases N : n = 0
  · subst n
    simp [Mode,definition_8_9_mode,intervalIntegral.integral_const,Complex.real_smul]
    field_simp
    <;> ring
  rw [if_neg N]
  have A := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (-δ) δ) => definition_8_9_primitive (neg_ne_zero.mpr N) x)
    ((show Continuous (Mode (-n)) by unfold Mode definition_8_9_mode; fun_prop).intervalIntegrable _ _)
  rw [A,helper_mode_circle,helper_mode_circle]
  simp only [Int.cast_neg,neg_mul, mul_neg,neg_neg,(trig_definitions _).2.2.1,cos_neg,sin_neg]
  push_cast
  field_simp
  <;> ring
noncomputable abbrev PulseSeries := @exercise_8_12

theorem helper_symmetric {E : Type*} [AddCommMonoid E] (a : ℤ → E) (b : ℕ → E)
    (P : ∀ n : ℕ, a (n+1:ℤ) + a (-(n+1:ℤ)) = b n) (N : ℕ) :
    (∑ m ∈ Finset.Icc (-(N:ℤ)) N, a m) = a 0 + ∑ n ∈ Finset.range N, b n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have S : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert ((N+1:ℕ):ℤ) (insert (-((N+1:ℕ):ℤ)) (Finset.Icc (-(N:ℤ)) N)) := by
      ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    rw [S,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),ih,Finset.sum_range_succ,
      Nat.cast_succ,← P N]
    ac_rfl
noncomputable abbrev SymmetricFrequencyPairs := @helper_symmetric

theorem helper_pulse_meas : Measurable (PeriodicPulse δ) := by
  unfold PeriodicPulse exercise_8_12_function
  exact Measurable.ite (measurableSet_le measurable_const continuous_cos.measurable)
    measurable_const measurable_const
noncomputable abbrev PulseMeasurable := @helper_pulse_meas

theorem helper_pulse_bound (x : ℝ) : ‖PeriodicPulse δ x‖ ≤ 1 := by
  unfold PeriodicPulse exercise_8_12_function
  split <;> simp
noncomputable abbrev PulseBound := @helper_pulse_bound

theorem exercise_8_12_sine (p : 0 < δ) (h : δ < π) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, sin ((k+1)*δ)/(k+1))
      atTop (𝓝 ((π-δ)/2)) := by
  have Z : PeriodicPulse δ 0 = 1 := by
    rw [(exercise_8_12_values p h).2 _ (by simpa using pi_pos.le)]
    simp [p.le]
  have T := theorem_8_14 (x := 0) (M := 0) (exercise_8_12_values p h).1
    helper_pulse_meas.aemeasurable helper_pulse_bound p (fun t ht => by
      rw [zero_add,Z,(exercise_8_12_values p h).2 _ (ht.trans h).le,if_pos ht.le];simp)
  rw [Z] at T
  have U := (((Complex.continuous_re.tendsto _).comp T).mul_const π).sub_const δ
  have V := U.div_const 2
  rw [Complex.one_re,one_mul] at V
  apply V.congr
  intro N
  let a := fun m => FourierCoefficient (PeriodicPulse δ) m * Mode m 0
  let b := fun k : ℕ => sin ((k+1)*δ)/(k+1)
  have E (n : ℕ) : a (n+1:ℤ) + a (-(n+1:ℤ)) = ↑(2*b n/π) := by
    have W : (n:ℤ)+1 ≠ 0 := by omega
    simp only [a,b,exercise_8_12 p h,if_neg W,if_neg (neg_ne_zero.mpr W),Int.cast_neg,
      Int.cast_add,Int.cast_one,Int.cast_natCast,neg_mul,sin_neg,neg_div_neg_eq,
      Mode,definition_8_9_mode,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    rw [← Complex.ofReal_add]
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  change ((∑ m ∈ Finset.Icc (-(N:ℤ)) N, a m).re*π-δ)/2 = _
  rw [helper_symmetric a _ E,Complex.add_re,Complex.re_sum]
  simp only [a,exercise_8_12 p h,Mode,definition_8_9_mode,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,mul_one,Complex.ofReal_re,← Finset.sum_div,← Finset.mul_sum]
  simp only [ite_true]
  unfold b
  field_simp
  <;> ring
noncomputable abbrev PulseSineSeries := @exercise_8_12_sine

theorem exercise_8_12_square (p : 0 < δ) (h : δ < π) :
    HasSum (fun k : ℕ => sin ((k+1)*δ)^2 / ((k+1)^2 * δ)) ((π-δ)/2) := by
  have M : MemLp (PeriodicPulse δ) 2 μ :=
    MemLp.of_bound helper_pulse_meas.aestronglyMeasurable 1 (Eventually.of_forall helper_pulse_bound)
  have A := theorem_8_16_square M
  have E : (∫ x in -π..π, ‖PeriodicPulse δ x‖^2) = 2*δ := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have B := helper_pulse_integral p h (fun _ => 1)
    rw [intervalIntegral.integral_const,Complex.real_smul] at B
    convert! B using 1
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      unfold PeriodicPulse exercise_8_12_function
      split <;> simp
    · push_cast;ring
  rw [E] at A
  let a := fun n => ‖FourierCoefficient (PeriodicPulse δ) n‖^2
  let b := fun k : ℕ => sin ((k+1)*δ)^2 / ((k+1)^2 * δ)
  have P (n : ℕ) : a (n+1:ℤ) + a (-(n+1:ℤ)) = 2*δ/π^2 * b n := by
    have W : (n:ℤ)+1 ≠ 0 := by omega
    simp only [a,b,exercise_8_12 p h,if_neg W,if_neg (neg_ne_zero.mpr W),Int.cast_neg,
      Int.cast_add,Int.cast_one,Int.cast_natCast,neg_mul,sin_neg,neg_div_neg_eq,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    field_simp
    <;> ring
  have T := (A.comp helper_band).sub_const (a 0)
  have V := T.div_const (2*δ/π^2)
  rw [show (2*δ/(2*π)-a 0)/(2*δ/π^2) = (π-δ)/2 by
    rw [show a 0 = (δ/π)^2 by simp [a,exercise_8_12 p h,Real.norm_eq_abs,sq_abs]]
    field_simp] at V
  have U : Tendsto (fun N => ∑ k ∈ Finset.range N, b k) atTop (𝓝 ((π-δ)/2)) := by
    apply V.congr
    intro N
    change ((∑ m ∈ Finset.Icc (-(N:ℤ)) N, a m) - a 0)/(2*δ/π^2) = _
    rw [helper_symmetric a _ P,add_sub_cancel_left,← Finset.mul_sum,
      mul_div_cancel_left₀ _ (by positivity)]
  exact (hasSum_iff_tendsto_nat_of_nonneg (f := b) (by intro k; unfold b; positivity) _).mpr U
noncomputable abbrev PulseSquaredSeries := @exercise_8_12_square

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
