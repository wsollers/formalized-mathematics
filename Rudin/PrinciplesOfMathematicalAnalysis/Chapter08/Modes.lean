import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Trigonometry
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Logarithms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real Chapter06
open scoped ComplexConjugate

def definition_8_9 (f : ℝ → ℂ) :=
  ∃ (N : ℕ) (a b : ℕ → ℂ), ∀ x : ℝ,
    f x = a 0 + ∑ n ∈ Finset.Icc 1 N, (a n * cos (n*x) + b n * sin (n*x))
noncomputable abbrev TrigonometricPolynomial := @definition_8_9

def definition_8_9_mode (n : ℤ) (x : ℝ) := Complex.exp ((n:ℂ)*Complex.I*x)
noncomputable abbrev Mode := @definition_8_9_mode

def definition_8_9_partial (c : ℤ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) N, c n * Mode n x
noncomputable abbrev TrigPartial := @definition_8_9_partial

theorem helper_mode_circle (n : ℤ) (x : ℝ) : Mode n x = CirclePoint (n*x) := by
  simp [Mode,definition_8_9_mode,CirclePoint,helper_circle,mul_assoc,mul_comm,mul_left_comm]
noncomputable abbrev ModeAsCirclePoint := @helper_mode_circle

theorem definition_8_9_period (n : ℤ) : Function.Periodic (Mode n) (2*π) := by
  intro x
  simp only [Mode,definition_8_9_mode,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [show (n:ℂ)*Complex.I*((↑(2*π:ℝ)):ℂ) = n*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]
noncomputable abbrev ModePeriod := @definition_8_9_period

theorem definition_8_9_primitive {n : ℤ} (h : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => Mode n t / (n*Complex.I)) (Mode n x) x := by
  have A := (((hasDerivAt_id' x).ofReal_comp.const_mul ((n:ℂ)*Complex.I)).cexp).div_const
    ((n:ℂ)*Complex.I)
  simpa [Mode,definition_8_9_mode,mul_div_cancel_right₀, h] using! A
noncomputable abbrev ModePrimitive := @definition_8_9_primitive

theorem definition_8_9_mean (n : ℤ) :
    (∫ x : ℝ in -π..π, Mode n x) = if n = 0 then (2*π:ℂ) else 0 := by
  by_cases h : n = 0
  · subst n
    simp [Mode,definition_8_9_mode,intervalIntegral.integral_const,Complex.real_smul]
    ring
  have A := definition_8_9_period n (-π)
  rw [show -π + 2*π = π by ring] at A
  unfold Mode definition_8_9_mode at *
  rw [integral_exp_mul_complex (by simp [h]),A,sub_self,zero_div,if_neg h]
noncomputable abbrev ModeIntegral := @definition_8_9_mean

def definition_8_9_coeff (f : ℝ → ℂ) (m : ℤ) :=
  (∫ x : ℝ in -π..π, f x * Mode (-m) x) / (2*π:ℂ)
noncomputable abbrev FourierCoefficient := @definition_8_9_coeff

def definition_8_9_fourier (f : ℝ → ℂ) (N : ℕ) := TrigPartial (FourierCoefficient f) N
noncomputable abbrev FourierPartialSum := @definition_8_9_fourier

theorem helper_modes (n m : ℤ) (x : ℝ) : Mode n x * Mode (-m) x = Mode (n-m) x := by
  unfold Mode definition_8_9_mode
  rw [← Complex.exp_add]; congr 1; push_cast; ring
noncomputable abbrev ModeDifference := @helper_modes

theorem definition_8_9_recover (c : ℤ → ℂ) (N : ℕ) (m : ℤ) :
    FourierCoefficient (TrigPartial c N) m =
      if m ∈ Finset.Icc (-(N:ℤ)) N then c m else 0 := by
  have A (x : ℝ) : TrigPartial c N x * Mode (-m) x =
      ∑ n ∈ Finset.Icc (-(N:ℤ)) N, c n * Mode (n-m) x := by
    simp only [TrigPartial,definition_8_9_partial,Finset.sum_mul,mul_assoc,helper_modes]
  unfold FourierCoefficient definition_8_9_coeff
  simp_rw [A]
  rw [intervalIntegral.integral_finsetSum (f := fun n x => c n * Mode (n-m) x)
    (fun n _ => (show Continuous (fun x => c n * Mode (n-m) x) by
      unfold Mode definition_8_9_mode; fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,definition_8_9_mean,sub_eq_zero]
  simp [mul_ite,Finset.sum_ite_eq',ite_div,Real.pi_ne_zero]
noncomputable abbrev FourierCoefficientRecovery := @definition_8_9_recover
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
