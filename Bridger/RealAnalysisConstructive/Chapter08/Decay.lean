import Bridger.RealAnalysisConstructive.Chapter08.Vectors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Set Real Filter Topology MeasureTheory Chapter04 Chapter05 Chapter06

theorem p302_l07 (n : ℕ) (h : n ≠ 0) :
    Function.Periodic (C n) (2*π/n) ∧ Function.Periodic (S n) (2*π/n) := by
  constructor <;> intro x <;> simp [C,S,mul_add,mul_div_cancel₀ _ (by exact_mod_cast h : (n:ℝ) ≠ 0)]

lemma eDeriv (k : ℤ) (x : ℝ) :
    HasDerivAt (E k) (k*Complex.I*E k x) x := by
  have h := (p296_l03 (k*Complex.I) x).1
  unfold E cis
  simpa [E,cis,mul_left_comm,mul_comm,mul_assoc] using h

lemma endE (k : ℤ) : E k (-π) = E k π := by
  simp [E,corollary_8_2_4,mul_neg,sin_int_mul_pi]

variable {f g : ℝ → ℝ}
theorem p302_l23 (u : UD f g D) (e : f (-π) = f π) (k : ℤ) :
    coeff (liftR g) k = k*Complex.I*coeff (liftR f) k := by
  have t := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := liftR f) (u' := liftR g) (v := E (-k)) (v' := fun x => (-k:ℂ)*Complex.I*E (-k) x)
    (a := -π) (b := π)
    (by rw [uIcc_of_le orderPi]; exact fun x i => (withinD u i).ofReal_comp)
    (fun x _ => by simpa using (eDeriv (-k) x).hasDerivWithinAt)
    (castIntegral ((ucCont (proposition_6_1_11 u)).intervalIntegrable_of_Icc orderPi))
    (((contE (-k)).intervalIntegrable _ _).const_mul _)
  rw [endE,show liftR f (-π) = liftR f π by simp [liftR,e],sub_self,zero_sub] at t
  simp_rw [show ∀ x, liftR f x*((-k:ℂ)*Complex.I*E (-k) x) =
    (-k:ℂ)*Complex.I*(liftR f x*E (-k) x) by intro; ring,intervalIntegral.integral_const_mul] at t
  unfold coeff
  rw [← neg_eq_iff_eq_neg.mpr t]; ring

theorem p302_l28 (u : UD f g D) (e : f (-π) = f π) (s : Finset ℤ) :
    ∑ k ∈ s, (|(k:ℝ)| * ‖coeff (liftR f) k‖)^2 ≤ energy (liftR g) := by
  have h : ContinuousOn (liftR g) D :=
    Complex.continuous_ofReal.comp_continuousOn (ucCont (proposition_6_1_11 u))
  have a := theorem_8_2_17_corrected proposition_8_2_15 s (pairs h h)
    (fun i _ => pairs h (contE i).continuousOn) (fun i _ => pairs (contE i).continuousOn h)
    (fun i _ j _ => pairs (contE i).continuousOn (contE j).continuousOn)
  simpa only [← proposition_8_2_16,p302_l23 u e,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_intCast] using a

theorem p302_l51_counterexample :
    let f := fun _ : ℝ => (1:ℝ)
    UD f (fun _ => 0) D ∧ Function.Periodic f (2*π) ∧
      (1:ℝ)/0*(0*‖coeff (liftR f) 0‖) ≠ ‖coeff (liftR f) 0‖ := by
  dsimp only
  refine ⟨fun e p => ⟨1,one_pos,fun x _ y _ _ _ => by simpa [dq,definition_6_1_1] using p.le⟩,
    fun _ => rfl,?_⟩
  simp [coeff,liftR,lemma_8_2_9,pi_ne_zero]

theorem p302_l51_corrected (u : UD f g D) (e : f (-π) = f π) (s : Finset ℕ)
    (v : ∀ i ∈ s, i ≠ 0) (w : ℕ → ℤ) (i : Function.Injective w)
    (m : ∀ n, |(w n:ℝ)| = n) :
    ∑ n ∈ s, ‖coeff (liftR f) (w n)‖ ≤
      √(∑ n ∈ s, 1/(n:ℝ)^2)*√(energy (liftR g)) := by
  have b := p302_l28 u e (s.image w)
  rw [Finset.sum_image i.injOn] at b
  simp_rw [m] at b
  have t := Real.sum_mul_le_sqrt_mul_sqrt s (fun n => 1/(n:ℝ))
    (fun n => (n:ℝ)*‖coeff (liftR f) (w n)‖)
  simp only [div_pow,one_pow] at t
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n h => ?_))
    (t.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (sqrt_nonneg _)))
  have : (n:ℝ) ≠ 0 := by exact_mod_cast v n h
  field_simp

theorem p302_l88 (u : UD f g D) (e : f (-π) = f π) (w : ℕ → ℤ)
    (i : Function.Injective w) (m : ∀ n, |(w n:ℝ)| = n) :
    Summable (fun n : ℕ => ‖coeff (liftR f) (w (n+1))‖) := by
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  apply summable_of_sum_le (c := √(∑' n : ℕ, 1/(n:ℝ)^2)*√(energy (liftR g)))
    (fun n => norm_nonneg _)
  intro s
  have b := p302_l51_corrected u e (s.image Nat.succ)
    (by intro k h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; omega) w i m
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (a.sum_le_tsum _ (fun n _ => by positivity))) (sqrt_nonneg _)))
  rw [Finset.sum_image Nat.succ_injective.injOn]

def halfWave (f : CF) (w : ℕ → ℤ) (n : ℕ) (x : ℝ) :=
  coeff f (w (n+1))*E (w (n+1)) x
theorem p302_l90 (u : UD f g D) (e : f (-π) = f π) (w : ℕ → ℤ)
    (i : Function.Injective w) (m : ∀ n, |(w n:ℝ)| = n) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, halfWave (liftR f) w n x)
      (fun x => ∑' n, halfWave (liftR f) w n x) atTop univ :=
  tendstoUniformlyOn_tsum_nat (p302_l88 u e w i m) fun n x _ => by simp [halfWave]

def size (f : CF) : ℕ → ℝ
  | 0 => ‖coeff f 0‖
  | n+1 => ‖coeff f (n+1)‖ + ‖coeff f (-(n+1))‖
lemma modeBound (F : CF) (n : ℕ) (x : ℝ) : ‖mode F x n‖ ≤ size F n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (norm_add_le ..).trans (by simp [size])

theorem theorem_8_3_1 (u : UD f g D) (p : Function.Periodic f (2*π)) :
    Summable (size (liftR f)) ∧
    TendstoUniformlyOn (fun N x => ∑ k ∈ Finset.range N, mode (liftR f) x k)
      (fun x => ∑' k, mode (liftR f) x k) atTop univ := by
  have e : f (-π) = f π := by simpa [show -π+2*π = π by ring] using (p (-π)).symm
  have s : Summable (size (liftR f)) := by
    rw [← summable_nat_add_iff 1]
    simpa [size] using (p302_l88 u e (fun n => n) (by intro a b h; dsimp only at h; omega)
      (by intro n; simp)).add (p302_l88 u e (fun n => -n) (by intro a b h; dsimp only at h; omega)
        (by intro n; simp))
  exact ⟨s,tendstoUniformlyOn_tsum_nat s (fun n x _ => modeBound _ _ _)⟩

abbrev HarmonicPeriods := @p302_l07
abbrev DifferentiateCoefficients := @p302_l23
abbrev BothDerivativeEnergies := @p302_l28
abbrev ZeroFrequencyDivisor := @p302_l51_counterexample
abbrev WeightedCoefficientTail := @p302_l51_corrected
abbrev AbsoluteHalfSeries := @p302_l88
abbrev HalfSeriesUniform := @p302_l90
abbrev UniformFourierConvergence := @theorem_8_3_1

end
end Bridger.RealAnalysisConstructive.Chapter08
