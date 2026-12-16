import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Pulse
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.SincSteps

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem exercise_8_12_integral :
    (∫ x in Ioi (0:ℝ), (sin x / x)^2) = π/2 := by
  have L : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have A := ((tendsto_const_nhds (x := π)).sub L).div_const 2
  rw [sub_zero] at A
  have E : (∫ x in Ioi (0:ℝ), (sin x / x)^2) = ∫ x in Ici (0:ℝ), sinc x ^ 2 := by
    rw [integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      simp [sinc_of_ne_zero (show 0 < x from hx).ne']
  rw [E]
  apply tendsto_nhds_unique helper_step_limit
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,L.eventually (gt_mem_nhds pi_pos)] with δ p h
  exact (exercise_8_12_square p h).unique (helper_step_sum p)
noncomputable abbrev SincSquareIntegral := @exercise_8_12_integral

theorem exercise_8_12_odd :
    HasSum (fun k : ℕ => (1:ℝ)/(2*k+1)^2) (π^2/8) := by
  let a := fun k : ℕ => sin ((k+1)*(π/2))^2 / ((k+1)^2 * (π/2))
  have A : HasSum a ((π-π/2)/2) :=
    exercise_8_12_square pi_div_two_pos (by linarith [pi_pos])
  have I : Function.Injective (fun k : ℕ => 2*k) := fun a b h => by change 2*a = 2*b at h; omega
  have J (n : ℕ) (h : n ∉ range (fun k : ℕ => 2*k)) : a n = 0 := by
    have P : n ≠ 2*(n/2) := fun e => h ⟨n/2,e.symm⟩
    obtain ⟨k,hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    subst n
    unfold a
    push_cast
    rw [show ((2:ℝ)*k+1+1)*(π/2) = (↑(k+1:ℕ):ℝ)*π by push_cast;ring,
      sin_nat_mul_pi]
    simp
  have T := ((I.hasSum_iff J).mpr A).mul_right (π/2)
  rw [show (π-π/2)/2*(π/2) = π^2/8 by ring] at T
  apply T.congr_fun
  intro k
  simp only [Function.comp_apply,a,Nat.cast_mul,Nat.cast_ofNat]
  rw [show ((2:ℝ)*k+1)*(π/2) = π/2+k*π by ring,sin_add_nat_mul_pi,sin_pi_div_two,
    mul_one,← pow_mul,mul_comm k, pow_mul]
  norm_num
  field_simp
noncomputable abbrev OddReciprocalSquares := @exercise_8_12_odd

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
