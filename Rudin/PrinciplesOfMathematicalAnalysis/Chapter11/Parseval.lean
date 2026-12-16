import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Square
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Parseval

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory Chapter08 Real
open scoped ComplexConjugate InnerProductSpace
local notation "M" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 M
local notation "N" => definition_11_34_norm
variable {f g : ℝ → ℂ}

theorem theorem_11_40 (h : MemLp f 2 M) :
    Tendsto (fun n => N M (f - FourierPartialSum f n)) atTop (𝓝 0) ∧
    HasSum (fun i => ‖FourierCoefficient f i‖^2)
      ((∫ x in Icc (-π) π, ‖f x‖^2)/(2*π)) := by
  have t := (theorem_8_16 h).mul_const (2*π)
  simp only [div_mul_cancel₀ _ two_pi_pos.ne',zero_mul] at t
  have v := theorem_8_16_square h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  simp_rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← integral_Icc_eq_integral_Ioc] at t
  exact ⟨by simpa only [Real.sqrt_zero] using! t.sqrt,v⟩
noncomputable abbrev TrigonometricParseval := @theorem_11_40

theorem theorem_11_40_dense (h : MemLp f 2 M) {ε : ℝ} (e : 0 < ε) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Function.Periodic g (2*π) ∧
      TrigonometricPolynomial g ∧ N M (f - g) < ε := by
  obtain ⟨n,p⟩ := ((theorem_11_40 h).1.eventually (gt_mem_nhds e)).exists
  have u : TrigonometricPolynomial (FourierPartialSum f n) := helper_trig_reverse _ _
  refine ⟨_,?_,definition_8_9_periodic u,u,p⟩
  unfold FourierPartialSum definition_8_9_fourier TrigPartial definition_8_9_partial Mode definition_8_9_mode
  fun_prop
noncomputable abbrev PeriodicApproximation := @theorem_11_40_dense

theorem theorem_11_40_unique (h : MemLp f 2 M) (k : MemLp g 2 M)
    (e : FourierCoefficient f = FourierCoefficient g) : f =ᵐ[M] g := by
  apply (MemLp.toLp_eq_toLp_iff h k).mp
  have t := helper_section_limit h
  unfold FourierSection helper_section at t
  rw [e] at t
  exact tendsto_nhds_unique t (helper_section_limit k)
noncomputable abbrev FourierUnique := @theorem_11_40_unique

theorem theorem_11_40_zero (h : MemLp f 2 M)
    (e : ∀ m, (∫ x in -π..π, f x * Mode (-m) x) = 0) : N M f = 0 := by
  rw [definition_11_34_norm_bridge h]
  have t := helper_section_limit h
  have a : FourierSection f = fun _ => (0:H) := by
    funext s
    simp [FourierSection,helper_section,FourierCoefficient,definition_8_9_coeff,e]
  rw [a] at t
  rw [tendsto_nhds_unique t tendsto_const_nhds,norm_zero]
noncomputable abbrev FourierVanish := @theorem_11_40_zero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
