import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.IntervalModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
local notation "μ" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 μ

def definition_8_13 (f : ℝ → ℂ) : Prop :=
  Function.Periodic f (2*π) ∧ IntervalIntegrable f volume (-π) π
noncomputable abbrev PeriodicFourierSeries := @definition_8_13

theorem helper_l2_sum (c : ℤ → ℂ) (N : ℕ) :
    (⇑(∑ i ∈ Finset.Icc (-(N:ℤ)) N, c i • ModeVector i)) =ᵐ[μ] TrigPartial c N := by
  apply (Lp.coeFn_fun_finsetSum _ (fun i => c i • ModeVector i)).trans
  have A (i : ℤ) : ∀ᵐ x ∂μ, (c i • ModeVector i) x = c i * Mode i x := by
    filter_upwards [Lp.coeFn_smul (c i) (ModeVector i),(helper_mem_mode i).coeFn_toLp] with x hx h
    rw [hx,Pi.smul_apply,ModeVector,helper_vector,h,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr A] with t ht
  exact Finset.sum_congr rfl (fun i _ => ht i)
noncomputable abbrev FiniteModeRepresentative := @helper_l2_sum

theorem definition_8_13_energy (f : ℝ → ℂ) (N : ℕ) :
    (∫ t in -π..π, ‖FourierPartialSum f N t‖^2) / (2*π) =
    ∑ i ∈ Finset.Icc (-(N:ℤ)) N, ‖FourierCoefficient f i‖^2 := by
  let c := FourierCoefficient f
  let s := Finset.Icc (-(N:ℤ)) N
  let v : H := ∑ i ∈ s, c i • ModeVector i
  have T := helper_interval_energy v (Lp.memLp v)
  rw [Lp.toLp_coeFn,intervalIntegral.integral_of_le (by linarith [pi_pos]),← integral_Icc_eq_integral_Ioc] at T
  have D : (∫ t in -π..π, ‖FourierPartialSum f N t‖^2) = ‖v‖^2 := by
    rw [T,intervalIntegral.integral_of_le (by linarith [pi_pos]),← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [helper_l2_sum c N] with t ht
    change ‖TrigPartial c N t‖^2 = ‖v t‖^2
    rw [← ht]
  rw [D,div_eq_iff two_pi_pos.ne',Finset.sum_mul]
  have W (i : ℤ) (hi : i ∈ s) : inner ℂ (ModeVector i) v = c i * (2*π:ℂ) := by
    unfold v
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [inner_smul_right,helper_gram,if_pos rfl]
    intro j _ h
    simp [inner_smul_right,helper_gram,h.symm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  have R : (↑‖v‖:ℂ)^2 = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
  rw [R,show inner ℂ v v = ∑ i ∈ s, inner ℂ (c i • ModeVector i) v from sum_inner s (fun i => c i • ModeVector i) v]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_smul_left,W i hi,← mul_assoc,Complex.conj_mul']
  simp [c]
noncomputable abbrev FourierPartialEnergy := @definition_8_13_energy

theorem period_integral {f : ℝ → ℂ} (P : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ t in a..a+2*π, f t) = ∫ t in -π..π, f t := by
  simpa only [show -π+2*π = π by ring] using P.intervalIntegral_add_eq a (-π)
noncomputable abbrev PeriodIntegral := @period_integral
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
