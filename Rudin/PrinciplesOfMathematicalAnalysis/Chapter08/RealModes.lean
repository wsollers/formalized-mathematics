import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.IntervalModes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
local notation "μ" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 μ

def helper_real_mode : Option (ℕ × Bool) → H
  | none => NormalizedMode 0
  | some (n,false) => ((2*((√π:ℝ):ℂ))⁻¹) • (ModeVector (n+1:ℕ) + ModeVector (-(↑(n+1:ℕ):ℤ)))
  | some (n,true) => ((2*((√π:ℝ):ℂ)*Complex.I)⁻¹) • (ModeVector (n+1:ℕ) - ModeVector (-(↑(n+1:ℕ):ℤ)))
noncomputable abbrev RealModeVector := @helper_real_mode

theorem definition_8_10_real : Orthonormal ℂ RealModeVector := by
  rw [orthonormal_iff_ite]
  have S : ((√π:ℝ):ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt pi_pos.le
  have P : ((√π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr pi_pos).ne'
  intro i j
  rcases i with _|⟨n,b⟩ <;> rcases j with _|⟨m,d⟩
  · exact (orthonormal_iff_ite.mp definition_8_10_complex 0 0).trans (by simp)
  · cases d <;> simp [RealModeVector,helper_real_mode,NormalizedMode,definition_8_10_modes,
      inner_smul_left,inner_smul_right,inner_add_right,inner_sub_right,helper_gram,
      show (0:ℤ) ≠ m+1 by omega,show (0:ℤ) ≠ -1 + -m by omega]
  · cases b <;> simp [RealModeVector,helper_real_mode,NormalizedMode,definition_8_10_modes,
      inner_smul_left,inner_smul_right,inner_add_left,inner_sub_left,helper_gram,
      show (n:ℤ)+1 ≠ 0 by omega,show (-1:ℤ) + -n ≠ 0 by omega]
  have L : (n:ℤ)+1 ≠ -1 + -m := by omega
  have R : (-1:ℤ) + -n ≠ m+1 := by omega
  by_cases e : n = m
  · subst m
    cases b <;> cases d <;>
      simp only [RealModeVector,helper_real_mode,inner_smul_left,inner_smul_right,inner_add_left,
        inner_sub_left,inner_add_right,inner_sub_right,helper_gram] <;>
      simp [L,R] <;> field_simp <;> ring_nf
    all_goals try simp [S,Complex.I_sq]
    all_goals try ring
    all_goals norm_num [map_ofNat]
  cases b <;> cases d <;>
    simp [RealModeVector,helper_real_mode,inner_smul_left,inner_smul_right,inner_add_left,
      inner_sub_left,inner_add_right,inner_sub_right,helper_gram,L,R,e]
noncomputable abbrev RealTrigonometricSystem := @definition_8_10_real

theorem definition_8_10_values (n : ℕ) :
    (∀ᵐ t ∂μ, RealModeVector none t = ((√(2*π):ℝ):ℂ)⁻¹) ∧
    (∀ᵐ t ∂μ, RealModeVector (some (n,false)) t = cos ((n+1:ℝ)*t) / ((√π:ℝ):ℂ)) ∧
    (∀ᵐ t ∂μ, RealModeVector (some (n,true)) t = sin ((n+1:ℝ)*t) / ((√π:ℝ):ℂ)) := by
  have V (i : ℤ) : ∀ᵐ t ∂μ, ModeVector i t = Mode i t := (helper_mem_mode i).coeFn_toLp
  refine ⟨?_,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul ((↑(√(2*π):ℝ):ℂ)⁻¹) (ModeVector 0),V 0] with t ht hv
    simpa [RealModeVector,helper_real_mode,NormalizedMode,definition_8_10_modes,hv,Mode,definition_8_9_mode] using ht
  · filter_upwards [Lp.coeFn_smul ((2*((√π:ℝ):ℂ))⁻¹) (ModeVector (n+1:ℕ) + ModeVector (-(↑(n+1:ℕ):ℤ))),
      Lp.coeFn_add (ModeVector (n+1:ℕ)) (ModeVector (-(↑(n+1:ℕ):ℤ))),
      V (n+1:ℕ),V (-(↑(n+1:ℕ):ℤ))] with t ht ha hv hw
    rw [RealModeVector,helper_real_mode,ht,Pi.smul_apply,ha,Pi.add_apply,hv,hw,
      helper_mode_circle,helper_mode_circle,Int.cast_neg,neg_mul,Int.cast_natCast,Nat.cast_add_one,
      (trig_definitions _).1,smul_eq_mul]
    ring
  filter_upwards [Lp.coeFn_smul ((2*((√π:ℝ):ℂ)*Complex.I)⁻¹) (ModeVector (n+1:ℕ) - ModeVector (-(↑(n+1:ℕ):ℤ))),
      Lp.coeFn_sub (ModeVector (n+1:ℕ)) (ModeVector (-(↑(n+1:ℕ):ℤ))),
      V (n+1:ℕ),V (-(↑(n+1:ℕ):ℤ))] with t ht ha hv hw
  rw [RealModeVector,helper_real_mode,ht,Pi.smul_apply,ha,Pi.sub_apply,hv,hw,
    helper_mode_circle,helper_mode_circle,Int.cast_neg,neg_mul,Int.cast_natCast,Nat.cast_add_one,
    (trig_definitions _).2.1,smul_eq_mul]
  ring
noncomputable abbrev RealModeRepresentatives := @definition_8_10_values
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
