import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Fresnel
import Mathlib.Analysis.Real.Pi.Bounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real

theorem helper_phase_sequence (ha : 0 ≤ a) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      Tendsto (fun n => u n * FresnelWindow (u n)) atTop (𝓝 (cos a)) := by
  let y := fun n : ℕ => n*π+(π-1)/2
  let k := fun n => ⌈y n ^ 2/(2*π)⌉₊
  let u := fun n => √(a+k n*(2*π))
  have Y : Tendsto y atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by linarith [pi_gt_three] : 0 ≤ (π-1)/2))
      (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have E (n) : u n ^ 2 = a+k n*(2*π) := Real.sq_sqrt (by positivity)
  have H (n) : y n ≤ u n := by
    have B := (div_le_iff₀ (by positivity : 0 < 2*π)).mp (Nat.le_ceil (y n ^ 2/(2*π)))
    have p : 0 ≤ u n := sqrt_nonneg _
    unfold k at *
    nlinarith [E n]
  have U := tendsto_atTop_mono H Y
  refine ⟨u,U,?_⟩
  have D : Tendsto (fun n => u n-y n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (H n)) _
      (tendsto_const_nhds.div_atTop Y (a := a+2*π))
    filter_upwards [Y.eventually (eventually_gt_atTop 0)] with n hn
    apply (le_div_iff₀ hn).mpr
    have r : (k n : ℝ) < y n ^ 2/(2*π)+1 := Nat.ceil_lt_add_one (by positivity)
    have l := (lt_div_iff₀ (by positivity : 0 < 2*π)).mp (sub_lt_iff_lt_add.mpr r)
    nlinarith [E n,H n,mul_nonneg (sub_nonneg.mpr (H n)) (hn.le.trans (H n))]
  have V : Tendsto (fun n => cos ((u n+1)^2)) atTop (𝓝 (-cos a)) := by
    have R := (continuous_cos.continuousAt.tendsto.comp ((D.const_mul 2).const_add a)).neg
    simp only [Function.comp_def,mul_zero,add_zero] at R
    apply R.congr'
    filter_upwards with n
    rw [show (u n+1)^2 = (a+2*(u n-y n)+π)+(k n+n:ℝ)*(2*π) by
      have e := E n; unfold y at *; linarith]
    rw [← Nat.cast_add,cos_add_nat_mul_two_pi,cos_add_pi]
  have W : Tendsto (fun n => 2*u n*FresnelWindow (u n) -
      (cos a-cos ((u n+1)^2))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop U (a := (5:ℝ)))
    filter_upwards [U.eventually (eventually_gt_atTop 0)] with n hn
    have Q := exercise_6_13_error hn
    rw [E,cos_add_nat_mul_two_pi] at Q
    exact Q.le
  have T := (W.add (V.const_sub (cos a))).div_const 2
  convert! T using 1
  · ext n; ring
  ring
noncomputable abbrev QuadraticPhaseLimitSequence := @helper_phase_sequence

theorem exercise_6_13_limits :
    limsup (fun x => x*FresnelWindow x) atTop = 1 ∧
    liminf (fun x => x*FresnelWindow x) atTop = -1 := by
  let u := fun x => x*FresnelWindow x
  have H : ∀ᶠ x in atTop, -1 ≤ u x ∧ u x ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    apply abs_le.mp
    unfold u
    rw [abs_mul,abs_of_pos hx,mul_comm]
    exact ((lt_div_iff₀ hx).mp (exercise_6_13 hx)).le
  have P : IsBoundedUnder (· ≤ ·) atTop u := ⟨1,H.mono fun _ h => h.2⟩
  have Q : IsBoundedUnder (· ≥ ·) atTop u := ⟨-1,H.mono fun _ h => h.1⟩
  obtain ⟨v,V,A⟩ := helper_phase_sequence (le_refl 0)
  obtain ⟨w,W,B⟩ := helper_phase_sequence pi_pos.le
  rw [cos_zero] at A
  rw [cos_pi] at B
  exact ⟨le_antisymm (limsup_le_of_le Q.isCoboundedUnder_le (H.mono fun _ h => h.2))
      (A.limsup_eq.symm.trans_le (V.limsup_comp_le_limsup
        (show IsCoboundedUnder (· ≤ ·) (map v atTop) u from
          (show IsBoundedUnder (· ≥ ·) (map v atTop) u from ⟨-1,V.eventually (H.mono fun _ h => h.1)⟩).isCoboundedUnder_le) P)),
    le_antisymm ((W.liminf_le_liminf_comp
      (show IsCoboundedUnder (· ≥ ·) (map w atTop) u from
        (show IsBoundedUnder (· ≤ ·) (map w atTop) u from ⟨1,W.eventually (H.mono fun _ h => h.2)⟩).isCoboundedUnder_ge) Q).trans_eq B.liminf_eq)
      (le_liminf_of_le P.isCoboundedUnder_ge (H.mono fun _ h => h.1))⟩
noncomputable abbrev ScaledFresnelUpperAndLowerLimits := @exercise_6_13_limits

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
