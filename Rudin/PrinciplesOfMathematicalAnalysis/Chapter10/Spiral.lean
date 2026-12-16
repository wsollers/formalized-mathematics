import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Mobius

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
variable {δ : ℝ}

local notation "M" => exercise_10_32_map
local notation "r" => helper_band_radius

local notation "H" => helper_angular_period
local notation "Z" => helper_complex_path
local notation "idx" => Chapter08.helper_index

def helper_xy (γ : ℝ → R 3) (t : ℝ) : R 2 := ![γ t 0,γ t 1]
noncomputable abbrev HorizontalProjection := @helper_xy
local notation "P" => helper_xy

theorem helper_spiral_period {a b s : ℝ} {ρ θ : ℝ → ℝ} (ab : a ≤ b)
    (c : Differentiable ℝ ρ) (p : ∀ t, 0 < ρ t) (d : ∀ t, HasDerivAt θ s t) :
    H (fun t => example_10_36_circle (ρ t) (θ t)) a b = (b-a)*s := by
  let g := fun t => example_10_36_circle (ρ t) (θ t)
  have u (t) (i : Fin 2) : DifferentiableAt ℝ (fun w => g w i) t := by
    fin_cases i
    · exact (c t).mul (d t).cos.differentiableAt
    exact (c t).mul (d t).sin.differentiableAt
  rw [helper_angular_period,definition_10_11_line _ ab (fun t _ => u t)]
  trans ∫ _ in a..b, s
  · apply intervalIntegral.integral_congr
    intro t _
    have x : deriv (fun w => ρ w * cos (θ w)) t = _ := ((c t).hasDerivAt.mul (d t).cos).deriv
    have y : deriv (fun w => ρ w * sin (θ w)) t = _ := ((c t).hasDerivAt.mul (d t).sin).deriv
    have k : (ρ t*cos (θ t))^2 + (ρ t*sin (θ t))^2 = ρ t ^ 2 := by
      nlinarith [congrArg (ρ t ^ 2 * ·) (sin_sq_add_cos_sq (θ t))]
    simp [Fin.sum_univ_two,example_10_36,example_10_36_circle,g,x,y,k]
    have z := p t
    field_simp
    nlinarith [congrArg (s * ·) (sin_sq_add_cos_sq (θ t))]
  simp
noncomputable abbrev SpiralAngularPeriod := @helper_spiral_period

theorem helper_band_spiral {t : ℝ} (h : |t| < 1) (a b : ℝ) :
    let g := P (fun u => M (a+b*u) t)
    ContDiff ℝ 1 g ∧ (∀ u, g u ≠ 0) ∧ H g 0 1 = 2*b := by
  let ρ := fun u => r (a+b*u) t
  let θ := fun u => 2*(a+b*u)
  refine ⟨?_,?_,?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [helper_xy,exercise_10_32_map,helper_band_radius] <;> fun_prop
  · intro u e
    have l : ρ u*cos (θ u) = 0 := congrFun e 0
    have k : ρ u*sin (θ u) = 0 := congrFun e 1
    have s : ρ u ≠ 0 := (helper_band_positive _ h).ne'
    rw [mul_eq_zero,or_iff_right s] at l k
    simpa [l,k] using sin_sq_add_cos_sq (θ u)
  have d (u : ℝ) : HasDerivAt θ (2*b) u := by
    simpa [θ] using ((((hasDerivAt_id' u).const_mul b).const_add a).const_mul 2)
  have e := helper_spiral_period (ρ := ρ) zero_le_one
    (by unfold ρ helper_band_radius; fun_prop) (fun _ => helper_band_positive _ h) d
  rw [sub_zero,one_mul] at e
  exact e
noncomputable abbrev ProjectedSpiralPeriod := @helper_band_spiral

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
