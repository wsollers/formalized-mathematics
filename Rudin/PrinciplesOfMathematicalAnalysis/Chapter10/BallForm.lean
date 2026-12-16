import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Spherical
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.DiskVolume

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real
open scoped Real
local notation "R" n:max => Fin n → ℝ
variable {a b : ℝ}

local notation "S" => example_10_12_c
local notation "D" => example_10_12_domain

theorem example_10_12_integral :
    definition_10_11_integral (fun I (_ : R 3) => if I = id then 1 else 0) D S = 4*π/3 := by
  classical
  let v : R 3 := ![1,π,2*π]
  let μ := fun i => volume.restrict (Icc 0 (v i))
  have e : volume.restrict D = Measure.pi μ := by
    rw [show D = Set.univ.pi (fun i => Icc 0 (v i)) by
      ext y; simp [example_10_12_domain,v]; intros; rfl,volume_pi,Measure.restrict_pi_pi]
  let g : Fin 3 → ℝ → ℝ := ![fun x => x^2,sin,fun _ => 1]
  have E (u : R 3) : (u 0)^2 * sin (u 1) = ∏ i, g i (u i) := by
    simp [Fin.prod_univ_succ,g]
  simp [definition_10_11_integral,ite_mul,example_10_12_det]
  rw [e]
  simp_rw [E]
  rw [integral_fintype_prod_eq_prod]
  have H (i : Fin 3) : (∫ t, g i t ∂μ i) = ∫ t in (0:ℝ)..v i, g i t := by
    have p : 0 ≤ v i := by fin_cases i <;> simp [v] <;> positivity
    rw [intervalIntegral.integral_of_le p]
    exact integral_Icc_eq_integral_Ioc
  simp_rw [H]
  simp [Fin.prod_univ_succ,g,v,integral_pow]
  <;> ring
noncomputable abbrev SphericalVolumeIntegral := @example_10_12_integral

theorem example_10_12_volume : volume (S '' D) = ENNReal.ofReal
    (definition_10_11_integral (fun I (_ : R 3) => if I = id then 1 else 0) D S) := by
  rw [example_10_12_ball,helper_ball_volume,EuclideanSpace.volume_closedBall_fin_three,
    example_10_12_integral]
  simp [mul_comm]
noncomputable abbrev BallVolumeAgreement := @example_10_12_volume

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
