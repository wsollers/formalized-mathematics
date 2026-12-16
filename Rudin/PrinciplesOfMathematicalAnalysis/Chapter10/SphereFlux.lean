import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Flux
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BallForm

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

open Real
local notation "E" => ({0}ᶜ : Set (R 3))
local notation "ζ" => example_10_37
local notation "Z" => example_10_32
local notation "D" => Icc (0 : R 2) ![π,2*π]

theorem helper_sphere_smooth : ContDiff ℝ 2 Z := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [example_10_32] <;> fun_prop
noncomputable abbrev SmoothSphereMap := @helper_sphere_smooth

theorem helper_sphere_partials (u : R 2) :
    fderiv ℝ Z u (vec 0) = ![cos (u 0)*cos (u 1),cos (u 0)*sin (u 1),-sin (u 0)] ∧
    fderiv ℝ Z u (vec 1) = ![-sin (u 0)*sin (u 1),sin (u 0)*cos (u 1),0] := by
  let p (i : Fin 2) : (R 2) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have l (i : Fin 2) : HasFDerivAt (fun x : R 2 => x i) (p i) u := (p i).hasFDerivAt
  have t := helper_sphere_smooth.differentiable (by simp) u
  have e (i : Fin 3) (j : Fin 2) : fderiv ℝ Z u (vec j) i =
      fderiv ℝ (fun x => Z x i) u (vec j) := by
    let q : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change _ = fderiv ℝ (q ∘ Z) u (vec j)
    rw [(q.hasFDerivAt.comp u t.hasFDerivAt).fderiv]
    rfl
  have x := ((l 0).sin.mul (l 1).cos).fderiv
  have y := ((l 0).sin.mul (l 1).sin).fderiv
  have z := (l 0).cos.fderiv
  change fderiv ℝ (fun u : R 2 => sin (u 0)*cos (u 1)) u = _ at x
  change fderiv ℝ (fun u : R 2 => sin (u 0)*sin (u 1)) u = _ at y
  change fderiv ℝ (fun u : R 2 => cos (u 0)) u = _ at z
  constructor <;> funext i <;> rw [e] <;> fin_cases i <;>
    simp [example_10_32,x,y,z,p,Pi.single_apply] <;> ring
noncomputable abbrev SphereTangentVectors := @helper_sphere_partials

theorem helper_sphere_radius (u : R 2) : helper_radius (Z u) = 1 := by
  simp [helper_radius,example_10_32]
  linear_combination sin (u 0)^2 * sin_sq_add_cos_sq (u 1) + sin_sq_add_cos_sq (u 0)
noncomputable abbrev SphereRadiusOne := @helper_sphere_radius

theorem example_10_37_density (u : R 2) :
    (∑ I, ζ I (Z u) * J I Z u) = sin (u 0) := by
  rw [helper_cycle_sum (fun I f => f (Z u) * J I Z u) (by simp)]
  obtain ⟨a,b⟩ := helper_sphere_partials u
  simp only [helper_flux,helper_sphere_radius,Real.sqrt_one,mul_one,div_one,
    definition_10_11_matrix _ (helper_sphere_smooth.differentiable (by simp) u),
    Matrix.det_fin_two,Matrix.of_apply,a,b]
  simp [example_10_32]
  linear_combination sin (u 0) *
    ((sin (u 0)^2 + cos (u 0)^2) * sin_sq_add_cos_sq (u 1) + sin_sq_add_cos_sq (u 0))
noncomputable abbrev SphereFluxDensity := @example_10_37_density

theorem example_10_37_integral : F ζ D Z = 4*π := by
  let v : R 2 := ![π,2*π]
  let μ := fun i => volume.restrict (Icc 0 (v i))
  have e : volume.restrict D = Measure.pi μ := by
    rw [show D = Set.univ.pi (fun i => Icc 0 (v i)) by
      ext y; simp [v]; intros; rfl,volume_pi,Measure.restrict_pi_pi]
  let g : Fin 2 → ℝ → ℝ := ![sin,fun _ => 1]
  have l (u : R 2) : sin (u 0) = ∏ i, g i (u i) := by simp [Fin.prod_univ_succ,g]
  unfold definition_10_11_integral
  simp_rw [example_10_37_density,l]
  rw [e,integral_fintype_prod_eq_prod]
  have H (i : Fin 2) : (∫ t, g i t ∂μ i) = ∫ t in (0:ℝ)..v i, g i t := by
    have p : 0 ≤ v i := by fin_cases i <;> simp [v] <;> positivity
    rw [intervalIntegral.integral_of_le p]
    exact integral_Icc_eq_integral_Ioc
  simp_rw [H]
  simp [Fin.prod_univ_succ,g,v]
  <;> ring
noncomputable abbrev SphereFluxIntegral := @example_10_37_integral

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
