import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Green
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Angular
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Square
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
local notation "d" => definition_10_18
local notation "C" => example_10_36_circle
local notation "T" => (fun u : R 2 => C (u 0) (u 1))
local notation "ω" => (helper_green 0 (fun x => x 0 ^ 3))
local notation "D" => ((fun u : R 1 => u 0) ⁻¹' Icc (0:ℝ) (2*π))

theorem helper_annular_jacobian (u : R 2) : (fderiv ℝ T u).det = u 0 := by
  let p (i : Fin 2) : (R 2) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have r (i : Fin 2) : HasFDerivAt (fun x : R 2 => x i) (p i) u := (p i).hasFDerivAt
  have a := (r 0).mul (r 1).cos
  have b := (r 0).mul (r 1).sin
  have h : DifferentiableAt ℝ T u := by
    apply differentiableAt_pi.mpr
    intro i; fin_cases i
    · exact a.differentiableAt
    exact b.differentiableAt
  have e (i : Fin 2) (v : R 2) : fderiv ℝ T u v i =
      fderiv ℝ (fun x => T x i) u v := by
    have l : fderiv ℝ (fun x => T x i) u = (p i).comp (fderiv ℝ T u) :=
      ((p i).hasFDerivAt.comp u h.hasFDerivAt).fderiv
    rw [l]; rfl
  change J id T u = _
  rw [definition_10_11_matrix _ h,Matrix.det_fin_two]
  have l : fderiv ℝ (fun x => T x 0) u = _ := a.fderiv
  have k : fderiv ℝ (fun x => T x 1) u = _ := b.fderiv
  simp only [Matrix.of_apply,id_eq,e,l,k]
  simp [p,Pi.single_apply]
  nlinarith [congrArg (u 0 * ·) (sin_sq_add_cos_sq (u 1))]
noncomputable abbrev AnnularJacobian := @helper_annular_jacobian

theorem helper_annular_density (u : R 2) :
    (∑ i, d ω i (T u) * J i T u) = 3 * u 0 ^ 3 * cos (u 1) ^ 2 := by
  have h : DifferentiableAt ℝ T u := by
    apply differentiableAt_pi.mpr
    intro i;fin_cases i <;> simp [example_10_36_circle] <;> fun_prop
  have a := (hasFDerivAt_apply (𝕜 := ℝ) (0:Fin 2) (T u)).pow 3
  simp_rw [helper_top_jacobian h,← mul_assoc]
  rw [← Finset.sum_mul,theorem_10_45_differential,helper_annular_jacobian]
  have b : fderiv ℝ (fun x : R 2 => x 0 ^ 3) (T u) = _ := a.fderiv
  rw [b]
  simp [example_10_36_circle];ring
noncomputable abbrev AnnularDensity := @helper_annular_density

theorem helper_annular_circle (r : ℝ) :
    F ω D (fun u => C r (u 0)) = r^4 * (3*π/4) := by
  have s : ContDiff ℝ 1 (C r) := by
    apply contDiff_pi.mpr
    intro i;fin_cases i <;> simp [example_10_36_circle] <;> fun_prop
  rw [definition_10_11_line _ (by positivity) (fun t _ i =>
    (contDiff_pi.mp s i).differentiable (by simp) t)]
  trans ∫ t in (0:ℝ)..2*π, r^4 * cos t ^ 4
  · apply intervalIntegral.integral_congr
    intro t _
    have b := ((hasDerivAt_sin t).const_mul r).deriv
    simp [helper_green,Fin.sum_univ_two,example_10_36_circle,b]
    ring
  rw [intervalIntegral.integral_const_mul, show 4 = 2+2 from rfl,integral_cos_pow 2,integral_cos_sq]
  simp;ring_nf;simp
noncomputable abbrev CubicCircleIntegral := @helper_annular_circle

theorem exercise_10_28 {a b : ℝ} (_ha : 0 < a) (h : a < b) :
    F (d ω) (Icc ![a,0] ![b,2*π]) T = 3*π/4 * (b^4-a^4) ∧
    F ω ((fun u : R 1 => u 0) ⁻¹' Icc a b) (fun u => C (u 0) 0) +
    F ω D (fun u => C b (u 0)) -
    F ω ((fun u : R 1 => u 0) ⁻¹' Icc a b) (fun u => C (u 0) (2*π)) -
    F ω D (fun u => C a (u 0)) = 3*π/4 * (b^4-a^4) := by
  constructor
  · let l : R 2 := ![a,0]
    let r : R 2 := ![b,2*π]
    let μ := fun i => volume.restrict (Icc (l i) (r i))
    have e : volume.restrict (Icc l r) = Measure.pi μ := by
      rw [show Icc l r = Set.univ.pi (fun i => Icc (l i) (r i)) by
        ext y; simp [Pi.le_def,forall_and],volume_pi,Measure.restrict_pi_pi]
    let g : Fin 2 → ℝ → ℝ := ![fun t => 3*t^3,fun t => cos t^2]
    have k (u : R 2) : 3*u 0^3*cos (u 1)^2 = ∏ i, g i (u i) := by simp [Fin.prod_univ_succ,g]
    change F (d ω) (Icc l r) T = _
    unfold definition_10_11_integral
    simp_rw [helper_annular_density,k]
    rw [e,integral_fintype_prod_eq_prod]
    have H (i : Fin 2) : (∫ t, g i t ∂μ i) = ∫ t in l i..r i, g i t := by
      have p : l i ≤ r i := by fin_cases i <;> simp [l,r,h.le] <;> positivity
      rw [intervalIntegral.integral_of_le p]
      exact integral_Icc_eq_integral_Ioc
    simp_rw [H]
    simp [Fin.prod_univ_succ,g,l,r,integral_cos_sq,intervalIntegral.integral_const_mul,
      integral_pow]
    ring
  have e : (fun u : R 1 => C (u 0) (2*π)) = fun u => C (u 0) 0 := by
    funext u;simp [example_10_36_circle]
  rw [e,helper_annular_circle,helper_annular_circle];ring
noncomputable abbrev AnnularStokes := @exercise_10_28

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
