import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AreaElement
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.TubeVolume

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

open Real
variable {a b : ℝ}


local notation "K" => example_10_47_cell
local notation "T" => example_10_47


local notation "N" => definition_10_46
local notation "len" => helper_length
local notation "D" => Icc (0 : R 2) ![2*π,2*π]

def example_10_47_surface (a b : ℝ) (u : R 2) := T b ![a,u 0,u 1]
noncomputable abbrev TorusSurfaceMap := @example_10_47_surface
local notation "Z" => example_10_47_surface

def example_10_47_unit (u : R 2) : R 3 :=
  ![cos (u 0),sin (u 0)*cos (u 1),sin (u 0)*sin (u 1)]
noncomputable abbrev TorusUnitNormal := @example_10_47_unit
local notation "ν" => example_10_47_unit

theorem example_10_47_period (b : ℝ) (x : R 2) :
    T b ![x 0,0,x 1] = T b ![x 0,2*π,x 1] ∧
    T b ![x 0,x 1,0] = T b ![x 0,x 1,2*π] := by
  simp [example_10_47]
noncomputable abbrev TorusSeams := @example_10_47_period

theorem helper_surface_derivative (a b : ℝ) (u w : R 2) :
    fderiv ℝ (Z a b) u w = fderiv ℝ (T b) ![a,u 0,u 1] ![0,w 0,w 1] := by
  let L : (R 2) →L[ℝ] (R 3) := ContinuousLinearMap.pi
    ![0,ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1]
  have e : HasFDerivAt (fun x : R 2 => ![a,x 0,x 1]) L u := by
    have h : (fun x : R 2 => ![a,x 0,x 1]) = fun x => ![a,0,0] + L x := by
      funext x i; fin_cases i <;> simp [L]
    rw [h]
    exact L.hasFDerivAt.const_add _
  have d := (helper_torus_smooth b).differentiable (by simp) ![a,u 0,u 1]
  have h : HasFDerivAt (Z a b) _ u := d.hasFDerivAt.comp u e
  have l : L w = ![0,w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [h.fderiv,ContinuousLinearMap.comp_apply,l]
noncomputable abbrev TubeSurfaceDerivative := @helper_surface_derivative

theorem helper_surface_smooth (a b : ℝ) : ContDiff ℝ 2 (Z a b) := by
  apply (helper_torus_smooth b).comp (f := fun u : R 2 => ![a,u 0,u 1])
  apply contDiff_pi.mpr
  intro i; fin_cases i <;> simp <;> fun_prop
noncomputable abbrev SmoothTorusSurface := @helper_surface_smooth

theorem example_10_47_normal (a b : ℝ) (u : R 2) :
    N (Z a b) u = (a*(b+a*sin (u 0))) • ν u := by
  rw [definition_10_46_cross ((helper_surface_smooth a b).differentiable (by simp) u)]
  funext i
  fin_cases i <;> simp [cross_apply,definition_10_46_tangent,helper_surface_derivative,
    helper_torus_derivative,example_10_47_unit,Pi.single_apply]
  · linear_combination a*(b+a*sin (u 0))*cos (u 0) * sin_sq_add_cos_sq (u 1)
  · ring
  ring
noncomputable abbrev TorusOutwardNormal := @example_10_47_normal

theorem example_10_47_unit_length (u : R 2) : len (ν u) = 1 := by
  have q : len (ν u)^2 = 1 := by
    rw [helper_length_sq]
    simp [example_10_47_unit,dotProduct,Fin.sum_univ_three]
    linear_combination sin (u 0)^2 * sin_sq_add_cos_sq (u 1) + sin_sq_add_cos_sq (u 0)
  nlinarith [show 0 ≤ len (ν u) from norm_nonneg _]
noncomputable abbrev UnitTubeDirection := @example_10_47_unit_length

theorem example_10_47_density (ha : 0 < a) (h : a < b) (u : R 2) :
    len (N (Z a b) u) = a*(b+a*sin (u 0)) := by
  have p := mul_pos ha (helper_torus_positive h ⟨ha.le,le_rfl⟩ (u 0))
  rw [example_10_47_normal,helper_length,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos p,← helper_length,example_10_47_unit_length,mul_one]
noncomputable abbrev TubeAreaDensity := @example_10_47_density

theorem example_10_47_area (ha : 0 < a) (h : a < b) :
    definition_10_46_area (Z a b) D = 4*π^2*a*b := by
  let v : R 2 := ![2*π,2*π]
  let μ := fun i => volume.restrict (Icc 0 (v i))
  have e : volume.restrict D = Measure.pi μ := by
    rw [show D = Set.univ.pi (fun i => Icc 0 (v i)) by
      ext y; simp [v]; intros; rfl,volume_pi,Measure.restrict_pi_pi]
  let g : Fin 2 → ℝ → ℝ := ![fun t => a*(b+a*sin t),fun _ => 1]
  have l (u : R 2) : a*(b+a*sin (u 0)) = ∏ i, g i (u i) := by simp [Fin.prod_univ_succ,g]
  simp only [definition_10_46_area,definition_10_46_integral,Pi.one_apply,one_mul,
    example_10_47_density ha h,l]
  rw [e,integral_fintype_prod_eq_prod]
  have H (i : Fin 2) : (∫ t, g i t ∂μ i) = ∫ t in (0:ℝ)..v i, g i t := by
    have p : 0 ≤ v i := by fin_cases i <;> simp [v] <;> positivity
    rw [intervalIntegral.integral_of_le p]
    exact integral_Icc_eq_integral_Ioc
  simp_rw [H]
  have u : IntervalIntegrable (fun t => a*sin t) volume 0 (2*π) :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  simp [Fin.prod_univ_succ,g,v,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const u]
  <;> ring
noncomputable abbrev TubeSurfaceArea := @example_10_47_area

theorem example_10_47_outward (ha : 0 < a) (h : a < b) (u : R 2)
    {t : ℝ} (p : 0 < t) (q : a + t < b) :
    Z a b u + t • ν u ∉ T b '' K a := by
  have e : Z a b u + t • ν u = Z (a+t) b u := by
    funext i; fin_cases i <;> simp [example_10_47_surface,example_10_47,example_10_47_unit] <;> ring
  rw [e,example_10_47_range ha h,mem_setOf,example_10_47_surface,helper_torus_radius]
  have r := helper_torus_positive q (show a+t ∈ Icc 0 (a+t) from ⟨by positivity,le_rfl⟩) (u 0)
  simp [example_10_47,sqrt_sq r.le]
  nlinarith [congrArg (fun z => (a+t)^2*z) (cos_sq_add_sin_sq (u 0))]
noncomputable abbrev OutwardTorusDirection := @example_10_47_outward

theorem example_10_47_top (ha : 0 < a) (h : a < b) :
    IsGreatest ((fun x : R 3 => x 2) '' (T b '' K a)) (b+a) ∧
    N (Z a b) ![π/2,π/2] = (a*(b+a)) • (vec 2 : R 3) := by
  constructor
  · constructor
    · refine ⟨T b ![a,π/2,π/2],⟨_,?_,rfl⟩,?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [pi_pos]
      simp [example_10_47]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have l : x 0 ∈ Icc 0 a := ⟨hx.1 0,hx.2 0⟩
    exact (mul_le_of_le_one_right (helper_torus_positive h l _).le (sin_le_one (x 2))).trans
      (by linarith [mul_le_of_le_one_right l.1 (sin_le_one (x 1)),l.2])
  rw [example_10_47_normal]
  funext i; fin_cases i <;> simp [example_10_47_unit,Pi.single_apply]
noncomputable abbrev UppermostTubePoint := @example_10_47_top

theorem example_10_47_inner (b : ℝ) (A : (Fin 2 → Fin 3) → (R 3) → ℝ) :
    F A D (Z 0 b) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  refine Finset.sum_eq_zero fun I _ => mul_eq_zero_of_right _ ?_
  rw [definition_10_11_matrix _ ((helper_surface_smooth 0 b).differentiable (by simp) u),
    Matrix.det_fin_two]
  simp [helper_surface_derivative,helper_torus_derivative,Pi.single_apply,
    show (![0,0,0] : R 3) = 0 by funext i; fin_cases i <;> rfl]
noncomputable abbrev InnerFaceVanishes := @example_10_47_inner

theorem example_10_47_boundary (a b : ℝ) (A : (Fin 2 → Fin 3) → (R 3) → ℝ) :
    let U := Icc (0 : R 2) ![a,2*π]
    F A D (Z a b) - F A D (Z 0 b) -
      (F A U (fun x => T b ![x 0,2*π,x 1]) - F A U (fun x => T b ![x 0,0,x 1])) +
      (F A U (fun x => T b ![x 0,x 1,2*π]) - F A U (fun x => T b ![x 0,x 1,0])) =
      F A D (Z a b) := by
  intro U
  rw [example_10_47_inner,funext (fun x => (example_10_47_period b x).1),
    funext (fun x => (example_10_47_period b x).2)]
  ring
noncomputable abbrev TorusBoundaryCancellation := @example_10_47_boundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
