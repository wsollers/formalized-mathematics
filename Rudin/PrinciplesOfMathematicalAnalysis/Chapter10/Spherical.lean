import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Ellipse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real
open scoped Real
local notation "R" n:max => Fin n → ℝ
variable {a b : ℝ}

def example_10_12_c (u : R 3) : R 3 :=
  ![u 0 * sin (u 1) * cos (u 2),u 0 * sin (u 1) * sin (u 2),u 0 * cos (u 1)]
noncomputable abbrev SphericalCoordinates := @example_10_12_c

def example_10_12_domain : Set (R 3) := Icc 0 ![1,π,2*π]
noncomputable abbrev SphericalParameterCell := @example_10_12_domain

theorem example_10_12_smooth : ContDiff ℝ 1 example_10_12_c := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [example_10_12_c] <;> fun_prop
noncomputable abbrev SmoothSphericalCoordinates := @example_10_12_smooth

set_option maxHeartbeats 1000000 in
theorem example_10_12_det (u : R 3) :
    definition_10_11_jacobian id example_10_12_c u = (u 0)^2 * sin (u 1) := by
  let p (i : Fin 3) : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d (i : Fin 3) : HasFDerivAt (fun x : R 3 => x i) (p i) u := (p i).hasFDerivAt
  have D := (example_10_12_smooth.differentiable one_ne_zero u)
  have h (i : Fin 3) : fderiv ℝ (fun x => example_10_12_c x i) u =
      (p i).comp (fderiv ℝ example_10_12_c u) :=
    ((p i).hasFDerivAt.comp u D.hasFDerivAt).fderiv
  rw [definition_10_11_matrix _ D]
  have e : (Matrix.of fun i j : Fin 3 =>
      fderiv ℝ example_10_12_c u (Pi.single j 1) (id i)) =
      Matrix.of fun i j : Fin 3 =>
        fderiv ℝ (fun x => example_10_12_c x i) u (Pi.single j 1) := by
    ext i j; simp only [Matrix.of_apply]; rw [h]; rfl
  rw [e,Matrix.det_fin_three]
  have x := ((d 0).mul (d 1).sin).mul (d 2).cos
  have y := ((d 0).mul (d 1).sin).mul (d 2).sin
  have z := (d 0).mul (d 1).cos
  simp only [Matrix.of_apply,example_10_12_c,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,x.fderiv,y.fderiv,z.fderiv]
  simp only [show (fun x : R 3 => x 0 * sin (x 1) * cos (x 2)) =
    ((fun x : R 3 => x 0) * (fun x => sin (x 1))) * (fun x => cos (x 2)) from rfl,
    show (fun x : R 3 => x 0 * sin (x 1) * sin (x 2)) =
    ((fun x : R 3 => x 0) * (fun x => sin (x 1))) * (fun x => sin (x 2)) from rfl,
    show (fun x : R 3 => x 0 * cos (x 1)) =
    (fun x : R 3 => x 0) * (fun x => cos (x 1)) from rfl,x.fderiv,y.fderiv,z.fderiv]
  simp [p,Pi.single_apply]
  have Z := z.fderiv
  change fderiv ℝ (fun x : R 3 => x 0 * cos (x 1)) u = _ at Z
  simp [Z,p,Pi.single_apply]
  linear_combination (u 0)^2 * sin (u 1) *
    ((sin (u 1)^2 + cos (u 1)^2) * sin_sq_add_cos_sq (u 2) + sin_sq_add_cos_sq (u 1))
noncomputable abbrev SphericalJacobian := @example_10_12_det

local notation "S" => example_10_12_c
local notation "D" => example_10_12_domain

theorem helper_radial (x y : ℝ) :
    ∃ r t : ℝ, 0 ≤ r ∧ r^2 = x^2+y^2 ∧ t ∈ Icc 0 (2*π) ∧ r*cos t = x ∧ r*sin t = y := by
  let r := √(x^2+y^2)
  have e : r^2 = x^2+y^2 := sq_sqrt (by positivity)
  have p : 0 ≤ r := sqrt_nonneg _
  by_cases b : r = 0
  · exact ⟨r,0,p,e,⟨le_rfl,by positivity⟩,by rw [b,zero_mul]; nlinarith,
      by rw [b,zero_mul]; nlinarith⟩
  obtain ⟨t,h,c,s⟩ := helper_angle (x := x/r) (y := y/r) (by field_simp; linarith)
  exact ⟨r,t,p,e,h,by rw [c]; field_simp,by rw [s]; field_simp⟩
noncomputable abbrev PlanarRadiusAngle := @helper_radial

theorem helper_spherical_length (u : R 3) : ∑ i, (S u i)^2 = (u 0)^2 := by
  simp [Fin.sum_univ_succ,example_10_12_c]
  linear_combination (u 0)^2 * sin (u 1)^2 * sin_sq_add_cos_sq (u 2) +
    (u 0)^2 * sin_sq_add_cos_sq (u 1)
noncomputable abbrev SphericalRadiusSquared := @helper_spherical_length

theorem example_10_12_ball : S '' D = {x : R 3 | ∑ i, (x i)^2 ≤ 1} := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [mem_setOf_eq,helper_spherical_length]
    exact (sq_le_one_iff₀ (h.1 0)).mpr (h.2 0)
  intro hx
  obtain ⟨q,p,hq,Q,hp,c,s⟩ := helper_radial (x 0) (x 1)
  obtain ⟨r,t,hr,rad,ht,a,b⟩ := helper_radial (x 2) q
  have h : r ≤ 1 := by
    simp [Fin.sum_univ_succ] at hx
    nlinarith
  obtain ⟨z,hz,f,g⟩ : ∃ z ∈ Icc 0 π, r*cos z = x 2 ∧ r*sin z = q := by
    rcases le_total t π with j|j
    · exact ⟨t,⟨ht.1,j⟩,a,b⟩
    have m : sin t ≤ 0 := by
      have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith : 2*π-t ≤ π)
      rwa [sin_two_pi_sub,neg_nonneg] at h
    have l := mul_nonpos_of_nonneg_of_nonpos hr m
    exact ⟨2*π-t,⟨sub_nonneg.mpr ht.2,by linarith⟩,by rw [cos_two_pi_sub,a],
      by rw [sin_two_pi_sub,mul_neg]; linarith⟩
  refine ⟨![r,z,p],?_,?_⟩
  · constructor <;> intro i <;> fin_cases i <;>
      simp [hr,h,hz.1,hz.2,hp.1,hp.2]
  funext i
  fin_cases i <;> simp [example_10_12_c,f,g,c,s]
noncomputable abbrev SphericalImage := @example_10_12_ball

theorem example_10_12_injective : InjOn S (interior D) ∧ ¬ InjOn S D := by
  let v : R 3 := ![1,π,2*π]
  have m (u : R 3) (h : u ∈ interior D) : ∀ i, u i ∈ Ioo 0 (v i) := by
    rw [show D = Set.univ.pi (fun i => Icc 0 (v i)) by
      ext y; simp [example_10_12_domain,v]; intros; rfl,interior_pi_set (finite_univ)] at h
    exact fun i => by simpa only [interior_Icc] using h i (mem_univ _)
  constructor
  · intro u hu w hw e
    have a := m u hu
    have b := m w hw
    have r : u 0 = w 0 := by
      have z := helper_spherical_length u
      rw [e,helper_spherical_length] at z
      nlinarith [(a 0).1,(b 0).1]
    have t : u 1 = w 1 := by
      apply injOn_cos (Ioo_subset_Icc_self (a 1)) (Ioo_subset_Icc_self (b 1))
      apply mul_left_cancel₀ (a 0).1.ne'
      have h : u 0*cos (u 1) = w 0*cos (w 1) := congrFun e 2
      rwa [← r] at h
    have pos := mul_pos (a 0).1 (sin_pos_of_pos_of_lt_pi (a 1).1 (a 1).2)
    have c : cos (u 2) = cos (w 2) := by
      apply mul_left_cancel₀ pos.ne'
      have h : u 0*sin (u 1)*cos (u 2) = w 0*sin (w 1)*cos (w 2) := congrFun e 0
      rwa [← r,← t] at h
    have s : sin (u 2) = sin (w 2) := by
      apply mul_left_cancel₀ pos.ne'
      have h : u 0*sin (u 1)*sin (u 2) = w 0*sin (w 1)*sin (w 2) := congrFun e 1
      rwa [← r,← t] at h
    have U : u 2 ∈ Ioo 0 (2*π) := a 2
    have W : w 2 ∈ Ioo 0 (2*π) := b 2
    have q : u 2 = w 2 := sub_eq_zero.mp
      ((cos_eq_one_iff_of_lt_of_lt (by linarith [U.1,W.2] : -(2*π) < u 2 - w 2)
        (by linarith [U.2,W.1])).mp (by rw [cos_sub,c,s,← sq,← sq,cos_sq_add_sin_sq]))
    funext i
    fin_cases i <;> assumption
  intro h
  have a : (0 : R 3) ∈ D := by
    refine ⟨le_rfl,?_⟩
    intro i; fin_cases i <;> simp <;> positivity
  have b : ![0,π,0] ∈ D := by
    constructor <;> intro i <;> fin_cases i <;> simp <;> positivity
  have e := congrFun (h a b (by simp [example_10_12_c])) 1
  exact pi_pos.ne (show 0 = π from e)
noncomputable abbrev SphericalInteriorInjection := @example_10_12_injective

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
