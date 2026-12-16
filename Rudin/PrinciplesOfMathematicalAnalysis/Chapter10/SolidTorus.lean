import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Spherical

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

def example_10_47_cell (a : ℝ) := Icc (0 : R 3) ![a,2*π,2*π]
noncomputable abbrev TorusCell := @example_10_47_cell
local notation "K" => example_10_47_cell

def example_10_47 (b : ℝ) (x : R 3) : R 3 :=
  ![x 0 * cos (x 1),(b+x 0 * sin (x 1))*cos (x 2),(b+x 0 * sin (x 1))*sin (x 2)]
noncomputable abbrev SolidTorusMap := @example_10_47
local notation "T" => example_10_47

theorem helper_torus_positive (h : a < b) {t : ℝ} (l : t ∈ Icc 0 a) (u : ℝ) :
    0 < b + t*sin u := by
  nlinarith [l.2,mul_le_mul_of_nonneg_left (neg_one_le_sin u) l.1]
noncomputable abbrev PositiveTubeRadius := @helper_torus_positive

theorem helper_torus_radius (b : ℝ) (x : R 3) :
    (T b x 1)^2 + (T b x 2)^2 = (b+x 0*sin (x 1))^2 := by
  simp [example_10_47]
  linear_combination (b+x 0*sin (x 1))^2 * cos_sq_add_sin_sq (x 2)
noncomputable abbrev TubeRadiusSquared := @helper_torus_radius

theorem example_10_47_range (ha : 0 < a) (h : a < b) :
    T b '' K a = {y : R 3 | (y 0)^2 + (√((y 1)^2+(y 2)^2)-b)^2 ≤ a^2} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have u : x 0 ∈ Icc 0 a := ⟨hx.1 0,hx.2 0⟩
    rw [mem_setOf,helper_torus_radius,sqrt_sq (helper_torus_positive h u _).le,add_sub_cancel_left]
    change (x 0 * cos (x 1))^2 + _ ≤ _
    nlinarith [congrArg (fun z => (x 0)^2*z) (cos_sq_add_sin_sq (x 1)),u.1,u.2]
  intro hy
  obtain ⟨r,v,p,q,m,c,s⟩ := helper_radial (y 1) (y 2)
  rw [mem_setOf,← q,sqrt_sq p] at hy
  obtain ⟨t,u,l,e,j,d,f⟩ := helper_radial (y 0) (r-b)
  refine ⟨![t,u,v],⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i
    exact l
    exact j.1
    exact m.1
  · intro i; fin_cases i
    · change t ≤ a; nlinarith
    exact j.2
    exact m.2
  funext i
  fin_cases i <;> simp [example_10_47,d,f,c,s]
noncomputable abbrev SolidTorusImage := @example_10_47_range

theorem helper_angle_unique {s t : ℝ} (p : s ∈ Ioo 0 (2*π)) (q : t ∈ Ioo 0 (2*π))
    (c : cos s = cos t) (u : sin s = sin t) : s = t :=
  sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (by linarith [p.1,q.2] : -(2*π) < s-t)
    (by linarith [p.2,q.1])).mp (by rw [cos_sub,c,u,← sq,← sq,cos_sq_add_sin_sq]))
noncomputable abbrev UniqueInteriorAngle := @helper_angle_unique

theorem helper_torus_interior {x : R 3} (h : x ∈ interior (K a)) :
    ∀ i, x i ∈ Ioo 0 (![a,2*π,2*π] i) := by
  rw [show K a = Set.univ.pi (fun i => Icc 0 (![a,2*π,2*π] i)) by
    ext y; simp [example_10_47_cell]; intros; rfl,interior_pi_set (finite_univ)] at h
  exact fun i => by simpa only [interior_Icc] using h i (mem_univ _)
noncomputable abbrev InteriorTubeCoordinates := @helper_torus_interior

theorem example_10_47_injective (h : a < b) : InjOn (T b) (interior (K a)) := by
  intro x hx y hy e
  have m := helper_torus_interior hx
  have l := helper_torus_interior hy
  have p := helper_torus_positive h (Ioo_subset_Icc_self (m 0)) (x 1)
  have q := helper_torus_positive h (Ioo_subset_Icc_self (l 0)) (y 1)
  have z : b+x 0*sin (x 1) = b+y 0*sin (y 1) := by
    have t := helper_torus_radius b x
    rw [e,helper_torus_radius] at t
    nlinarith
  have u : x 2 = y 2 := by
    apply helper_angle_unique (m 2) (l 2)
    · apply mul_left_cancel₀ p.ne'
      have c : (b+x 0*sin (x 1))*cos (x 2) = (b+y 0*sin (y 1))*cos (y 2) := congrFun e 1
      rwa [← z] at c
    apply mul_left_cancel₀ p.ne'
    have c : (b+x 0*sin (x 1))*sin (x 2) = (b+y 0*sin (y 1))*sin (y 2) := congrFun e 2
    rwa [← z] at c
  have c : x 0*cos (x 1) = y 0*cos (y 1) := congrFun e 0
  have s := add_left_cancel z
  have r : x 0 = y 0 := by
    have w (t v : ℝ) : (t*cos v)^2+(t*sin v)^2 = t^2 := by
      linear_combination t^2 * cos_sq_add_sin_sq v
    have j := w (x 0) (x 1)
    rw [c,s,w] at j
    nlinarith [(m 0).1,(l 0).1]
  rw [← r] at c s
  have i := helper_angle_unique (m 1) (l 1) (mul_left_cancel₀ (m 0).1.ne' c)
    (mul_left_cancel₀ (m 0).1.ne' s)
  funext j
  fin_cases j <;> assumption
noncomputable abbrev TorusInteriorInjective := @example_10_47_injective

theorem helper_torus_smooth (b : ℝ) : ContDiff ℝ 2 (T b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [example_10_47] <;> fun_prop
noncomputable abbrev SmoothTubeMap := @helper_torus_smooth

theorem helper_torus_derivative (b : ℝ) (x w : R 3) :
    let r := b + x 0 * sin (x 1)
    let s := w 0 * sin (x 1) + x 0 * (cos (x 1) * w 1)
    fderiv ℝ (T b) x w =
      ![w 0 * cos (x 1) - x 0 * sin (x 1) * w 1,
        s*cos (x 2) - r*sin (x 2)*w 2,s*sin (x 2) + r*cos (x 2)*w 2] := by
  intro r s
  let l (i : Fin 3) : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i) : HasFDerivAt (fun y : R 3 => y i) (l i) x := (l i).hasFDerivAt
  have d := (helper_torus_smooth b).differentiable (by simp) x
  have e (i : Fin 3) : fderiv ℝ (T b) x w i =
      fderiv ℝ (fun y => T b y i) x w := by
    change _ = fderiv ℝ (l i ∘ T b) x w
    rw [((l i).hasFDerivAt.comp x d.hasFDerivAt).fderiv]
    rfl
  have a := ((h 0).mul (h 1).sin).const_add b
  have f := ((h 0).mul (h 1).cos).fderiv
  have g := (a.mul (h 2).cos).fderiv
  have j := (a.mul (h 2).sin).fderiv
  change fderiv ℝ (fun x : R 3 => x 0*cos (x 1)) x = _ at f
  change fderiv ℝ (fun x : R 3 => (b+x 0*sin (x 1))*cos (x 2)) x = _ at g
  change fderiv ℝ (fun x : R 3 => (b+x 0*sin (x 1))*sin (x 2)) x = _ at j
  funext i
  rw [e]
  fin_cases i <;> simp [example_10_47,f,g,j,l,s,r] <;> ring
noncomputable abbrev TubeDerivative := @helper_torus_derivative

theorem example_10_47_det (b : ℝ) (x : R 3) :
    (fderiv ℝ (T b) x).det = x 0 * (b + x 0 * sin (x 1)) := by
  change J id (T b) x = _
  rw [definition_10_11_matrix _ ((helper_torus_smooth b).differentiable (by simp) x),Matrix.det_fin_three]
  simp [helper_torus_derivative,Pi.single_apply]
  linear_combination x 0 * (b + x 0 * sin (x 1)) *
    ((sin (x 1)^2 + cos (x 1)^2) * sin_sq_add_cos_sq (x 2) + sin_sq_add_cos_sq (x 1))
noncomputable abbrev TubeJacobian := @example_10_47_det

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
