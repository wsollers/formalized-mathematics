import Kinsey.TopologyOfSurfaces.Chapter11.UnrolledCharts
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The plane rolled up onto the unit sphere without its two poles, and the
tangent fields on the sphere that come from fields on the rolled plane. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Real
open scoped ContDiff InnerProductSpace
noncomputable section

variable {n N : ℕ} {M : Set (Point N)}

/-- The derivative may be read off along lines. -/
lemma steep_line {F : Point n → M} (hF : ContDiff ℝ ∞ fun y => (F y).val) {y a : Point n}
    {b : Point N} (k : ∀ i, HasDerivAt (fun r : ℝ => (F (y+r•a)).val i) (b i) 0) :
    steep F y a = b := by
  have d : HasFDerivAt (fun y => (F y).val) (steep F y) (y+(0:ℝ)•a) := by
    rw [zero_smul,add_zero]
    exact (hF.differentiable (by simp) y).hasFDerivAt
  have l : HasDerivAt (fun r : ℝ => y+r•a) a 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add y
  have c := d.comp_hasDerivAt (0:ℝ) l
  ext i
  have p := (EuclideanSpace.proj i : Point N →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) c
  exact p.unique (k i)

private lemma line_at (y a : Point n) (i : Fin n) :
    HasDerivAt (fun r : ℝ => 2*π*(y+r•a) i) (2*π*a i) 0 := by
  have := (((hasDerivAt_id (0:ℝ)).mul_const (a i)).const_add (y i)).const_mul (2*π)
  simpa using this

/-- The point at height `s` along the cylinder and at the angle `t` of a full turn. -/
def roll (y : Point 2) : UnitTwoSphere :=
  ⟨!₂[cos (2*π*y 1)/cosh (2*π*y 0),sin (2*π*y 1)/cosh (2*π*y 0),tanh (2*π*y 0)],by
    have c := cosh_pos (2*π*y 0)
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    change (cos (2*π*y 1)/cosh (2*π*y 0))^2+(sin (2*π*y 1)/cosh (2*π*y 0))^2+(tanh (2*π*y 0))^2 = 1^2
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    rw [cosh_sq]
    linear_combination cos_sq_add_sin_sq (2*π*y 1)⟩

lemma roll_zero (y : Point 2) : (roll y).val 0 = cos (2*π*y 1)/cosh (2*π*y 0) := rfl
lemma roll_one (y : Point 2) : (roll y).val 1 = sin (2*π*y 1)/cosh (2*π*y 0) := rfl
lemma roll_two (y : Point 2) : (roll y).val 2 = tanh (2*π*y 0) := rfl

lemma globe_sum (p : UnitTwoSphere) : p.val 0^2+p.val 1^2+p.val 2^2 = 1 := by
  have := EuclideanSpace.norm_sq_eq p.val
  rw [norm_eq_of_mem_sphere p,Fin.sum_univ_three] at this
  simpa using this.symm

private lemma coordinate (i : Fin 2) : ContDiff ℝ ∞ fun y : Point 2 => 2*π*y i :=
  contDiff_const.mul (contDiff_euclidean.mp contDiff_id i)

lemma roll_smooth : ContDiff ℝ ∞ fun y => (roll y).val := contDiff_euclidean.mpr fun i => by
  have ch : ContDiff ℝ ∞ fun y : Point 2 => cosh (2*π*y 0) := (coordinate 0).cosh
  have ne (y : Point 2) : cosh (2*π*y 0) ≠ 0 := (cosh_pos _).ne'
  fin_cases i
  · exact (coordinate 1).cos.div ch ne
  · exact (coordinate 1).sin.div ch ne
  · change ContDiff ℝ ∞ fun y : Point 2 => tanh (2*π*y 0)
    simp only [tanh_eq_sinh_div_cosh]
    exact (coordinate 0).sinh.div ch ne

/-- The derivative of `roll`, written at the image point. -/
def frame (p : Point 3) (a : Point 2) : Point 3 :=
  !₂[2*π*(-(p 2*p 0*a 0)-p 1*a 1),2*π*(-(p 2*p 1*a 0)+p 0*a 1),2*π*((1-p 2^2)*a 0)]

lemma roll_steep (y a : Point 2) : steep roll y a = frame (roll y).val a := by
  refine steep_line roll_smooth fun i => ?_
  have s := line_at y a 0
  have t := line_at y a 1
  have ne : cosh (2*π*y 0) ≠ 0 := (cosh_pos _).ne'
  have ne' : cosh (2*π*(y+(0:ℝ)•a) 0) ≠ 0 := (cosh_pos _).ne'
  have z : y+(0:ℝ)•a = y := by rw [zero_smul,add_zero]
  fin_cases i
  · have k := t.cos.div s.cosh ne'
    have e : frame (roll y).val a 0 = (-sin (2*π*(y+(0:ℝ)•a) 1)*(2*π*a 1)*cosh (2*π*(y+(0:ℝ)•a) 0)-
        cos (2*π*(y+(0:ℝ)•a) 1)*(sinh (2*π*(y+(0:ℝ)•a) 0)*(2*π*a 0)))/
          cosh (2*π*(y+(0:ℝ)•a) 0)^2 := by
      rw [z]
      change 2*π*(-((roll y).val 2*(roll y).val 0*a 0)-(roll y).val 1*a 1) = _
      rw [roll_zero,roll_one,roll_two,tanh_eq_sinh_div_cosh]
      field_simp
      ring
    change HasDerivAt _ (frame (roll y).val a 0) 0
    rw [e]
    exact k
  · have k := t.sin.div s.cosh ne'
    have e : frame (roll y).val a 1 = (cos (2*π*(y+(0:ℝ)•a) 1)*(2*π*a 1)*cosh (2*π*(y+(0:ℝ)•a) 0)-
        sin (2*π*(y+(0:ℝ)•a) 1)*(sinh (2*π*(y+(0:ℝ)•a) 0)*(2*π*a 0)))/
          cosh (2*π*(y+(0:ℝ)•a) 0)^2 := by
      rw [z]
      change 2*π*(-((roll y).val 2*(roll y).val 1*a 0)+(roll y).val 0*a 1) = _
      rw [roll_zero,roll_one,roll_two,tanh_eq_sinh_div_cosh]
      field_simp
      ring
    change HasDerivAt _ (frame (roll y).val a 1) 0
    rw [e]
    exact k
  · have k := s.sinh.div s.cosh ne'
    have e : frame (roll y).val a 2 = (cosh (2*π*(y+(0:ℝ)•a) 0)*(2*π*a 0)*cosh (2*π*(y+(0:ℝ)•a) 0)-
        sinh (2*π*(y+(0:ℝ)•a) 0)*(sinh (2*π*(y+(0:ℝ)•a) 0)*(2*π*a 0)))/
          cosh (2*π*(y+(0:ℝ)•a) 0)^2 := by
      rw [z]
      change 2*π*((1-(roll y).val 2^2)*a 0) = _
      rw [roll_two,tanh_eq_sinh_div_cosh]
      field_simp
    change HasDerivAt (fun r : ℝ => tanh (2*π*(y+r•a) 0)) (frame (roll y).val a 2) 0
    simp only [tanh_eq_sinh_div_cosh]
    rw [e]
    exact k

lemma frame_norm (p : UnitTwoSphere) (a : Point 2) :
    ‖frame p.val a‖^2 = (2*π)^2*(1-p.val 2^2)*‖a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  change (2*π*(-(p.val 2*p.val 0*a 0)-p.val 1*a 1))^2+(2*π*(-(p.val 2*p.val 1*a 0)+p.val 0*a 1))^2+
    (2*π*((1-p.val 2^2)*a 0))^2 = _
  have g := globe_sum p
  have e : p.val 1^2 = 1-p.val 0^2-p.val 2^2 := by linarith
  linear_combination (2*π)^2*(p.val 2^2*a 0^2+a 1^2)*e

lemma frame_zero (p : Point 3) : frame p 0 = 0 := by
  ext i
  fin_cases i <;> simp [frame]

lemma frame_cont : Continuous fun x : Point 3 × Point 2 => frame x.1 x.2 := by
  have p (i : Fin 3) : Continuous fun x : Point 3 × Point 2 => x.1 i := by fun_prop
  have a (i : Fin 2) : Continuous fun x : Point 3 × Point 2 => x.2 i := by fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul ((((p 2).mul (p 0)).mul (a 0)).neg.sub ((p 1).mul (a 1)))
  · exact continuous_const.mul ((((p 2).mul (p 1)).mul (a 0)).neg.add ((p 0).mul (a 1)))
  · exact continuous_const.mul ((continuous_const.sub ((p 2).pow 2)).mul (a 0))

lemma roll_inside (y : Point 2) : (roll y).val 2^2 < 1 := tanh_sq_lt_one _

theorem roll_immersed : Immersed roll where
  smooth := roll_smooth
  inj y := (injective_iff_map_eq_zero _).mpr fun a e => by
    rw [roll_steep] at e
    have k := frame_norm (roll y) a
    rw [e,norm_zero] at k
    have h := roll_inside y
    have : ‖a‖^2 = 0 := by
      refine (mul_eq_zero.mp (k.symm.trans (by norm_num))).resolve_left (mul_pos (by positivity) ?_).ne'
      linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

lemma roll_open : IsOpenMap roll := roll_immersed.opened sphere_smooth

lemma roll_turn (x y : Point 2) (h : x 0 = y 0) (l : ℤ) (k : y 1 = x 1+l) : roll x = roll y := by
  refine Subtype.ext ?_
  have a : 2*π*y 1 = 2*π*x 1+l*(2*π) := by rw [k]; ring
  ext i
  fin_cases i
  · change (roll x).val 0 = (roll y).val 0
    rw [roll_zero,roll_zero,a,cos_add_int_mul_two_pi,h]
  · change (roll x).val 1 = (roll y).val 1
    rw [roll_one,roll_one,a,sin_add_int_mul_two_pi,h]
  · change (roll x).val 2 = (roll y).val 2
    rw [roll_two,roll_two,h]

lemma roll_eq (x y : Point 2) : roll x = roll y ↔ x 0 = y 0 ∧ ∃ l : ℤ, y 1 = x 1+l := by
  refine ⟨fun e => ?_,fun ⟨h,l,k⟩ => roll_turn x y h l k⟩
  have c (i : Fin 3) : (roll x).val i = (roll y).val i := by rw [e]
  have h : x 0 = y 0 := by
    have := tanh_injective (c 2)
    exact mul_left_cancel₀ (by positivity) this
  have ne : cosh (2*π*y 0) ≠ 0 := (cosh_pos _).ne'
  have c0 := c 0
  have c1 := c 1
  rw [roll_zero,roll_zero,h,div_left_inj' ne] at c0
  rw [roll_one,roll_one,h,div_left_inj' ne] at c1
  obtain ⟨l,hl⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp (Angle.cos_sin_inj c0.symm c1.symm)
  refine ⟨h,l,?_⟩
  have : 2*π*(y 1-x 1-l) = 0 := by linear_combination hl
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

lemma roll_onto {p : UnitTwoSphere} (h : p.val 2^2 < 1) : ∃ y, roll y = p := by
  have g := globe_sum p
  have b := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h)
  obtain ⟨σ,-,hσ⟩ := tanh_surjOn ⟨b.1,b.2⟩
  have cp := cosh_pos σ
  have id : 1-tanh σ^2 = (cosh σ^2)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith [cosh_sq σ]
  rw [hσ] at id
  let z : ℂ := ⟨p.val 0*cosh σ,p.val 1*cosh σ⟩
  have nz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,Complex.normSq_mk]
    have : p.val 0^2+p.val 1^2 = (cosh σ^2)⁻¹ := by linarith
    calc _ = (p.val 0^2+p.val 1^2)*cosh σ^2 := by ring
      _ = _ := by rw [this,inv_mul_cancel₀ (by positivity)]; norm_num
  have ze : z ≠ 0 := norm_ne_zero_iff.mp (by rw [nz]; norm_num)
  have ca : cos z.arg = p.val 0*cosh σ := by rw [Complex.cos_arg ze,nz,div_one]
  have sa : sin z.arg = p.val 1*cosh σ := by rw [Complex.sin_arg,nz,div_one]
  refine ⟨!₂[σ/(2*π),z.arg/(2*π)],Subtype.ext ?_⟩
  have y0 : 2*π*(!₂[σ/(2*π),z.arg/(2*π)] : Point 2) 0 = σ := by
    change 2*π*(σ/(2*π)) = σ
    field_simp
  have y1 : 2*π*(!₂[σ/(2*π),z.arg/(2*π)] : Point 2) 1 = z.arg := by
    change 2*π*(z.arg/(2*π)) = z.arg
    field_simp
  ext i
  fin_cases i
  · change (roll _).val 0 = p.val 0
    rw [roll_zero,y0,y1,ca]
    field_simp
  · change (roll _).val 1 = p.val 1
    rw [roll_one,y0,y1,sa]
    field_simp
  · change (roll _).val 2 = p.val 2
    rw [roll_two,y0,hσ]

lemma velocities_zero (p : M) : (0 : Point N) ∈ velocities M p.val :=
  ⟨fun _ => p.val,rfl,hasDerivAt_const _ _,Eventually.of_forall fun _ => p.2⟩

open Classical in
/-- The field on the sphere with the coordinates `g`, and zero at the poles. -/
def wrap (g : Point 2 → Point 2) (p : UnitTwoSphere) : Point 3 :=
  if h : p.val 2^2 < 1 then frame p.val (g (roll_onto h).choose) else 0

section wrap
variable {g : Point 2 → Point 2} (turn : ∀ x y, roll x = roll y → g x = g y)
include turn

lemma wrap_roll (y : Point 2) : wrap g (roll y) = steep roll y (g y) := by
  rw [wrap,dif_pos (roll_inside y),roll_steep,turn _ _ (roll_onto (roll_inside y)).choose_spec]

lemma wrap_unroll (y : Point 2) : unroll roll (wrap g) y = g y :=
  roll_immersed.unroll_eq (wrap_roll turn y).symm

lemma wrap_tangent (p : UnitTwoSphere) : wrap g p ∈ velocities (sphere (0 : Point 3) 1) p.val := by
  by_cases h : p.val 2^2 < 1
  · obtain ⟨y,rfl⟩ := roll_onto h
    rw [wrap_roll turn,roll_immersed.planes roll_open]
    exact ⟨_,rfl⟩
  · rw [wrap,dif_neg h]
    exact velocities_zero p

lemma wrap_zero (y : Point 2) : wrap g (roll y) = 0 ↔ g y = 0 := by
  rw [wrap_roll turn]
  exact ⟨fun e => roll_immersed.inj y (e.trans (map_zero _).symm),fun e => by rw [e,map_zero]⟩

omit turn in
lemma wrap_pole {p : UnitTwoSphere} (h : p.val 2^2 = 1) : wrap g p = 0 := by
  rw [wrap,dif_neg (by rw [h]; exact lt_irrefl _)]

lemma wrap_cont (hg : Continuous g) {B : ℝ} (bound : ∀ y, ‖g y‖ ≤ B) : Continuous (wrap g) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.val 2^2 < 1
  · obtain ⟨y,rfl⟩ := roll_onto h
    have c : Continuous fun z => wrap g (roll z) := by
      rw [show (fun z => wrap g (roll z)) = fun z => steep roll z (g z) from funext (wrap_roll turn)]
      exact roll_immersed.steep_cont.clm_apply hg
    exact (tendsto_map'_iff.mpr (c.tendsto y)).mono_left (roll_open.nhds_le y)
  · have e : p.val 2^2 = 1 := by
      have := globe_sum p
      nlinarith [sq_nonneg (p.val 0),sq_nonneg (p.val 1)]
    rw [ContinuousAt,wrap_pole e]
    have B0 : 0 ≤ B := (norm_nonneg _).trans (bound 0)
    have le (x : UnitTwoSphere) : ‖wrap g x‖ ≤ 2*π*√(1-x.val 2^2)*B := by
      by_cases k : x.val 2^2 < 1
      · rw [wrap,dif_pos k]
        have f := frame_norm x (g (roll_onto k).choose)
        have b := bound (roll_onto k).choose
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (by positivity))
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),f]
        have q := sq_sqrt (show 0 ≤ 1-x.val 2^2 by linarith)
        linear_combination -(2*π)^2*‖g (roll_onto k).choose‖^2*q
      · rw [wrap,dif_neg k,norm_zero]
        positivity
    refine squeeze_zero_norm le ?_
    have c : Continuous fun x : UnitTwoSphere => 2*π*√(1-x.val 2^2)*B := by fun_prop
    have := c.tendsto p
    rwa [e,sub_self,sqrt_zero,mul_zero,zero_mul] at this
end wrap

end
end Kinsey.TopologyOfSurfaces.Chapter11
