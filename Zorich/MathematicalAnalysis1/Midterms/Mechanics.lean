import Zorich.MathematicalAnalysis1.Chapter05.ComplexProblems
import Zorich.MathematicalAnalysis1.Chapter08.Fields

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Filter Set Real Topology

-- 567:3-14 Euler limit with the radial factor and imaginary phase separated.
theorem midterm_2_8 (x y : ℝ) :
    let z := (x:ℂ)+y*Complex.I
    let e := (cos y:ℂ)+Complex.I*sin y
    Tendsto (fun n : ℕ => (1+z/n)^n) atTop (𝓝 ((exp x:ℂ)*e)) ∧
    Complex.exp (y*Complex.I) = e ∧ Complex.exp z = (exp x:ℂ)*e := by
  intro z e
  have a : Complex.exp (y*Complex.I) = e := by rw [Complex.exp_mul_I]; simp [e,mul_comm]
  have b : Complex.exp z = (exp x:ℂ)*e := by unfold z; rw [Complex.exp_add,a,← Complex.ofReal_exp]
  exact ⟨b ▸ (Chapter05.exercise_5_5_3 z).1,a,b⟩
abbrev ComplexEulerPolarLimit := @midterm_2_8

-- 567:15-16 Constant pressure on the wet part gives a paraboloid, including a possible dry core.
abbrev midterm_2_9 := @Chapter08.exercise_8_3_4_f_profile
abbrev RotatingGlassSurface := @midterm_2_9

-- 567:17-22 The tangent is the vanishing first variation along the displacement to the test point.
theorem midterm_2_10 (a b x y X Y : ℝ) (h : x^2/a^2+y^2/b^2 = 1) :
    HasDerivAt (fun t => (x+t*(X-x))^2/a^2+(y+t*(Y-y))^2/b^2)
      (2*(X*x/a^2+Y*y/b^2-1)) 0 ∧
    (2*(X*x/a^2+Y*y/b^2-1) = 0 ↔ X*x/a^2+Y*y/b^2 = 1) := by
  have d := hasDerivAt_id' (0:ℝ)
  refine ⟨?_,by constructor <;> intro <;> linarith⟩
  convert! (((((d.mul_const (X-x)).const_add x).pow 2).div_const (a^2)).add
    ((((d.mul_const (Y-y)).const_add y).pow 2).div_const (b^2))) using 1
  linear_combination 2*h
abbrev EllipseTangentLine := @midterm_2_10

-- 567:22-28 Normalize both rays by their focal lengths; the difference is a positive outward normal.
theorem midterm_2_10_rays (a b x y : ℝ) (ha : b < a) (hb : 0 < b)
    (h : x^2/a^2+y^2/b^2 = 1) :
    let c := √(a^2-b^2)
    let u := a+c*x/a
    let v := a-c*x/a
    0 < u ∧ 0 < v ∧ (x+c)^2+y^2 = u^2 ∧ (c-x)^2+y^2 = v^2 ∧
    ∃ k : ℝ, 0 < k ∧ (x+c)/u-(c-x)/v = k*(x/a^2) ∧ y/u-(-y)/v = k*(y/b^2) := by
  intro c u v
  have p := hb.trans ha
  have r : c^2 = a^2-b^2 := sq_sqrt (by nlinarith)
  have q : x^2 ≤ a^2 := (div_le_one (by positivity : 0 < a^2)).mp
    (by linarith [show 0 ≤ y^2/b^2 by positivity])
  have w : |c*x| < a^2 := by
    have m := mul_le_mul_of_nonneg_left q (sq_nonneg c)
    nlinarith [sq_abs (c*x),mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos p),
      congrArg (fun z => z*a^2) r]
  have i : 0 < u := by
    unfold u; rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ p]; linarith [(abs_lt.mp w).1]
  have j : 0 < v := sub_pos.mpr ((div_lt_iff₀ p).mpr (by linarith [(abs_lt.mp w).2]))
  have e : y^2*a^2 = b^2*(a^2-x^2) := by field_simp at h; linarith
  refine ⟨i,j,?_,?_,2*a*b^2/(u*v),by positivity,?_,?_⟩
  · unfold u; field_simp; linear_combination e+(a^2-x^2)*r
  · unfold v; field_simp; linear_combination e+(a^2-x^2)*r
  · rw [show 2*a*b^2/(u*v)*(x/a^2) = (2*b^2*x/a)/(u*v) by field_simp]
    rw [div_sub_div _ _ i.ne' j.ne']
    congr 1; unfold u v; field_simp; linear_combination -2*x*r
  · field_simp; unfold u v; ring
abbrev EllipticMirrorReflection := @midterm_2_10_rays

-- 567:29-32 A stationary summit with a vertical support force balances gravity and has no ground time.
theorem midterm_2_11_obstruction (g : ℝ) (hg : 0 < g) :
    let H := √(1/5:ℝ)
    let r := fun _ : ℝ => ((0:ℝ),H)
    (∀ t, (r t).1^2+5*(r t).2^2 = 1 ∧ HasDerivAt r 0 t ∧
      HasDerivAt (deriv r) ((0,-g)+(0,g)) t) ∧ ¬ ∃ t, (r t).2 = 0 := by
  intro H r
  have h : 0 < H := by unfold H; positivity
  have k : H^2 = 1/5 := sq_sqrt (by norm_num)
  refine ⟨fun t => ⟨by simp [r,k] <;> norm_num,hasDerivAt_const _ _,?_⟩,fun ⟨_,e⟩ => h.ne' e⟩
  simp [r]
  exact hasDerivAt_const t (0 : ℝ × ℝ)
abbrev SummitRestSolution := @midterm_2_11_obstruction

-- 567:29-32 No energy-conserving release from exact rest can start sliding, even on a short interval.
theorem midterm_2_11_rest (x y : ℝ → ℝ) (g T : ℝ) (hg : 0 < g) (ht : 0 ≤ T)
    (c : ContinuousOn x (Icc 0 T)) (start : x 0 = 0)
    (shape : ∀ t ∈ Icc 0 T, x t ^ 2 + 5*y t ^ 2 = 1 ∧ 0 ≤ y t)
    (motion : ∀ t ∈ Ioo 0 T, ∃ u v, HasDerivAt x u t ∧ HasDerivAt y v t ∧
      u^2+v^2 = 2*g*(√(1/5:ℝ)-y t)) :
    x T = 0 ∧ y T = √(1/5:ℝ) := by
  let H := √(1/5:ℝ)
  have hs : H^2 = 1/5 := sq_sqrt (by norm_num)
  let F := fun t => exp (-(1+g)*t)*x t^2
  have d (t) (l : t ∈ Ioo 0 T) : ∃ v, HasDerivAt F v t ∧ v ≤ 0 := by
    obtain ⟨u,v,dx,_,e⟩ := motion t l
    obtain ⟨k,p⟩ := shape t (Ioo_subset_Icc_self l)
    have hn : 0 < H := by unfold H; positivity
    have h : 2*(H-y t) ≤ x t^2 := by
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ H-y t) (by nlinarith : 0 ≤ 5*(H+y t)-2)]
    change u^2+v^2 = 2*g*(H-y t) at e
    have z : -(1+g)*x t^2+2*x t*u ≤ 0 := by
      nlinarith [sq_nonneg v,sq_nonneg (u-x t),mul_le_mul_of_nonneg_left h hg.le]
    refine ⟨_,((((hasDerivAt_id' t).const_mul (-(1+g))).exp).mul (dx.pow 2)),?_⟩
    convert! mul_nonpos_of_nonneg_of_nonpos (exp_pos (-(1+g)*t)).le z using 1
    norm_num; ring
  have m : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((by fun_prop :
      Continuous fun t : ℝ => exp (-(1+g)*t)).continuousOn.mul (c.pow 2))
    · rw [interior_Icc]; exact fun t l => (d t l).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]; intro t l; change deriv F t ≤ 0; rw [(d t l).choose_spec.1.deriv]; exact (d t l).choose_spec.2
  have b := m (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp [F,start] at b
  have z : x T = 0 := by
    by_contra h
    exact (not_lt_of_ge b) (by positivity)
  obtain ⟨k,p⟩ := shape T (right_mem_Icc.mpr ht)
  exact ⟨z,show y T = H by nlinarith [show 0 ≤ H by unfold H; positivity]⟩
abbrev ExactRestCannotLaunch := @midterm_2_11_rest

end
end Zorich.MathematicalAnalysis1.Midterms
