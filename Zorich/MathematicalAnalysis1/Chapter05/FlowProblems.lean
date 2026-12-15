import Zorich.MathematicalAnalysis1.Chapter05.SpecialPrimitives

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set

def linearFall (g t : ℝ) := 50*t-2500/g*(1-exp (-g*t/50))
def linearSpeed (g t : ℝ) := 50*(1-exp (-g*t/50))
def squareFall (g t : ℝ) := 2500/g*log (cosh (g*t/50))
def squareSpeed (g t : ℝ) := 50*tanh (g*t/50)

-- 350:13-19 exercise LinearFallTime | Starting from rest, terminal velocity 50, drop 1000 m: unique nonnegative root between 20 and 20+50/g seconds.
theorem exercise_5_7_9_a {g : ℝ} (h : 0 < g) :
    linearFall g 0 = 0 ∧ linearSpeed g 0 = 0 ∧
    (∀ t, HasDerivAt (linearFall g) (linearSpeed g t) t ∧
      HasDerivAt (linearSpeed g) (g*(1-linearSpeed g t/50)) t) ∧
    ∃! t, t ∈ Icc (20:ℝ) (20+50/g) ∧ linearFall g t = 1000 := by
  have d (t : ℝ) := (((hasDerivAt_id' t).const_mul (-g)).div_const 50).exp
  have p (t : ℝ) : HasDerivAt (linearFall g) (linearSpeed g t) t := by
    convert! ((hasDerivAt_id' t).const_mul 50).sub (((d t).const_sub 1).const_mul (2500/g)) using 1
    unfold linearSpeed; field_simp <;> ring
  refine ⟨by simp [linearFall],by simp [linearSpeed],fun t => ⟨p t,?_⟩,?_⟩
  · convert! ((d t).const_sub 1).const_mul 50 using 1
    unfold linearSpeed; ring
  have a : (20:ℝ) ≤ 20+50/g := le_add_of_nonneg_right (by positivity)
  have c : Continuous (linearFall g) := continuous_iff_continuousAt.mpr fun t => (p t).continuousAt
  have l : linearFall g 20 ≤ 1000 := by
    have z : exp (-g*20/50) < 1 := exp_lt_one_iff.mpr (by linarith)
    unfold linearFall; nlinarith [mul_nonneg (show 0 ≤ 2500/g by positivity) (sub_nonneg.mpr z.le)]
  have r : 1000 ≤ linearFall g (20+50/g) := by
    unfold linearFall; field_simp; linarith [exp_pos (-((20*g+50)/50))]
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc a c.continuousOn
    (show (1000:ℝ) ∈ Icc (linearFall g 20) (linearFall g (20+50/g)) from ⟨l,r⟩)
  have m : StrictMonoOn (linearFall g) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) c.continuousOn
    intro u hu; rw [interior_Ici,mem_Ioi] at hu
    rw [(p u).deriv]; unfold linearSpeed
    exact mul_pos (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith)))
  refine ⟨t,⟨ht,e⟩,fun u k => m.injOn ?_ ?_ (k.2.trans e.symm)⟩
  · exact le_trans (by norm_num : (0:ℝ) ≤ 20) k.1.1
  exact le_trans (by norm_num : (0:ℝ) ≤ 20) ht.1

-- 350:13-19 exercise QuadraticFallTime | Same rest and terminal data. Invert log cosh on the positive time branch, assuming constant density.
theorem exercise_5_7_9_b {g : ℝ} (h : 0 < g) :
    squareFall g 0 = 0 ∧ squareSpeed g 0 = 0 ∧
    (∀ t, HasDerivAt (squareFall g) (squareSpeed g t) t ∧
      HasDerivAt (squareSpeed g) (g*(1-(squareSpeed g t/50)^2)) t) ∧
    (∀ t, 0 ≤ t → (squareFall g t = 1000 ↔ t = 50/g*arcosh (exp (2*g/5)))) := by
  refine ⟨by simp [squareFall],by simp [squareSpeed],?_,?_⟩
  · intro t
    have d := ((hasDerivAt_id' t).const_mul g).div_const 50
    have z := cosh_pos (g*t/50)
    constructor
    · convert! (d.cosh.log z.ne').const_mul (2500/g) using 1
      unfold squareSpeed; rw [tanh_eq_sinh_div_cosh]; field_simp <;> ring
    convert! ((p330_l45 _).comp t d).const_mul 50 using 1
    unfold squareSpeed; rw [tanh_eq_sinh_div_cosh]; field_simp
    nlinarith [congrArg (fun u => g*u) (cosh_sq_sub_sinh_sq (g*t/50))]
  intro t ht
  constructor
  · intro q
    have e : log (cosh (g*t/50)) = 2*g/5 := by
      unfold squareFall at q; field_simp at q; linarith
    rw [← e,exp_log (cosh_pos _),arcosh_cosh (by positivity)]; field_simp
  intro q; rw [q]; unfold squareFall
  rw [show g*(50/g*arcosh (exp (2*g/5)))/50 = arcosh (exp (2*g/5)) by field_simp,
    cosh_arcosh (one_le_exp_iff.mpr (by positivity)),log_exp]; field_simp <;> ring

-- 350:20-26 exercise DrainingCylinder | Torricelli balance gives a constant negative derivative of √H up to emptying; the half-volume datum fixes the total minutes.
theorem exercise_5_7_10 (H : ℝ → ℝ) (c T : ℝ) (hc : 0 < c) (ht : 5 ≤ T)
    (p : ∀ t ∈ Ico 0 T, 0 < H t ∧ HasDerivAt H (-2*c*√(H t)) t)
    (q : ContinuousOn H (Icc 0 T)) (e : H T = 0) (k : H 5 = H 0/2) :
    T = 5*(2+√2) := by
  have u : ContinuousOn (fun t => √(H t)+c*t) (Icc 0 T) :=
    q.sqrt.add (continuous_const.mul continuous_id).continuousOn
  have v := (corollary_5_3_2 u).mp (by
    intro t h
    obtain ⟨r,s⟩ := p t ⟨h.1.le,h.2⟩
    convert! (s.sqrt r.ne').add ((hasDerivAt_id' t).const_mul c) using 1
    have l := sqrt_pos.mpr r
    field_simp <;> ring)
  have a := v 0 ⟨le_rfl,by linarith⟩ T ⟨by linarith,le_rfl⟩
  have b := v 5 ⟨by norm_num,ht⟩ T ⟨by linarith,le_rfl⟩
  simp only [e,sqrt_zero,mul_zero,add_zero,zero_add,k,sqrt_div (p 0 ⟨le_rfl,by linarith⟩).1.le] at a b
  rw [a] at b
  have r : √2 ≠ 0 := by positivity
  have f : T/√2 + 5 = T := by
    apply mul_left_cancel₀ hc.ne'
    rw [mul_add,← mul_div_assoc]
    exact b
  field_simp at f
  have s := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [congrArg (fun x => x*√2) f,congrArg (fun x => x*T) s]

-- 350:27-29 exercise ConstantDrainProfile | Cross-section πr² must scale as √H. Equivalently height is proportional to radius to the fourth power.
theorem exercise_5_7_11 (r H g A v : ℝ) (hr : 0 ≤ r) (hH : 0 ≤ H) (hg : 0 < g)
    (hA : 0 < A) (hv : 0 < v) :
    π*r^2*v = A*(0.6*√(2*g*H)) ↔ H = (π*v/(0.6*A))^2*r^4/(2*g) := by
  rw [show A*(0.6*√(2*g*H)) = √(2*g*H)*(0.6*A) by ring,
    ← div_eq_iff (by positivity : (0.6:ℝ)*A ≠ 0),eq_comm,
    sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  constructor <;> intro e <;> field_simp at e ⊢ <;> nlinarith

-- 350:30-33 exercise WorkshopMixing | Percent units, perfect mixing and a constant source s per minute; 1000/10000 gives one-tenth turnover per minute.
theorem exercise_5_7_12 (C : ℝ → ℝ) (s : ℝ) (hi : C 0 = 0.04) (hm : C 30 = 0.12)
    (p : ∀ t ∈ Icc 0 300, HasDerivAt C (s+(0.04-C t)*1000/10000) t) :
    C 300 = 0.04+0.08*(1-exp (-30))/(1-exp (-3)) := by
  have e (t : ℝ) (h : t ∈ Icc 0 300) : C t = 0.04+10*s*(1-exp (-t/10)) := by
    have k := p314_l19 (f := C) (α := -1/10) (b := s+0.004) h.1 (by
      intro x hx; convert! p x ⟨hx.1,hx.2.trans h.2⟩ using 1; ring)
    rw [k,if_neg (by norm_num),hi,show -1/10*t = -t/10 by ring]; ring
  have m := e 30 ⟨by norm_num,by norm_num⟩
  rw [hm,show -(30:ℝ)/10 = -3 by norm_num] at m
  have z : 0 < 1-exp (-3) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  rw [e 300 ⟨by norm_num,le_rfl⟩,show -(300:ℝ)/10 = -30 by norm_num]
  field_simp; nlinarith [congrArg (fun x => x*(1-exp (-30))) m]

abbrev LinearFallTime := @exercise_5_7_9_a
abbrev QuadraticFallTime := @exercise_5_7_9_b
abbrev DrainingCylinder := @exercise_5_7_10
abbrev ConstantDrainProfile := @exercise_5_7_11
abbrev WorkshopMixing := @exercise_5_7_12

end
end Zorich.MathematicalAnalysis1.Chapter05
