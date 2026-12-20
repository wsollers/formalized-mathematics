import Trench.IntroductionToRealAnalysis.Chapter06.JacobianTables

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix Real Filter
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (axis HasPartial)

def fit {n m : ℕ} (F : E n → E m) (a : E n) (b : E m) (A : Mat m n) :=
  F a = b ∧ D F a = A ∧
  Tendsto (fun x => ‖x-a‖⁻¹ • (F x-tangent b A a x)) (𝓝[≠] a) (𝓝 0)

lemma fitAt {n m : ℕ} {F : E n → E m} {a : E n} {b : E m} {A : Mat m n}
    (h : HasFDerivAt F (act A) a) (e : F a = b) : fit F a b A :=
  ⟨e,valueOfDerivative h,by simpa [tangent,p390_l82,← e,sub_add_eq_sub_sub,Approx,p390_l03] using error_iff.mpr h⟩

def mix (x : E 3) : E 3 :=
  !₂[x 0^2+x 1+2*x 2,cos (x 0+x 1+x 2),exp (x 0*x 1*x 2)]
def spiral (x : E 2) : E 2 := !₂[exp (x 0)*cos (x 1),exp (x 0)*sin (x 1)]
def cycling (x : E 3) : E 3 := !₂[x 0^2-x 1^2,x 1^2-x 2^2,x 2^2-x 0^2]
def polar (x : E 2) : E 2 := !₂[x 0*cos (x 1),x 0*sin (x 1)]
def latitude (x : E 3) : E 3 :=
  !₂[x 0*cos (x 1)*cos (x 2),x 0*sin (x 1)*cos (x 2),x 0*sin (x 2)]
def cylinder (x : E 3) : E 3 := !₂[x 0*cos (x 1),x 0*sin (x 1),x 2]

theorem exercise_6_2_12_a_corrected (x : E 3) :
    let s := -sin (x 0+x 1+x 2)
    let e := exp (x 0*x 1*x 2)
    D mix x = !![2*x 0,1,2;s,s,s;x 1*x 2*e,x 0*x 2*e,x 0*x 1*e] ∧
    J mix x = -e*s*(x 0*(1-2*x 0)*(x 1-x 2)-x 2*(x 0-x 1)) ∧
    fit mix !₂[1,-1,0] !₂[0,1,1] !![2,1,2;0,0,0;0,0,-1] := by
  intro s e
  have d (z : E 3) :
      let t := -sin (z 0+z 1+z 2)
      let w := exp (z 0*z 1*z 2)
      HasFDerivAt mix (act !![2*z 0,1,2;t,t,t;z 1*z 2*w,z 0*z 2*w,z 0*z 1*w]) z := by
    intro t w; apply byRows
    · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [mix] <;> fun_prop
    intro i j; have r := ray z (axis j)
    change HasDerivAt (fun a : ℝ => mix (z+a • axis j) i) _ 0
    fin_cases i
    · convert! (((r 0).pow 2).add (r 1)).add ((r 2).const_mul 2) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,mix,t,w,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (((r 0).add (r 1)).add (r 2)).cos using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,mix,t,w,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (((r 0).mul (r 1)).mul (r 2)).exp using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,mix,t,w,axis,EuclideanSpace.single_apply] <;> ring
  refine ⟨valueOfDerivative (d x),?_,fitAt ?_ ?_⟩
  · simp [J,p394_l40,valueOfDerivative (d x),det_fin_three,s,e]; ring
  · simpa using d !₂[1,-1,0]
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,mix]

theorem spiralD (x : E 2) : HasFDerivAt spiral
    (act !![exp (x 0)*cos (x 1),-exp (x 0)*sin (x 1);
      exp (x 0)*sin (x 1),exp (x 0)*cos (x 1)]) x := by
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [spiral] <;> fun_prop
  intro i j; have d := ray x (axis j)
  change HasDerivAt (fun t : ℝ => spiral (x+t • axis j) i) _ 0
  fin_cases i
  · convert! (d 0).exp.mul (d 1).cos using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,spiral,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 0).exp.mul (d 1).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,spiral,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_6_2_12_b_corrected (x : E 2) :
    D spiral x = !![spiral x 0,-spiral x 1;spiral x 1,spiral x 0] ∧
    J spiral x = exp (2*x 0) ∧ fit spiral !₂[0,π/2] !₂[0,1] !![0,-1;1,0] := by
  refine ⟨by simpa [spiral,neg_mul] using valueOfDerivative (spiralD x),?_,fitAt ?_ ?_⟩
  · simp [J,p394_l40,valueOfDerivative (spiralD x),det_fin_two,two_mul,Real.exp_add,← sq]
    linear_combination exp (x 0)^2 * Real.sin_sq_add_cos_sq (x 1)
  · simpa using spiralD !₂[0,π/2]
  · ext i; fin_cases i <;> simp [spiral]

theorem exercise_6_2_12_c_corrected (x : E 3) :
    D cycling x = !![2*x 0,-2*x 1,0;0,2*x 1,-2*x 2;-2*x 0,0,2*x 2] ∧
    J cycling x = 0 ∧ fit cycling !₂[1,1,1] 0 !![2,-2,0;0,2,-2;-2,0,2] := by
  have d (z : E 3) : HasFDerivAt cycling
      (act !![2*z 0,-2*z 1,0;0,2*z 1,-2*z 2;-2*z 0,0,2*z 2]) z := by
    apply byRows
    · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [cycling] <;> fun_prop
    intro i j; have q (k) := (ray z (axis j) k).pow 2
    change HasDerivAt (fun t : ℝ => cycling (z+t • axis j) i) _ 0
    fin_cases i
    · convert! (q 0).sub (q 1) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cycling,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (q 1).sub (q 2) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cycling,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (q 2).sub (q 0) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cycling,axis,EuclideanSpace.single_apply] <;> ring
  exact ⟨valueOfDerivative (d x),by simp [J,p394_l40,valueOfDerivative (d x),det_fin_three]; ring,
    fitAt (by simpa using d !₂[1,1,1]) (by ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cycling])⟩

theorem exercise_6_2_13_a (x : E 3) :
    HasFDerivAt (fun z : E 3 => !₂[(z 0+z 1+z 2)*exp (z 0),(z 0^2+z 1^2)*exp (-z 0)])
      (act !![(x 0+x 1+x 2+1)*exp (x 0),exp (x 0),exp (x 0);
        (2*x 0-x 0^2-x 1^2)*exp (-x 0),2*x 1*exp (-x 0),0]) x := by
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro i j; have d := ray x (axis j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! (((d 0).add (d 1)).add (d 2)).mul (d 0).exp using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (((d 0).pow 2).add ((d 1).pow 2)).mul (d 0).neg.exp using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_6_2_13_b {n : ℕ} {g : Fin n → ℝ → ℝ} {x : ℝ}
    (d : ∀ i, DifferentiableAt ℝ (g i) x) :
    HasDerivAt (fun t => WithLp.toLp 2 (fun i => g i t) : ℝ → E n)
      (WithLp.toLp 2 fun i => deriv (g i) x) x := by
  rw [hasDerivAt_iff_hasFDerivAt,Lebl.BasicAnalysis2.Chapter08.vectorDerivative]
  intro i
  exact (d i).hasDerivAt.hasFDerivAt

theorem exercise_6_2_13_c (x : E 3) :
    let a := exp (x 0)*cos (x 1*x 2)
    let b := exp (x 1)*cos (x 0*x 2)
    let c := exp (x 2)*cos (x 0*x 1)
    HasFDerivAt (fun z : E 3 => !₂[exp (z 0)*sin (z 1*z 2),exp (z 1)*sin (z 0*z 2),
      exp (z 2)*sin (z 0*z 1)])
      (act !![exp (x 0)*sin (x 1*x 2),x 2*a,x 1*a;x 2*b,exp (x 1)*sin (x 0*x 2),x 0*b;
        x 1*c,x 0*c,exp (x 2)*sin (x 0*x 1)]) x := by
  intro a b c; apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro i j; have d := ray x (axis j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! (d 0).exp.mul ((d 1).mul (d 2)).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,a,b,c,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 1).exp.mul ((d 0).mul (d 2)).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,a,b,c,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 2).exp.mul ((d 0).mul (d 1)).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,a,b,c,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_6_2_14_a (x : E 2) :
    HasFDerivAt polar (act !![cos (x 1),-x 0*sin (x 1);sin (x 1),x 0*cos (x 1)]) x ∧
    J polar x = x 0 := by
  suffices h : HasFDerivAt polar
      (act !![cos (x 1),-x 0*sin (x 1);sin (x 1),x 0*cos (x 1)]) x by
    refine ⟨h,?_⟩; simp [J,p394_l40,valueOfDerivative h,det_fin_two]
    linear_combination x 0 * Real.sin_sq_add_cos_sq (x 1)
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [polar] <;> fun_prop
  intro i j; have d := ray x (axis j)
  change HasDerivAt (fun t : ℝ => polar (x+t • axis j) i) _ 0
  fin_cases i
  · convert! (d 0).mul (d 1).cos using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,polar,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 0).mul (d 1).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,polar,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_6_2_14_b (x : E 3) :
    let r := x 0; let t := x 1; let p := x 2
    let A := !![cos t*cos p,-r*sin t*cos p,-r*cos t*sin p;
      sin t*cos p,r*cos t*cos p,-r*sin t*sin p;sin p,0,r*cos p]
    HasFDerivAt latitude (act A) x ∧ J latitude x = r^2*cos p := by
  intro r t p A
  suffices h : HasFDerivAt latitude (act A) x by
    refine ⟨h,?_⟩; simp [J,p394_l40,valueOfDerivative h,A,det_fin_three]
    linear_combination r^2*cos p*(sin p^2+cos p^2) * Real.sin_sq_add_cos_sq t +
      r^2*cos p * Real.sin_sq_add_cos_sq p
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [latitude] <;> fun_prop
  intro i j; have d := ray x (axis j)
  change HasDerivAt (fun a : ℝ => latitude (x+a • axis j) i) _ 0
  fin_cases i
  · convert! ((d 0).mul (d 1).cos).mul (d 2).cos using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,latitude,A,r,t,p,axis,EuclideanSpace.single_apply] <;> ring
  · convert! ((d 0).mul (d 1).sin).mul (d 2).cos using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,latitude,A,r,t,p,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 0).mul (d 2).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,latitude,A,r,t,p,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_6_2_14_c (x : E 3) :
    let A := !![cos (x 1),-x 0*sin (x 1),0;sin (x 1),x 0*cos (x 1),0;0,0,1]
    HasFDerivAt cylinder (act A) x ∧ J cylinder x = x 0 := by
  intro A
  suffices h : HasFDerivAt cylinder (act A) x by
    refine ⟨h,?_⟩; simp [J,p394_l40,valueOfDerivative h,A,det_fin_three]
    linear_combination x 0 * Real.sin_sq_add_cos_sq (x 1)
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [cylinder] <;> fun_prop
  intro i j; have d := ray x (axis j)
  change HasDerivAt (fun t : ℝ => cylinder (x+t • axis j) i) _ 0
  fin_cases i
  · convert! (d 0).mul (d 1).cos using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cylinder,A,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 0).mul (d 1).sin using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cylinder,A,axis,EuclideanSpace.single_apply] <;> ring
  · convert! d 2 using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.pow_def,cylinder,A,axis,EuclideanSpace.single_apply] <;> ring

abbrev MixedExponentialAffineFit := @exercise_6_2_12_a_corrected -- 402:23-39
abbrev ExponentialPolarAffineFit := @exercise_6_2_12_b_corrected -- 402:40-46
abbrev TelescopingQuadraticAffineFit := @exercise_6_2_12_c_corrected -- 402:47-56
abbrev OppositeExponentialsTable := @exercise_6_2_13_a -- 402:59-62
abbrev DerivativeColumnOfCurve := @exercise_6_2_13_b -- 402:63-71
abbrev CyclicSineExponentialTable := @exercise_6_2_13_c -- 402:72-79
abbrev PolarTableAndJacobian := @exercise_6_2_14_a -- 402:82-85
abbrev LatitudeTableAndJacobian := @exercise_6_2_14_b -- 402:86-97
abbrev CylindricalTableAndJacobian := @exercise_6_2_14_c -- 402:98-105

end Trench.IntroductionToRealAnalysis.Chapter06
