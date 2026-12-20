import Trench.IntroductionToRealAnalysis.Chapter06.Charts

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Real Matrix Filter
open scoped Topology
open Chapter05 (E ray rowAt)
open Lebl.BasicAnalysis2.Chapter08 (axis)

def checked {k n m : ℕ} (F : E n → E m) (G : E k → E n) (x : E k) (A : Mat m k) :=
  D F (G x)*D G x = A ∧ HasFDerivAt (F ∘ G) (act A) x

private lemma check {k n m : ℕ} {F : E n → E m} {G : E k → E n} {x : E k} {A : Mat m k}
    (f : DifferentiableAt ℝ F (G x)) (g : DifferentiableAt ℝ G x)
    (rows : ∀ i, rowAt (fun z => F (G z) i) x (A i)) : checked F G x A := by
  obtain ⟨d,e,_⟩ := theorem_6_2_8 f g
  have h := byRows d rows
  exact ⟨e.symm.trans (valueOfDerivative h),h⟩

def rootInputs (x : E 2) : E 3 := !₂[√(x 0),√(x 0^2+3*x 1^2),√(x 1+2)]
def rootOutputs (x : E 3) : E 2 := !₂[x 0^2+x 1^2+2*x 2^2,x 0^2-x 1^2]

theorem example_6_2_6 (x : E 2) (a : 0 < x 0) (b : 0 < x 1+2) :
    rootOutputs (rootInputs x) =
      !₂[x 0+x 0^2+3*x 1^2+2*x 1+4,x 0-x 0^2-3*x 1^2] ∧
    checked rootOutputs rootInputs x !![1+2*x 0,6*x 1+2;1-2*x 0,-6*x 1] := by
  have e (z : E 2) (h : 0 < z 0) (k : 0 < z 1+2) :
      rootOutputs (rootInputs z) =
        !₂[z 0+z 0^2+3*z 1^2+2*z 1+4,z 0-z 0^2-3*z 1^2] := by
    ext i; fin_cases i <;> simp [rootOutputs,rootInputs,Real.sq_sqrt h.le,
      Real.sq_sqrt k.le,Real.sq_sqrt (by positivity : 0 ≤ z 0^2+3*z 1^2)] <;> ring
  refine ⟨e x a b,check ?_ ?_ ?_⟩
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [rootOutputs] <;> fun_prop
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [rootInputs] <;>
      fun_prop (disch := positivity)
  intro i j
  have d := ray x (axis j)
  have t : ∀ᶠ z in 𝓝 x, 0 < z 0 ∧ 0 < z 1+2 :=
    (show ContinuousAt (fun z : E 2 => z 0) x by fun_prop).eventually (lt_mem_nhds a) |>.and
      ((show ContinuousAt (fun z : E 2 => z 1+2) x by fun_prop).eventually (lt_mem_nhds b))
  apply HasLineDerivAt.congr_of_eventuallyEq (f :=
    fun z : E 2 => (!₂[z 0+z 0^2+3*z 1^2+2*z 1+4,z 0-z 0^2-3*z 1^2] : E 2) i)
    _ (t.mono fun z h => congrArg (fun w : E 2 => w i) (e z h.1 h.2))
  unfold HasLineDerivAt
  fin_cases i
  · convert! ((((d 0).add ((d 0).pow 2)).add (((d 1).pow 2).const_mul 3)).add
      ((d 1).const_mul 2)).add_const 4 using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply] <;> ring
  · convert! ((d 0).sub ((d 0).pow 2)).sub (((d 1).pow 2).const_mul 3) using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply] <;> ring

theorem p400_l30 : rootInputs !₂[1,-1] = !₂[1,2,1] ∧
    checked rootOutputs rootInputs !₂[1,-1] !![3,-4;-1,6] := by
  constructor
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,rootInputs,Real.sqrt_eq_iff_eq_sq]
  · convert! (example_6_2_6 !₂[1,-1] (by norm_num) (by norm_num)).2 using 1 <;> norm_num

def quotient3 (x : E 3) : E 2 := !₂[x 0^2+x 1^2,x 2/(x 0^2+x 1^2)]
def colatitude (x : E 3) : E 3 :=
  !₂[x 2*cos (x 0)*sin (x 1),x 2*sin (x 0)*sin (x 1),x 2*cos (x 1)]
def quotient2 (x : E 2) : E 2 := !₂[x 0^2-x 1^2,x 1/x 0]
def radiusLast (x : E 2) : E 2 := !₂[x 1*cos (x 0),x 1*sin (x 0)]

theorem exercise_6_2_20_a : checked quotient3 colatitude !₂[π/2,π/2,2]
    !![0,0,4;0,-1/2,0] := by
  apply check
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [quotient3] <;>
      fun_prop (disch := norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,colatitude])
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [colatitude] <;> fun_prop
  intro i j
  let a : E 3 := !₂[π/2,π/2,2]
  have d := ray a (axis j)
  have u := ((d 2).mul (d 0).cos).mul (d 1).sin
  have v := ((d 2).mul (d 0).sin).mul (d 1).sin
  have w := (u.pow 2).add (v.pow 2)
  change HasDerivAt (fun t : ℝ => quotient3 (colatitude (a+t • axis j)) i) _ 0
  fin_cases i
  · convert! w using 1 <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,a,axis,EuclideanSpace.single_apply]
  · convert! ((d 2).mul (d 1).cos).div w (by norm_num [a,Matrix.cons_val_two]) using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,a,axis,EuclideanSpace.single_apply]

theorem exercise_6_2_20_b : checked quotient2 radiusLast !₂[π/4,3] !![-18,0;2,0] := by
  apply check
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [quotient2] <;>
      fun_prop (disch := norm_num [radiusLast,Real.cos_pi_div_four])
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [radiusLast] <;> fun_prop
  intro i j
  let a : E 2 := !₂[π/4,3]
  have d := ray a (axis j)
  have u := (d 1).mul (d 0).cos
  have v := (d 1).mul (d 0).sin
  change HasDerivAt (fun t : ℝ => quotient2 (radiusLast (a+t • axis j)) i) _ 0
  fin_cases i
  · convert! (u.pow 2).sub (v.pow 2) using 1 <;> fin_cases j <;>
      norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,a,axis,EuclideanSpace.single_apply,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · convert! v.div u (by simp [a,Real.cos_pi_div_four]) using 1 <;> fin_cases j <;>
      norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,a,axis,EuclideanSpace.single_apply,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
      field_simp <;> ring

def affine3 (x : E 3) : E 3 := !₂[3*x 0+4*x 1+2*x 2+6,4*x 0-2*x 1+x 2-1,-x 0+x 1+x 2-2]
def embed3 (x : E 2) : E 3 := !₂[x 0-x 1,x 0+x 1,x 0-2*x 1]
def sumDiff (x : E 2) : E 2 := !₂[x 0+x 1,x 0-x 1]
def mixed3 (x : E 3) : E 2 := !₂[2*x 0-x 1+x 2,exp (x 0^2-x 1^2)]
def squareDiff (x : E 2) : E 2 := !₂[x 0^2+x 1^2,x 0^2-x 1^2]
def bend (x : E 2) : E 2 := !₂[x 0+2*x 1,2*x 0-x 1^2]
def lift3 (x : E 2) : E 3 := !₂[x 0+2*x 1,x 0-x 1^2,x 0^2+x 1]

theorem exercise_6_2_20_c (a : E 2) : checked affine3 embed3 a !![9,-3;3,-8;1,0] := by
  apply check
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [affine3] <;> fun_prop
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [embed3] <;> fun_prop
  intro i j; have d := ray a (axis j)
  have u := (d 0).sub (d 1); have v := (d 0).add (d 1); have w := (d 0).sub ((d 1).const_mul 2)
  change HasDerivAt (fun t : ℝ => affine3 (embed3 (a+t • axis j)) i) _ 0
  fin_cases i
  · convert! (((u.const_mul 3).add (v.const_mul 4)).add (w.const_mul 2)).add_const 6 using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! (((u.const_mul 4).sub (v.const_mul 2)).add w).sub_const 1 using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! ((u.neg.add v).add w).sub_const 2 using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]

theorem exercise_6_2_20_d : checked sumDiff mixed3 !₂[1,1,-2] !![4,-3,1;0,1,1] := by
  apply check
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [sumDiff] <;> fun_prop
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [mixed3] <;> fun_prop
  intro i j; have d := ray (!₂[1,1,-2] : E 3) (axis j)
  have u := (((d 0).const_mul 2).sub (d 1)).add (d 2)
  have v := (((d 0).pow 2).sub ((d 1).pow 2)).exp
  unfold Lebl.BasicAnalysis2.Chapter08.HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! u.add v using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! u.sub v using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]

theorem exercise_6_2_20_e : checked squareDiff spiral 0 !![2,0;2,0] := by
  refine check ?_ (spiralD _).differentiableAt ?_
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [squareDiff] <;> fun_prop
  intro i j; have d := ray (0 : E 2) (axis j)
  have u := ((d 0).exp.mul (d 1).cos).pow 2; have v := ((d 0).exp.mul (d 1).sin).pow 2
  change HasDerivAt (fun t : ℝ => squareDiff (spiral (0+t • axis j)) i) _ 0
  fin_cases i
  · convert! u.add v using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! u.sub v using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]

theorem exercise_6_2_20_f : checked lift3 bend !₂[1,-2] !![5,10;9,18;-4,-8] := by
  apply check
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [lift3] <;> fun_prop
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [bend] <;> fun_prop
  intro i j; have d := ray (!₂[1,-2] : E 2) (axis j)
  have u := (d 0).add ((d 1).const_mul 2); have v := ((d 0).const_mul 2).sub ((d 1).pow 2)
  unfold Lebl.BasicAnalysis2.Chapter08.HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! u.add (v.const_mul 2) using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! u.sub (v.pow 2) using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]
  · convert! (u.pow 2).add v using 1 <;>
      fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def,Pi.pow_def,Pi.add_def,Pi.sub_def,axis,EuclideanSpace.single_apply]

abbrev RootCompositionTwoWays := @example_6_2_6 -- 399:44-400:99
abbrev RootCompositionAtSpecifiedPoint := @p400_l30 -- 400:30-99
abbrev ChainCheckAtEquator := @exercise_6_2_20_a -- 403:39-56
abbrev ChainCheckAtDiagonal := @exercise_6_2_20_b -- 403:57-71
abbrev ChainCheckAtArbitraryInput := @exercise_6_2_20_c -- 403:72-89
abbrev ChainCheckWithExponentialDifference := @exercise_6_2_20_d -- 404:3-14
abbrev ChainCheckWithExponentialPolar := @exercise_6_2_20_e -- 404:15-26
abbrev ChainCheckQuadraticLift := @exercise_6_2_20_f -- 404:27-41

end Trench.IntroductionToRealAnalysis.Chapter06
