import Trench.IntroductionToRealAnalysis.Chapter06.Invertibility
import Trench.IntroductionToRealAnalysis.Chapter06.ChainChecks

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix Set Filter Real
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (axis cubes)
variable {n : ℕ}

def inverseFit (F : E n → E n) (x y : E n) (B : Mat n n) :=
  F x = y ∧ ∃ (S : Set (E n)) (G : E n → E n),
    x ∈ S ∧ Regular F S ∧ LeftInvOn G F S ∧ Regular G (F '' S) ∧ fit G y x B

lemma inverseFit_of {F : E n → E n} {x y : E n} {A B : Mat n n}
    (c : ContDiff ℝ 1 F) (e : F x = y) (d : HasFDerivAt F (act A) x) (m : A*B = 1) :
    inverseFit F x y B := by
  subst y
  have b : J F x ≠ 0 := by
    rw [J,p394_l40,valueOfDerivative d]
    exact (unit_det _).mp ((p380_l57 A).mpr ⟨_,m,mul_eq_one_comm.mp m⟩)
  obtain ⟨S,G,h,_,r,l,t,p⟩ :=
    corollary_6_3_5 isOpen_univ (mem_univ x) c.contDiffOn b
  refine ⟨rfl,S,G,h,r,l,t,fitAt ?_ (l h)⟩
  have q := p418_l07 r l h
  rw [valueOfDerivative d,Matrix.inv_eq_right_inv m] at q
  exact error_iff.mp q

def perturb (x : E 3) : E 3 :=
  !₂[x 0+x 1+(x 2-1)^2+1,x 1+x 2+(x 0-1)^2-1,x 2+x 0+(x 1-2)^2+3]

theorem example_6_3_10 (x : E 3) :
    D perturb x = !![1,1,2*x 2-2;2*x 0-2,1,1;1,2*x 1-4,1] ∧
    J perturb !₂[1,2,1] = 2 ∧
    inverseFit perturb !₂[1,2,1] !₂[4,2,5] ((1/2:ℝ) • !![1,-1,1;1,1,-1;-1,1,1]) := by
  have c : ContDiff ℝ 1 perturb := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [perturb] <;> fun_prop
  have d (z : E 3) : HasFDerivAt perturb
      (act !![1,1,2*z 2-2;2*z 0-2,1,1;1,2*z 1-4,1]) z := by
    apply byRows (c.differentiable one_ne_zero z)
    intro i j; have r := ray z (axis j)
    change HasDerivAt (fun t : ℝ => perturb (z+t • axis j) i) _ 0
    fin_cases i
    · convert! (((r 0).add (r 1)).add (((r 2).sub_const 1).pow 2)).add_const 1 using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,perturb,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (((r 1).add (r 2)).add (((r 0).sub_const 1).pow 2)).sub_const 1 using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,perturb,axis,EuclideanSpace.single_apply] <;> ring
    · convert! (((r 2).add (r 0)).add (((r 1).sub_const 2).pow 2)).add_const 3 using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,perturb,axis,EuclideanSpace.single_apply] <;> ring
  refine ⟨valueOfDerivative (d x),?_,inverseFit_of c ?_ (d _) ?_⟩
  · norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,J,p394_l40,valueOfDerivative (d _),det_fin_three]
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,perturb]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_19 [NeZero n] :
    Function.Bijective (cubes (n := n)) ∧ J (cubes (n := n)) 0 = 0 ∧
    ¬Regular (cubes (n := n)) univ := by
  obtain ⟨b,_,d⟩ := Lebl.BasicAnalysis2.Chapter08.exercise_8_5_4 n
  have h : J (cubes (n := n)) 0 = 0 := by
    have z : act (0 : Mat n n) = 0 := by ext x i; simp [theorem_6_1_7_a]
    rw [← z] at d
    rw [J,p394_l40,valueOfDerivative d,det_zero]
  exact ⟨b,h,fun r => r.2.2.2 0 (mem_univ _) h⟩

theorem p419_l37 [NeZero n] :
    Set.range (cubes (n := n)) = univ ∧ ¬∃ G : E n → E n, p419_l32 cubes G univ := by
  obtain ⟨b,j,_⟩ := exercise_6_3_19 (n := n)
  refine ⟨Set.eq_univ_of_forall b.2,?_⟩
  rintro ⟨G,S,r,e,_⟩
  have m : cubes (0 : E n) ∈ cubes '' S := by rw [e]; exact mem_univ _
  obtain ⟨x,hx,h⟩ := m
  exact r.2.2.2 0 (b.1 h ▸ hx) j

theorem exercise_6_3_18_counterexample [NeZero n] :
    ∃ G : E n → E n, Function.LeftInverse G cubes ∧ Function.RightInverse G cubes ∧
      ¬DifferentiableAt ℝ G (cubes 0) ∧ J cubes (0 : E n) * J G (cubes 0) ≠ 1 := by
  obtain ⟨b,z,_⟩ := exercise_6_3_19 (n := n)
  let e := Equiv.ofBijective _ b
  have h : J cubes (0 : E n) * J e.symm (cubes 0) ≠ 1 := by simp [z]
  refine ⟨e.symm,e.symm_apply_apply,e.apply_symm_apply,fun d => h ?_,h⟩
  exact exercise_6_3_18_corrected
    (Lebl.BasicAnalysis2.Chapter08.exercise_8_5_4 n).2.2.differentiableAt d
    (Filter.Eventually.of_forall e.symm_apply_apply)

def polynomialA (x : E 2) : E 2 := !₂[x 0^4*x 1^5-4*x 0,x 0^3*x 1^2-3*x 1]
def polynomialB (x : E 2) : E 2 := !₂[x 0^2*x 1+x 0*x 1,2*x 0*x 1+x 0*x 1^2]
def polynomialC (x : E 3) : E 3 := !₂[2*x 0^2*x 1+x 0^3+x 2,x 0^3+x 1*x 2,x 0+x 1+x 2]

theorem exercise_6_3_20_a :
    inverseFit polynomialA !₂[1,-1] !₂[-5,4] ((-1/25:ℝ) • !![5,5;3,8]) := by
  have c : ContDiff ℝ 1 polynomialA := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [polynomialA] <;> fun_prop
  refine inverseFit_of (A := !![-8,5;3,-5]) c ?_ ?_ ?_
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialA]
  · apply byRows (c.differentiable one_ne_zero _)
    intro i j; have d := ray !₂[1,-1] (axis j)
    change HasDerivAt (fun t : ℝ => polynomialA (!₂[1,-1]+t • axis j) i) _ 0
    fin_cases i
    · convert! (((d 0).pow 4).mul ((d 1).pow 5)).sub ((d 0).const_mul 4) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialA,axis,EuclideanSpace.single_apply]
    · convert! (((d 0).pow 3).mul ((d 1).pow 2)).sub ((d 1).const_mul 3) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialA,axis,EuclideanSpace.single_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_20_b :
    inverseFit polynomialB !₂[1,1] !₂[2,3] ((1/6:ℝ) • !![4,-2;-3,3]) := by
  have c : ContDiff ℝ 1 polynomialB := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [polynomialB] <;> fun_prop
  refine inverseFit_of (A := !![3,2;3,4]) c ?_ ?_ ?_
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialB]
  · apply byRows (c.differentiable one_ne_zero _)
    intro i j; have d := ray !₂[1,1] (axis j)
    change HasDerivAt (fun t : ℝ => polynomialB (!₂[1,1]+t • axis j) i) _ 0
    fin_cases i
    · convert! (((d 0).pow 2).mul (d 1)).add ((d 0).mul (d 1)) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialB,axis,EuclideanSpace.single_apply]
    · convert! (((d 0).const_mul 2).mul (d 1)).add ((d 0).mul ((d 1).pow 2)) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialB,axis,EuclideanSpace.single_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_20_c :
    inverseFit polynomialC !₂[0,1,1] !₂[1,1,2] !![0,-1,1;-1,1,0;1,0,0] := by
  have c : ContDiff ℝ 1 polynomialC := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [polynomialC] <;> fun_prop
  refine inverseFit_of (A := !![0,0,1;0,1,1;1,1,1]) c ?_ ?_ ?_
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialC]
  · apply byRows (c.differentiable one_ne_zero _)
    intro i j; have d := ray !₂[0,1,1] (axis j)
    change HasDerivAt (fun t : ℝ => polynomialC (!₂[0,1,1]+t • axis j) i) _ 0
    fin_cases i
    · convert! (((((d 0).pow 2).const_mul 2).mul (d 1)).add ((d 0).pow 3)).add (d 2) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialC,axis,EuclideanSpace.single_apply]
    · convert! ((d 0).pow 3).add ((d 1).mul (d 2)) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialC,axis,EuclideanSpace.single_apply]
    · convert! ((d 0).add (d 1)).add (d 2) using 1 <;>
        fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,polynomialC,axis,EuclideanSpace.single_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_20_d :
    inverseFit latitude !₂[1,π/2,π] !₂[0,-1,0] !![0,-1,0;1,0,0;0,0,-1] := by
  refine inverseFit_of ?_ ?_ (exercise_6_2_14_b _).1 ?_
  · rw [contDiff_piLp]; intro i; fin_cases i <;> simp [latitude] <;> fun_prop
  · ext i; fin_cases i <;> simp [latitude]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Fin.ext_iff,Pi.pow_def,Pi.mul_def,Pi.sub_def,Pi.add_def,mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_21 {G : E 3 → E 3} {S : Set (E 3)} (h : Regular latitude S)
    (l : LeftInvOn G latitude S) (x : E 3) (p : x ∈ S) :
    let r := x 0; let t := x 1; let b := x 2
    D G (latitude x) = !![cos t*cos b,sin t*cos b,sin b;
      -sin t/(r*cos b),cos t/(r*cos b),0;-cos t*sin b/r,-sin t*sin b/r,cos b/r] := by
  intro r t b
  obtain ⟨d,j⟩ := exercise_6_2_14_b x
  have nz := h.2.2.2 x p
  rw [j] at nz
  have rn : r ≠ 0 := fun e => nz (by simp [← show r = x 0 from rfl,e])
  have bn : cos b ≠ 0 := fun e => nz (by simp [← show b = x 2 from rfl,e])
  rw [(theorem_6_3_3 h l).2 x p,valueOfDerivative d]
  apply Matrix.inv_eq_right_inv
  have a := sin_sq_add_cos_sq t
  have f := sin_sq_add_cos_sq b
  change sin (x 1)^2 + cos (x 1)^2 = 1 at a
  dsimp [b] at f bn; dsimp [r] at rn
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [r,t,b,mul_apply,Fin.sum_univ_succ,one_apply] <;>
    field_simp <;> grind [= Real.sin_sq_add_cos_sq]

theorem exercise_6_3_22 {G : E 3 → E 3} {S : Set (E 3)} (h : Regular cylinder S)
    (l : LeftInvOn G cylinder S) (x : E 3) (p : x ∈ S) :
    D G (cylinder x) = !![cos (x 1),sin (x 1),0;-sin (x 1)/x 0,cos (x 1)/x 0,0;0,0,1] := by
  obtain ⟨d,j⟩ := exercise_6_2_14_c x
  have nz := h.2.2.2 x p
  rw [j] at nz
  rw [(theorem_6_3_3 h l).2 x p,valueOfDerivative d]
  apply Matrix.inv_eq_right_inv
  ext i k; fin_cases i <;> fin_cases k <;> simp [mul_apply,Fin.sum_univ_succ,one_apply] <;>
    field_simp <;> nlinarith [sin_sq_add_cos_sq (x 1)]

abbrev InverseFitForCyclicPerturbation := @example_6_3_10 -- 423:13-130
abbrev OpenCubicRangeWithoutARegularBranch := @p419_l37 -- 419:37-38
abbrev BijectiveCubicNotRegular := @exercise_6_3_19 -- 426:57-59
abbrev InverseOfCubesHasNoDerivativeAtZero := @exercise_6_3_18_counterexample -- 426:50-56
abbrev InverseExpansionWithDeterminantTwentyFive := @exercise_6_3_20_a -- 426:60-77
abbrev InverseExpansionWithDeterminantSix := @exercise_6_3_20_b -- 427:3-12
abbrev InverseExpansionAtZeroFirstCoordinate := @exercise_6_3_20_c -- 427:13-28
abbrev InverseExpansionOfLatitudeChart := @exercise_6_3_20_d -- 427:29-44
abbrev InverseLatitudeMatrix := @exercise_6_3_21 -- 427:45-68
abbrev InverseCylindricalMatrix := @exercise_6_3_22 -- 427:69-87

end Trench.IntroductionToRealAnalysis.Chapter06
