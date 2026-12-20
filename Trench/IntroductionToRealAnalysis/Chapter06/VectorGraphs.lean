import Trench.IntroductionToRealAnalysis.Chapter06.GraphData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)

private lemma tanAtZero {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) (e : f 0 = 0) :
    HasDerivAt (fun t => tan (f t)) v 0 := by
  simpa [e] using! (Real.hasDerivAt_tan (x := f 0) (by simp [e])).comp 0 h

def twoComponents (p : E 3 × E 2) : E 2 :=
  !₂[2*p.1 0^2+p.1 1^2+p.1 2^2+p.2 0^2-p.2 1^2,
    p.1 0^2+p.1 2^2+2*p.2 0-p.2 1]

theorem example_6_4_3 :
    graphFit twoComponents !₂[1,-1,1] !₂[0,2] !![-1/2,-1/4,-3/4;1,-1/2,1/2] := by
  refine graphFit_of (A := !![4,-2,2;2,0,2]) (B := !![0,-4;2,-1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [twoComponents] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoComponents]
  · intro a b i
    have d := ray !₂[1,-1,1] a
    have e := ray !₂[0,2] b
    fin_cases i
    · convert! (((((((d 0).pow 2).const_mul 2).add ((d 1).pow 2)).add ((d 2).pow 2)).add ((e 0).pow 2)).sub ((e 1).pow 2)) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoComponents,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((d 0).pow 2).add ((d 2).pow 2)).add ((e 0).const_mul 2)).sub (e 1)) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoComponents,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def quadrics (p : E 3 × E 2) : E 2 :=
  !₂[p.1 0^2+2*p.1 1^2+3*p.1 2^2+p.2 0^2+p.2 1-6,
    2*p.1 0^3+4*p.1 1^2+2*p.1 2^2+p.2 0+p.2 1^2-9]

theorem example_6_4_4 :
    graphFit quadrics !₂[1,-1,0] !₂[-1,2] !![2/9,-8/9,0;-14/9,20/9,0] := by
  refine graphFit_of (A := !![2,-4,0;6,-8,0]) (B := !![-2,1;1,4]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [quadrics] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,quadrics]
  · intro a b i
    have d := ray !₂[1,-1,0] a
    have e := ray !₂[-1,2] b
    fin_cases i
    · convert! (((((((d 0).pow 2).add (((d 1).pow 2).const_mul 2)).add (((d 2).pow 2).const_mul 3)).add ((e 0).pow 2)).add (e 1)).sub_const 6) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,quadrics,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((((d 0).pow 3).const_mul 2).add (((d 1).pow 2).const_mul 4)).add (((d 2).pow 2).const_mul 2)).add (e 0)).add ((e 1).pow 2)).sub_const 9) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,quadrics,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def halfOrdinate (p : E 3 × E 2) : E 2 :=
  !₂[p.1 0^2+4*p.1 1^2+p.1 2^2-2*p.2 0^2+p.2 1^2+4,
    (p.1 0+p.1 2)^2+p.2 0-p.2 1+3]

theorem exercise_6_4_8 :
    graphFit halfOrdinate !₂[1,1/2,-1] !₂[-2,1] !![-1/5,-2/5,1/5;-1/5,-2/5,1/5] := by
  refine graphFit_of (A := !![2,4,-2;0,0,0]) (B := !![8,2;1,-1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [halfOrdinate] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,halfOrdinate]
  · intro a b i
    have d := ray !₂[1,1/2,-1] a
    have e := ray !₂[-2,1] b
    fin_cases i
    · convert! (((((((d 0).pow 2).add (((d 1).pow 2).const_mul 4)).add ((d 2).pow 2)).sub (((e 0).pow 2).const_mul 2)).add ((e 1).pow 2)).add_const 4) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,halfOrdinate,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((d 0).add (d 2)).pow 2).add (e 0)).sub (e 1)).add_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,halfOrdinate,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def sinePair (p : E 1 × E 2) : E 2 :=
  !₂[p.2 0+2*p.2 0^2+p.2 1^2+p.1 0^2+2*p.2 1-p.1 0,
    p.1 0*p.2 0*p.2 1+exp (p.2 0)*sin (p.2 1+p.1 0)]

theorem exercise_6_4_9 :
    graphFit sinePair (!₂[0] : E 1) !₂[0,0] !![3;-1] := by
  refine graphFit_of (A := !![-1;1]) (B := !![1,2;0,1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [sinePair] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,sinePair]
  · intro a b i
    have d := ray (!₂[0] : E 1) a
    have e := ray !₂[0,0] b
    fin_cases i
    · convert! ((((((e 0).add (((e 0).pow 2).const_mul 2)).add ((e 1).pow 2)).add ((d 0).pow 2)).add ((e 1).const_mul 2)).sub (d 0)) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,sinePair,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((d 0).mul (e 0)).mul (e 1)).add (((e 0).exp).mul (((e 1).add (d 0)).sin))) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,sinePair,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def threeUnknowns (p : E 2 × E 3) : E 3 :=
  !₂[p.1 0^2*p.1 1+p.1 0*p.1 1^2+p.2 0^2-(p.2 1+p.2 2)^2+3,
    exp (p.1 0+p.1 1)-p.2 0-p.2 1-p.2 2+2,
    (p.1 0+p.1 1)^2+p.2 0+p.2 1+p.2 2^2-3]

theorem exercise_6_4_10 :
    graphFit threeUnknowns !₂[1,-1] !₂[1,2,0] !![5/6,5/6;-5/6,-5/6;1,1] := by
  refine graphFit_of (A := !![-1,-1;1,1;0,0]) (B := !![2,-4,-4;-1,-1,-1;1,1,0]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [threeUnknowns] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,threeUnknowns]
  · intro a b i
    have d := ray !₂[1,-1] a
    have e := ray !₂[1,2,0] b
    fin_cases i
    · convert! (((((((d 0).pow 2).mul (d 1)).add ((d 0).mul ((d 1).pow 2))).add ((e 0).pow 2)).sub (((e 1).add (e 2)).pow 2)).add_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,threeUnknowns,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((((d 0).add (d 1)).exp).sub (e 0)).sub (e 1)).sub (e 2)).add_const 2) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,threeUnknowns,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((((d 0).add (d 1)).pow 2).add (e 0)).add (e 1)).add ((e 2).pow 2)).sub_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,threeUnknowns,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def trigSystem (p : E 3 × E 3) : E 3 :=
  !₂[exp (p.1 0)*cos (p.1 1)+exp (p.1 2)*cos (p.2 0)+exp (p.2 1)*cos (p.2 2)+p.1 0-3,
    exp (p.1 0)*sin (p.1 1)+exp (p.1 2)*sin (p.2 0)+exp (p.2 1)*cos (p.2 2)-1,
    exp (p.1 0)*tan (p.1 1)+exp (p.1 2)*tan (p.2 0)+exp (p.2 1)*tan (p.2 2)+p.1 2]

theorem exercise_6_4_12 :
    graphFit trigSystem !₂[0,0,0] !₂[0,0,0] !![2,-1,1;-2,0,-1;-2,0,-2] := by
  refine graphFit_of (A := !![2,0,1;0,1,0;0,1,1]) (B := !![0,1,0;1,1,0;1,0,1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [trigSystem,Real.tan_eq_sin_div_cos] <;> fun_prop (disch := norm_num [Matrix.cons_val_two])
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,trigSystem]
  · intro a b i
    have d := ray !₂[0,0,0] a
    have e := ray !₂[0,0,0] b
    fin_cases i
    · convert! (((((((d 0).exp).mul ((d 1).cos)).add (((d 2).exp).mul ((e 0).cos))).add (((e 1).exp).mul ((e 2).cos))).add (d 0)).sub_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,trigSystem,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((d 0).exp).mul ((d 1).sin)).add (((d 2).exp).mul ((e 0).sin))).add (((e 1).exp).mul ((e 2).cos))).sub_const 1) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,trigSystem,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((d 0).exp).mul (tanAtZero (d 1) (by simp))).add (((d 2).exp).mul (tanAtZero (e 0) (by simp)))).add (((e 1).exp).mul (tanAtZero (e 2) (by simp)))).add (d 2)) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,trigSystem,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def swappedHalf (p : E 3 × E 2) : E 2 :=
  !₂[p.1 0^2+4*p.2 0^2+p.1 1^2-2*p.1 2^2+p.2 1^2+4,
    (p.1 0+p.1 1)^2+p.1 2-p.2 1+3]

theorem exercise_6_4_15 :
    graphFit swappedHalf !₂[1,-1,-2] !₂[1/2,1] !![-1/2,1/2,-5/2;0,0,1] := by
  refine graphFit_of (A := !![2,-2,8;0,0,1]) (B := !![4,2;0,-1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [swappedHalf] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedHalf]
  · intro a b i
    have d := ray !₂[1,-1,-2] a
    have e := ray !₂[1/2,1] b
    fin_cases i
    · convert! (((((((d 0).pow 2).add (((e 0).pow 2).const_mul 4)).add ((d 1).pow 2)).sub (((d 2).pow 2).const_mul 2)).add ((e 1).pow 2)).add_const 4) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedHalf,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((d 0).add (d 1)).pow 2).add (d 2)).sub (e 1)).add_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedHalf,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def swappedThree (p : E 2 × E 3) : E 3 :=
  !₂[p.2 2^2*p.1 1+p.2 2*p.1 1^2+p.2 0^2-(p.2 1+p.1 0)^2+3,
    exp (p.2 2+p.1 1)-p.2 0-p.2 1-p.1 0+2,
    (p.2 2+p.1 1)^2+p.2 0+p.2 1+p.1 0^2-3]

theorem exercise_6_4_16 :
    graphFit swappedThree !₂[0,-1] !₂[1,2,1] !![5/6,0;-5/6,0;1,-1] := by
  refine graphFit_of (A := !![-4,-1;-1,1;0,0]) (B := !![2,-4,-1;-1,-1,1;1,1,0]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [swappedThree] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedThree]
  · intro a b i
    have d := ray !₂[0,-1] a
    have e := ray !₂[1,2,1] b
    fin_cases i
    · convert! (((((((e 2).pow 2).mul (d 1)).add ((e 2).mul ((d 1).pow 2))).add ((e 0).pow 2)).sub (((e 1).add (d 0)).pow 2)).add_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedThree,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((((e 2).add (d 1)).exp).sub (e 0)).sub (e 1)).sub (d 0)).add_const 2) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedThree,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((((e 2).add (d 1)).pow 2).add (e 0)).add (e 1)).add ((d 0).pow 2)).sub_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,swappedThree,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

abbrev TwoComponentAffineGraph := @example_6_4_3 -- 434:30-435:78
abbrev DifferentiatedQuadricsAtNegativeUnit := @example_6_4_4 -- 435:79-436:39
abbrev PairedSlopesAtHalfOrdinate := @exercise_6_4_8 -- 442:12-23
abbrev PairedSlopesAtTheOrigin := @exercise_6_4_9 -- 442:24-28
abbrev ThreeUnknownsOverTwoParameters := @exercise_6_4_10 -- 442:29-35
abbrev ExponentialTrigonometricImplicitMatrix := @exercise_6_4_12 -- 442:43-51
abbrev ExchangeTheOrdinateAndFirstUnknown := @exercise_6_4_15 -- 443:24-32
abbrev ExchangeAbscissaAndFinalUnknown := @exercise_6_4_16 -- 443:33-43

end Trench.IntroductionToRealAnalysis.Chapter06
