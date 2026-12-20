import Trench.IntroductionToRealAnalysis.Chapter06.GraphData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)

def spherePlane (p : E 2 × E 2) : E 2 :=
  !₂[p.1 0^2+p.1 1^2+p.2 0^2+p.2 1^2-3,
    p.1 0+p.1 1+p.2 0+p.2 1-3]

theorem p444_l04 :
    graphFit spherePlane !₂[1,1] !₂[0,1] !![0,0;-1,-1] := by
  refine graphFit_of (A := !![2,2;1,1]) (B := !![0,2;1,1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [spherePlane] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,spherePlane]
  · intro a b i
    have d := ray !₂[1,1] a
    have e := ray !₂[0,1] b
    fin_cases i
    · convert! ((((((d 0).pow 2).add ((d 1).pow 2)).add ((e 0).pow 2)).add ((e 1).pow 2)).sub_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,spherePlane,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((d 0).add (d 1)).add (e 0)).add (e 1)).sub_const 3) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,spherePlane,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def shiftedSquare (p : E 2 × E 2) : E 2 :=
  !₂[p.2 0^2-p.2 1^2-p.1 0+p.1 1+2,
    2*p.2 0*p.2 1-p.1 0-p.1 1+2]

theorem p444_l11 :
    graphFit shiftedSquare !₂[1,-1] !₂[-1,1] !![0,1/2;-1/2,0] := by
  refine graphFit_of (A := !![-1,1;-1,-1]) (B := !![-2,-2;2,-2]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [shiftedSquare] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,shiftedSquare]
  · intro a b i
    have d := ray !₂[1,-1] a
    have e := ray !₂[-1,1] b
    fin_cases i
    · convert! ((((((e 0).pow 2).sub ((e 1).pow 2)).sub (d 0)).add (d 1)).add_const 2) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,shiftedSquare,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((((e 0).const_mul 2).mul (e 1)).sub (d 0)).sub (d 1)).add_const 2) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,shiftedSquare,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def heightOverY (p : E 1 × E 2) : E 2 :=
  !₂[6*p.2 0+6*p.1 0+4*p.2 1^3-44,
    8*p.2 1-p.2 0^2-p.1 0^2-14]

theorem example_6_4_7 :
    graphFit heightOverY (!₂[1] : E 1) !₂[1,2] !![-1;0] := by
  refine graphFit_of (A := !![6;-2]) (B := !![6,48;-2,8]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [heightOverY] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,heightOverY]
  · intro a b i
    have d := ray (!₂[1] : E 1) a
    have e := ray !₂[1,2] b
    fin_cases i
    · convert! (((((e 0).const_mul 6).add ((d 0).const_mul 6)).add (((e 1).pow 3).const_mul 4)).sub_const 44) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,heightOverY,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((((e 1).const_mul 8).sub ((e 0).pow 2)).sub ((d 0).pow 2)).sub_const 14) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,heightOverY,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

abbrev FirstOrderOfSpherePlaneIntersection := @p444_l04 -- 444:3-9
abbrev FirstOrderOfShiftedComplexSquare := @p444_l11 -- 444:10-16
abbrev AbscissaAndHeightOverOrdinate := @example_6_4_7 -- 438:70-439:73

end Trench.IntroductionToRealAnalysis.Chapter06
