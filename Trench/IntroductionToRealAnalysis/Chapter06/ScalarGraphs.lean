import Trench.IntroductionToRealAnalysis.Chapter06.GraphData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)

def degreeSeven (p : E 2 × E 1) : E 1 :=
  !₂[p.1 0^3*p.1 1^2*p.2 0^2+3*p.1 0*p.1 1^4*p.2 0^4-3*p.1 0^6*p.1 1^6*p.2 0^7+12*p.1 0-13]

theorem example_6_4_2 :
    graphFit degreeSeven !₂[1,-1] (!₂[1] : E 1) !![0,4/7] := by
  refine graphFit_of (A := !![0,4]) (B := !![-7]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [degreeSeven] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeSeven]
  · intro a b i
    have d := ray !₂[1,-1] a
    have e := ray (!₂[1] : E 1) b
    fin_cases i
    · convert! ((((((((d 0).pow 3).mul ((d 1).pow 2)).mul ((e 0).pow 2)).add ((((d 0).const_mul 3).mul ((d 1).pow 4)).mul ((e 0).pow 4))).sub (((((d 0).pow 6).const_mul 3).mul ((d 1).pow 6)).mul ((e 0).pow 7))).add ((d 0).const_mul 12)).sub_const 13) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeSeven,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def degreeFive (p : E 2 × E 1) : E 1 :=
  !₂[p.1 0^2*p.1 1*p.2 0+2*p.1 0*p.1 1^2*p.2 0^3-3*p.1 0^3*p.1 1^3*p.2 0^5]

theorem exercise_6_4_4 :
    graphFit degreeFive !₂[1,1] (!₂[1] : E 1) !![-5/8,-1/2] := by
  refine graphFit_of (A := !![-5,-4]) (B := !![-8]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [degreeFive] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeFive]
  · intro a b i
    have d := ray !₂[1,1] a
    have e := ray (!₂[1] : E 1) b
    fin_cases i
    · convert! ((((((d 0).pow 2).mul (d 1)).mul (e 0)).add ((((d 0).const_mul 2).mul ((d 1).pow 2)).mul ((e 0).pow 3))).sub (((((d 0).pow 3).const_mul 3).mul ((d 1).pow 3)).mul ((e 0).pow 5))) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeFive,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def degreeFiveSpace (p : E 3 × E 1) : E 1 :=
  !₂[p.1 0^2*p.1 1^5*p.1 2^2*p.2 0^5+2*p.1 0*p.1 1^2*p.2 0^3-3*p.1 0^3*p.1 2^2*p.2 0]

theorem exercise_6_4_5 :
    graphFit degreeFiveSpace !₂[1,1,1] (!₂[1] : E 1) !![5/8,-9/8,1/2] := by
  refine graphFit_of (A := !![-5,9,-4]) (B := !![8]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [degreeFiveSpace] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeFiveSpace]
  · intro a b i
    have d := ray !₂[1,1,1] a
    have e := ray (!₂[1] : E 1) b
    fin_cases i
    · convert! (((((((d 0).pow 2).mul ((d 1).pow 5)).mul ((d 2).pow 2)).mul ((e 0).pow 5)).add ((((d 0).const_mul 2).mul ((d 1).pow 2)).mul ((e 0).pow 3))).sub (((((d 0).pow 3).const_mul 3).mul ((d 2).pow 2)).mul (e 0))) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,degreeFiveSpace,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def expUnknown (p : E 2 × E 1) : E 1 :=
  !₂[2*p.1 0^2+p.1 1^2+p.2 0*exp (p.2 0)-6]

theorem exercise_6_4_6_a :
    graphFit expUnknown !₂[1,2] (!₂[0] : E 1) !![-4,-4] := by
  refine graphFit_of (A := !![4,4]) (B := !![1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [expUnknown] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,expUnknown]
  · intro a b i
    have d := ray !₂[1,2] a
    have e := ray (!₂[0] : E 1) b
    fin_cases i
    · convert! ((((((d 0).pow 2).const_mul 2).add ((d 1).pow 2)).add ((e 0).mul ((e 0).exp))).sub_const 6) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,expUnknown,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def linearUnknown (p : E 2 × E 1) : E 1 :=
  !₂[p.2 0*(p.1 0+1)+p.1 0*(p.1 1+2)+p.1 1*(p.2 0-2)]

theorem exercise_6_4_6_b :
    graphFit linearUnknown !₂[-1,-2] (!₂[2] : E 1) !![1,-1/2] := by
  refine graphFit_of (A := !![2,-1]) (B := !![-2]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [linearUnknown] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,linearUnknown]
  · intro a b i
    have d := ray !₂[-1,-2] a
    have e := ray (!₂[2] : E 1) b
    fin_cases i
    · convert! ((((e 0).mul ((d 0).add_const 1)).add ((d 0).mul ((d 1).add_const 2))).add ((d 1).mul ((e 0).sub_const 2))) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,linearUnknown,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def angleHeight (p : E 2 × E 1) : E 1 :=
  !₂[exp (p.2 0)*sin (p.1 0+p.1 1)-1]

theorem exercise_6_4_6_c :
    graphFit angleHeight !₂[π/4,π/4] (!₂[0] : E 1) !![0,0] := by
  refine graphFit_of (A := !![0,0]) (B := !![1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [angleHeight,show π/4+π/4=π/2 by ring] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,angleHeight,show π/4+π/4=π/2 by ring]
  · intro a b i
    have d := ray !₂[π/4,π/4] a
    have e := ray (!₂[0] : E 1) b
    fin_cases i
    · convert! ((((e 0).exp).mul (((d 0).add (d 1)).sin)).sub_const 1) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,angleHeight,show π/4+π/4=π/2 by ring,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def logUnknown (p : E 2 × E 1) : E 1 :=
  !₂[p.1 0*log (p.2 0)+p.1 1*log (p.1 0)+p.2 0*log (p.1 1)]

theorem exercise_6_4_6_d :
    graphFit logUnknown !₂[1,1] (!₂[1] : E 1) !![-1,-1] := by
  refine graphFit_of (A := !![1,1]) (B := !![1]) ?_ ?_ ?_ ?_ ?_
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [logUnknown] <;> fun_prop (disch := norm_num)
  · ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,logUnknown]
  · intro a b i
    have d := ray !₂[1,1] a
    have e := ray (!₂[1] : E 1) b
    fin_cases i
    · convert! ((((d 0).mul ((e 0).log (by simp))).add ((d 1).mul ((d 0).log (by simp)))).add ((e 0).mul ((d 1).log (by simp)))) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,logUnknown,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,det_fin_two,det_fin_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

theorem p441_l63 (t : ℝ) :
    (expUnknown (!₂[1,2],!₂[t]) = 0 ↔ t = 0) ∧
    (linearUnknown (!₂[-1,-2],!₂[t]) = 0 ↔ t = 2) ∧
    (angleHeight (!₂[π/4,π/4],!₂[t]) = 0 ↔ t = 0) ∧
    (0 < t → (logUnknown (!₂[1,1],!₂[t]) = 0 ↔ t = 1)) := by
  refine ⟨?_,?_,?_,fun p => ?_⟩
  · constructor
    · intro h
      have e := congrArg (fun v : E 1 => v 0) h
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,expUnknown] at e
      exact e
    · rintro rfl; ext i; fin_cases i; norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,expUnknown]
  · constructor
    · intro h
      have e := congrArg (fun v : E 1 => v 0) h
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,linearUnknown] at e; linarith
    · rintro rfl; ext i; fin_cases i; norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,linearUnknown]
  · have a : π/4+π/4 = π/2 := by ring
    constructor
    · intro h
      have e := congrArg (fun v : E 1 => v 0) h
      apply Real.exp_injective
      simpa [angleHeight,a,sub_eq_zero] using e
    · rintro rfl; ext i; fin_cases i; simp [angleHeight,a]
  · constructor
    · intro h
      exact Real.eq_one_of_pos_of_log_eq_zero p (by
        simpa [logUnknown] using congrArg (fun v : E 1 => v 0) h)
    · rintro rfl; ext i; fin_cases i; simp [logUnknown]

abbrev SeventhDegreeLocalGraph := @example_6_4_2 -- 434:3-29
abbrev FifthDegreeImplicitPair := @exercise_6_4_4 -- 441:52-56
abbrev FifthDegreeImplicitTriple := @exercise_6_4_5 -- 441:57-61
abbrev ExponentialUnknownAtZero := @exercise_6_4_6_a -- 441:62-66
abbrev LinearUnknownAtTwo := @exercise_6_4_6_b -- 441:67-69
abbrev QuarterAnglesGiveStationaryHeight := @exercise_6_4_6_c -- 441:70-72
abbrev LogarithmicUnknownAtOne := @exercise_6_4_6_d -- 441:73-75
abbrev UniqueBaseHeightsOnTheNaturalDomains := @p441_l63 -- 441:62-75

end Trench.IntroductionToRealAnalysis.Chapter06
