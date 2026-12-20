import Trench.IntroductionToRealAnalysis.Chapter06.Systems

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix
open Chapter05 (E)
open scoped Matrix

theorem example_6_1_3 :
    let A : Mat 3 3 := !![2,1,2;-1,0,3;0,1,0]
    let B : Mat 3 3 := !![0,1,1;-1,0,2;3,0,1]
    let C : Mat 3 4 := !![5,0,1,2;3,0,-3,1;1,0,-1,1]
    (2:ℝ) • A = !![4,2,4;-2,0,6;0,2,0] ∧ A+B = !![2,2,3;-2,0,5;3,1,1] ∧
    A*C = !![15,0,-3,7;-2,0,-4,1;3,0,-3,1] ∧ (A*C) 1 2 = -4 ∧
    (3:ℕ) ≠ 4 := by
  dsimp
  refine ⟨?_,?_,?_,by norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_succ],by decide⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_succ]

theorem example_6_1_4 (x y : ℝ) :
    (2:ℝ) • (!![2,3;3,2;-1,1] : Mat 3 2)+!![-1,-1;4,1;1,0] = !![3,5;10,5;-1,2] ∧
    (2:ℝ) • (!₂[2*x+3*y,3*x+2*y,-x+y] : E 3)+!₂[-x-y,4*x+y,x] =
      act !![3,5;10,5;-1,2] !₂[x,y] := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i; fin_cases i <;> simp [theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

theorem example_6_1_5 :
    (!![1,1;-1,-2;3,1] : Mat 3 2)*(!![1,2;3,4] : Mat 2 2) = (!![4,6;-7,-10;6,10] : Mat 3 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_succ]

theorem example_6_1_6 (x y : ℝ) :
    act !![1,2;3,4] !₂[x,y] = !₂[x+2*y,3*x+4*y] ∧
    act !![1,1;-1,-2;3,1] !₂[x,y] = !₂[x+y,-x-2*y,3*x+y] ∧
    act !![1,1;-1,-2;3,1] (act !![1,2;3,4] !₂[x,y]) = !₂[4*x+6*y,-7*x-10*y,6*x+10*y] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

def sample : Mat 3 3 := !![4,2,1;3,-1,2;0,1,2]

theorem example_6_1_8 : sample.adjugate = !![-4,-3,5;-6,8,-5;3,-4,-10] := by
  rw [sample,adjugate_fin_three_of]; norm_num

theorem example_6_1_9 : sample.det = -25 ∧
    sample⁻¹ = (-1/25:ℝ) • (!![-4,-3,5;-6,8,-5;3,-4,-10] : Mat 3 3) ∧
    ∀ i, (sample*sample.adjugate) i i = -25 := by
  have e : sample.det = -25 := by norm_num [Matrix.cons_val_two,sample,Matrix.det_fin_three]
  refine ⟨e,?_,fun i => by rw [mul_adjugate,e]; simp⟩
  rw [((theorem_6_1_12 sample).2 (by rw [e]; norm_num)).1,e,example_6_1_8]; norm_num

theorem exercise_6_1_3_a_counterexample :
    ¬ ∃ A : Mat 3 3, ∀ x y z : ℝ, act A !₂[x,y,z] =
      !₂[3*x+4*y+6*z,2*x-47+2*z,7*x+2*y+3*z] := by
  rintro ⟨A,h⟩
  have e := congrArg (fun v : E 3 => v 1) (h 0 0 0)
  norm_num [Matrix.cons_val_two,theorem_6_1_7_a,Fin.sum_univ_succ] at e

theorem exercise_6_1_3_a_corrected (x y z : ℝ) :
    act !![3,4,6;2,-4,2;7,2,3] !₂[x,y,z] =
      !₂[3*x+4*y+6*z,2*x-4*y+2*z,7*x+2*y+3*z] := by
  ext i; fin_cases i <;> simp [theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

theorem exercise_6_1_3_b (x y : ℝ) : act !![2,4;3,-2;7,-4;6,1] !₂[x,y] =
    !₂[2*x+4*y,3*x-2*y,7*x-4*y,6*x+y] := by
  ext i; fin_cases i <;> simp [theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

theorem exercise_6_1_4_a : (4:ℝ) • (!![2,2,4,6;0,0,1,3;3,4,7,11] : Mat 3 4) =
    !![8,8,16,24;0,0,4,12;12,16,28,44] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem exercise_6_1_4_b : (-2:ℝ) • (!![1,3,0;0,1,2;1,-1,3] : Mat 3 3) =
    !![-2,-6,0;0,-2,-4;-2,2,-6] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem exercise_6_1_5_a : (!![-1,2,3;1,1,4;0,-1,4] : Mat 3 3)+!![-1,0,3;5,6,-7;0,-1,2] =
    !![-2,2,6;6,7,-3;0,-2,6] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem exercise_6_1_5_b : (!![0,5;3,2;1,7] : Mat 3 2)+!![-1,2;0,3;4,7] =
    !![-1,7;3,5;5,14] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem exercise_6_1_6_a : (!![-1,2,3;0,1,4;0,-1,4] : Mat 3 3)*(!![-1,2;0,3;4,7] : Mat 3 2) =
    (!![13,25;16,31;16,25] : Mat 3 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_succ]

theorem exercise_6_1_6_b : (!![5,3,2,1;6,7,4,1] : Mat 2 4) *ᵥ ![1,3,4,7] = ![29,50] := by
  ext i; fin_cases i <;> norm_num [Matrix.cons_val_two,mulVec,dotProduct,Fin.sum_univ_succ]

def leftA : Mat 3 3 := !![3,2,1;1,4,2;3,-4,1]
def rightA : Mat 3 3 := !![-1,1,-1;-2,1,3;0,1,1]
def leftB : Mat 3 2 := !![2,3;1,-1;4,1]
def rightB : Mat 3 2 := !![3,-1;1,1;-1,-1]

theorem exercise_6_1_12_a : (2:ℝ) • leftA - rightA = !![7,3,3;4,7,1;6,-9,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,leftA,rightA]

theorem answer_6_1_12_a_counterexample : ((2:ℝ) • leftA - rightA) 1 2 ≠ 7 := by
  rw [exercise_6_1_12_a]; norm_num [Matrix.cons_val_two]

theorem exercise_6_1_12_b : (4:ℝ) • leftB + (2:ℝ) • rightB = !![14,10;6,-2;14,2] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,leftB,rightB]

theorem exercise_6_1_13 : leftA*rightA = !![-7,6,4;-9,7,13;5,0,-14] ∧
    rightA*leftA = !![-5,6,0;4,-12,3;4,0,3] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two,leftA,rightA,Matrix.mul_apply,Fin.sum_univ_succ]

theorem exercise_6_1_14_a (x y z : ℝ) :
    act leftA !₂[x,y,z] = !₂[3*x+2*y+z,x+4*y+2*z,3*x-4*y+z] ∧
    act rightA !₂[x,y,z] = !₂[-x+y-z,-2*x+y+3*z,y+z] ∧
    (2:ℝ) • act leftA !₂[x,y,z] - act rightA !₂[x,y,z] =
      act !![7,3,3;4,7,1;6,-9,1] !₂[x,y,z] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [leftA,rightA,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

theorem exercise_6_1_14_b (x y : ℝ) : act leftB !₂[x,y] = !₂[2*x+3*y,x-y,4*x+y] ∧
    act rightB !₂[x,y] = !₂[3*x-y,x+y,-x-y] ∧
    (4:ℝ) • act leftB !₂[x,y] + (2:ℝ) • act rightB !₂[x,y] =
      act !![14,10;6,-2;14,2] !₂[x,y] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [leftB,rightB,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

abbrev ThreeArrayComputations := @example_6_1_3 -- 374:46-375:109
abbrev CombinationIntoThreeSpace := @example_6_1_4 -- 376:12-92
abbrev ProductIntoThreeSpace := @example_6_1_5 -- 376:93-377:49
abbrev CompositionOnColumns := @example_6_1_6 -- 377:50-90
abbrev CofactorsOfSampleMatrix := @example_6_1_8 -- 380:66-381:97
abbrev InverseOfSampleMatrix := @example_6_1_9 -- 382:31-77
abbrev AffineOffsetRulesOutMatrix := @exercise_6_1_3_a_counterexample -- 386:22-29
abbrev RepairedMiddleComponent := @exercise_6_1_3_a_corrected -- 386:22-29
abbrev FourRowsTwoColumns := @exercise_6_1_3_b -- 386:30-38
abbrev ScaleRectangularArray := @exercise_6_1_4_a -- 386:41-57
abbrev NegativeScaleArray := @exercise_6_1_4_b -- 386:58-71
abbrev AddSquareArrays := @exercise_6_1_5_a -- 386:74-101
abbrev AddNarrowArrays := @exercise_6_1_5_b -- 386:102-123
abbrev MultiplyByTwoColumns := @exercise_6_1_6_a -- 386:126-150
abbrev MultiplyByOneColumn := @exercise_6_1_6_b -- 386:151-170
abbrev TwiceFirstMinusSecond := @exercise_6_1_12_a -- 387:15-33
abbrev MiddleRowDiscrepancy := @answer_6_1_12_a_counterexample -- 570:44-57
abbrev FourAndTwoCombination := @exercise_6_1_12_b -- 387:34-53
abbrev BothOrdersOfComposition := @exercise_6_1_13 -- 387:54-55
abbrev SquareMapsOnColumns := @exercise_6_1_14_a -- 387:56-57
abbrev RectangularMapsOnColumns := @exercise_6_1_14_b -- 387:56-57

end Trench.IntroductionToRealAnalysis.Chapter06
