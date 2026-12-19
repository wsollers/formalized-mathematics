import Trench.IntroductionToRealAnalysis.Chapter05.Vectors

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Real Set
open scoped RealInnerProductSpace

theorem exercise_5_1_1_a :
    (3:ℝ) • (!₂[1,2,-3,1] : E 4)+(6:ℝ) • !₂[0,-1,2,0] = !₂[3,0,3,3] := by
  ext i; fin_cases i <;> norm_num

theorem exercise_5_1_1_b :
    (-1:ℝ) • (!₂[1,-1,2] : E 3)+(2:ℝ) • !₂[0,-1,3] = !₂[-1,-1,4] := by
  ext i; fin_cases i <;> norm_num

theorem exercise_5_1_1_c :
    (1/2:ℝ) • (!₂[1/2,3/2,1/4,1/6] : E 4)+(1/6:ℝ) • !₂[-1/2,1,5,1/3] =
      !₂[1/6,11/12,23/24,5/36] := by ext i; fin_cases i <;> norm_num

abbrev exercise_5_1_2 := @theorem_5_1_2

theorem exercise_5_1_3_a : ‖(!₂[1,2,-3,1] : E 4)‖ = √15 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,Real.sq_sqrt]

theorem exercise_5_1_3_b : ‖(!₂[1/2,1/3,1/4,1/6] : E 4)‖ = √65/12 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,div_pow,Real.sq_sqrt]

theorem exercise_5_1_3_c : ‖(!₂[1,2,-1,3,4] : E 5)‖ = √31 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,Real.sq_sqrt]

theorem exercise_5_1_3_d : ‖(!₂[0,1,0,-1,0,-1] : E 6)‖ = √3 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,Real.sq_sqrt]

theorem exercise_5_1_4_a : ‖(!₂[3,4,5,-4] : E 4)-!₂[2,0,-1,2]‖ = √89 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,Real.sq_sqrt]

theorem exercise_5_1_4_b :
    ‖(!₂[-1/2,1/2,1/4,-1/4] : E 4)-!₂[1/3,-1/6,1/6,-1/3]‖ = √166/12 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,div_pow,Real.sq_sqrt]

theorem exercise_5_1_4_c : ‖(0 : E 3)-!₂[2,-1,2]‖ = 3 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ]

theorem exercise_5_1_4_d : ‖(!₂[3,-1,4,0,-1] : E 5)-!₂[2,0,1,-4,1]‖ = √31 := by
  apply lengthOfSquare (by positivity); norm_num [Fin.sum_univ_succ,Real.sq_sqrt]

theorem exercise_5_1_5_a : ⟪(!₂[3,4,5,-4] : E 4),!₂[3,0,3,3]⟫ = 12 := by
  norm_num [definition_5_1_4,Fin.sum_univ_succ]

theorem exercise_5_1_5_b :
    ⟪(!₂[1/6,11/12,9/8,5/2] : E 4),!₂[-1/2,1/2,1/4,-1/4]⟫ = 1/32 := by
  norm_num [definition_5_1_4,Fin.sum_univ_succ]

theorem exercise_5_1_5_c : ⟪(!₂[1,2,-3,1,4] : E 5),!₂[1,2,-1,3,4]⟫ = 27 := by
  norm_num [definition_5_1_4,Fin.sum_univ_succ]

abbrev exercise_5_1_6 := @theorem_5_1_9

theorem exercise_5_1_7_a : line (!₂[1,2,-3,1] : E 4) !₂[3,4,5,-4] =
    range (fun t : ℝ => !₂[1+3*t,2+4*t,-3+5*t,1-4*t]) := by
  unfold line definition_5_1_10; rw [image_univ]
  congr 1; funext t; ext i; fin_cases i <;> simp <;> ring

theorem exercise_5_1_7_b : line (!₂[2,0,-1,2,4] : E 5) !₂[-1,0,1,3,2] =
    range (fun t : ℝ => !₂[2-t,0,-1+t,2+3*t,4+2*t]) := by
  unfold line definition_5_1_10; rw [image_univ]
  congr 1; funext t; ext i; fin_cases i <;> simp <;> ring

theorem exercise_5_1_7_c :
    line (!₂[-1/2,1/2,1/4,-1/4] : E 4) !₂[1/3,-1/6,1/6,-1/3] =
      range (fun t : ℝ => !₂[-1/2+t/3,1/2-t/6,1/4+t/6,-1/4-t/3]) := by
  unfold line definition_5_1_10; rw [image_univ]
  congr 1; funext t; ext i; fin_cases i <;> simp <;> ring

theorem exercise_5_1_9_a : segment ℝ (!₂[1,-3,4,2] : E 4) !₂[2,0,-1,5] =
    definition_5_1_10 !₂[1,-3,4,2] !₂[1,3,-5,3] (Icc 0 1) := by
  rw [p298_l22]; congr 1; ext i; fin_cases i <;> norm_num

theorem exercise_5_1_9_b_corrected : segment ℝ (!₂[3,1,-2,1,4] : E 5) !₂[2,0,-1,4,-3] =
    definition_5_1_10 !₂[3,1,-2,1,4] !₂[-1,-1,1,3,-7] (Icc 0 1) := by
  rw [p298_l22]; congr 1; ext i; fin_cases i <;> norm_num

theorem exercise_5_1_9_c : segment ℝ (!₂[1,2,-1] : E 3) !₂[0,-1,-1] =
    definition_5_1_10 !₂[1,2,-1] !₂[-1,-3,0] (Icc 0 1) := by
  rw [p298_l22]; congr 1; ext i; fin_cases i <;> norm_num

abbrev FourTermCombination := @exercise_5_1_1_a -- 309:8-10
abbrev SignedCombination := @exercise_5_1_1_b -- 309:11-13
abbrev RationalCombination := @exercise_5_1_1_c -- 309:14-24
abbrev VerifyVectorLaws := @exercise_5_1_2 -- 309:25-26
abbrev LengthOfFourEntries := @exercise_5_1_3_a -- 309:29-29
abbrev RationalLength := @exercise_5_1_3_b -- 309:30-36
abbrev LengthOfFiveEntries := @exercise_5_1_3_c -- 309:37-37
abbrev SparseVectorLength := @exercise_5_1_3_d -- 309:38-38
abbrev FourSpaceDistance := @exercise_5_1_4_a -- 309:41-43
abbrev FractionalDistance := @exercise_5_1_4_b -- 309:44-54
abbrev OriginDistance := @exercise_5_1_4_c -- 309:55-57
abbrev FiveSpaceDistance := @exercise_5_1_4_d -- 309:58-60
abbrev FourSpaceProduct := @exercise_5_1_5_a -- 309:63-65
abbrev FractionalProduct := @exercise_5_1_5_b -- 309:66-76
abbrev FiveSpaceProduct := @exercise_5_1_5_c -- 309:77-79
abbrev VerifyMetricLaws := @exercise_5_1_6 -- 309:80-81
abbrev IntegralLineParameters := @exercise_5_1_7_a -- 309:84-86
abbrev LineWithFixedSecondCoordinate := @exercise_5_1_7_b -- 309:87-89
abbrev FractionalLineParameters := @exercise_5_1_7_c -- 309:90-100
abbrev SegmentInFourDimensions := @exercise_5_1_9_a -- 309:111-113
abbrev SegmentInFiveDimensions := @exercise_5_1_9_b_corrected -- 309:114-116
abbrev HorizontalSegment := @exercise_5_1_9_c -- 309:117-119

end Trench.IntroductionToRealAnalysis.Chapter05
