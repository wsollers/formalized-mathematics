import Trench.IntroductionToRealAnalysis.Chapter06.Arithmetic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix
open scoped Matrix

private lemma byColumns {n : ℕ} (A : Mat n n) (y s : Fin n → ℝ) (h : A.det ≠ 0)
    (e : ∀ i, s i = (A.updateCol i y).det/A.det) (x : Fin n → ℝ) :
    A *ᵥ x = y ↔ x = s := by
  rw [theorem_6_1_14 A h, funext_iff]
  simp_rw [← e]

private lemma expand (A : Mat 4 4) :
    A.det = ∑ j : Fin 4, (-1:ℝ)^j.val*A 0 j*(A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

theorem example_6_1_10 (x : Fin 3 → ℝ) : sample *ᵥ x = ![1,2,0] ↔ x = ![2/5,-2/5,1/5] := by
  apply byColumns _ _ _ (by rw [example_6_1_9.1]; norm_num)
  intro i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,sample,det_fin_three,updateCol]

theorem exercise_6_1_20_a (v : Fin 3 → ℝ) :
    !![1,1,2;2,-1,1;1,-2,-3] *ᵥ v = ![1,-1,2] ↔ v = ![2,3,-2] := by
  apply byColumns _ _ _ (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three])
  intro i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three,updateCol]

theorem exercise_6_1_20_b (v : Fin 3 → ℝ) :
    !![1,1,-1;3,-2,2;4,2,-3] *ᵥ v = ![5,0,14] ↔ v = ![2,3,0] := by
  apply byColumns _ _ _ (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three])
  intro i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three,updateCol]

theorem exercise_6_1_20_c (v : Fin 3 → ℝ) :
    !![1,2,3;1,0,-1;1,1,2] *ᵥ v = ![-5,-1,-4] ↔ v = ![-2,0,-1] := by
  apply byColumns _ _ _ (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three])
  intro i; fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three,updateCol]

theorem exercise_6_1_20_d (v : Fin 4 → ℝ) :
    !![1,-1,1,-2;2,1,-3,3;3,2,0,1;2,1,-1,0] *ᵥ v = ![1,4,13,4] ↔ v = ![3,1,3,2] := by
  constructor
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    have d := congrFun h 3
    norm_num [mulVec,dotProduct,Fin.sum_univ_succ,cons_val_two,cons_val_three] at a b c d
    have e : (2 : Fin 3).succ = 3 := rfl
    rw [e] at a b c
    funext i
    fin_cases i <;> norm_num [cons_val_two,cons_val_three] <;> linarith!
  · rintro rfl
    funext i
    fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,cons_val_two,cons_val_three]

private lemma cofactorMethod {n : ℕ} {A B : Mat n n} {d : ℝ} (hd : A.det = d)
    (hn : d ≠ 0) (h : A.adjugate = d • B) : A⁻¹ = B := by
  rw [((theorem_6_1_12 A).2 (hd.symm ▸ hn)).1,h,hd,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem exercise_6_1_21_a : (!![1,-2;3,4] : Mat 2 2)⁻¹ = (1/10:ℝ) • !![4,2;-3,1] := by
  apply cofactorMethod (d := 10) (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_two]) (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,adjugate_fin_two_of]

theorem exercise_6_1_21_b : (!![1,2,3;1,0,-1;1,1,2] : Mat 3 3)⁻¹ =
    (1/2:ℝ) • !![-1,1,2;3,1,-4;-1,-1,2] := by
  apply cofactorMethod (d := -2) (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three]) (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,adjugate_fin_three_of]

theorem exercise_6_1_21_c : sample⁻¹ = (1/25:ℝ) • !![4,3,-5;6,-8,5;-3,4,10] := by
  rw [example_6_1_9.2.1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem exercise_6_1_21_d : (!![1,0,1;0,1,1;1,1,0] : Mat 3 3)⁻¹ =
    (1/2:ℝ) • !![1,-1,1;-1,1,1;1,1,-1] := by
  apply cofactorMethod (d := -2) (by norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,det_fin_three]) (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,adjugate_fin_three_of]

theorem exercise_6_1_21_e : (!![1,2,0,0;-2,3,0,0;0,0,2,3;0,0,-1,2] : Mat 4 4)⁻¹ =
    (1/7:ℝ) • !![3,-2,0,0;2,1,0,0;0,0,2,-3;0,0,1,2] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem exercise_6_1_21_f : (!![1,1,2,-1;2,2,-1,3;-1,4,1,2;3,1,0,1] : Mat 4 4)⁻¹ =
    (1/10:ℝ) • !![-1,-2,0,5;-14,-18,10,20;21,22,-10,-25;17,24,-10,-25] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Function.update_apply,Fin.ext_iff,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

abbrev SampleSolutionByColumnReplacement := @example_6_1_10 -- 385:31-109
abbrev FirstThreeColumnSystem := @exercise_6_1_20_a -- 387:92-97
abbrev SecondThreeColumnSystem := @exercise_6_1_20_b -- 387:98-101
abbrev ThirdThreeColumnSystem := @exercise_6_1_20_c -- 388:3-7
abbrev FourColumnSystem := @exercise_6_1_20_d -- 388:8-14
abbrev TwoByTwoCofactorInverse := @exercise_6_1_21_a -- 388:17-22
abbrev InverseWithFirstColumnOnes := @exercise_6_1_21_b -- 388:23-36
abbrev SampleInverseWithPositiveDenominator := @exercise_6_1_21_c -- 388:37-50
abbrev SymmetricCofactorInverse := @exercise_6_1_21_d -- 388:51-64
abbrev TwoBlocksByCofactors := @exercise_6_1_21_e -- 388:65-85
abbrev FullFourByFourCofactors := @exercise_6_1_21_f -- 388:86-106

end Trench.IntroductionToRealAnalysis.Chapter06
