import Trench.IntroductionToRealAnalysis.Chapter06.Columns

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix Function
open scoped Matrix
variable {n : ℕ} (A : Mat n n)

abbrev p379_l44 := @Matrix.det

abbrev p380_l03 := @Matrix.transpose

theorem p380_l04 : (!![1,2,3;3,1,4;0,1,-2] : Mat 3 3)ᵀ = !![1,3,0;2,1,1;3,4,-2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

abbrev p380_l33 := @Matrix.det_transpose
abbrev theorem_6_1_9 := @Matrix.det_mul

theorem p380_l39 (i j : Fin n) :
    A.diag i = A i i ∧ (1 : Mat n n) i j = (if i=j then 1 else 0) ∧
      A*1 = A ∧ 1*A = A := ⟨rfl,one_apply ..,mul_one _,one_mul _⟩

theorem p380_l57 : IsUnit A ↔ ∃ B : Mat n n, A*B = 1 ∧ B*A = 1 := by
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨↑u⁻¹,u.mul_inv,u.inv_mul⟩
  · rintro ⟨B,h,k⟩; exact ⟨⟨A,B,h,k⟩,rfl⟩

abbrev definition_6_1_10 := @Matrix.adjugate_fin_succ_eq_det_submatrix

theorem theorem_6_1_11_a (i j : Fin n) :
    ∑ k, A i k*A.adjugate k j = if i=j then A.det else 0 := by
  simpa [Matrix.mul_apply,one_apply,ite_mul,mul_ite] using
    congrArg (fun B : Mat n n => B i j) (mul_adjugate A)

theorem theorem_6_1_11_b (i j : Fin n) :
    ∑ k, A.adjugate i k*A k j = if i=j then A.det else 0 := by
  simpa [Matrix.mul_apply,one_apply,ite_mul,mul_ite] using
    congrArg (fun B : Mat n n => B i j) (adjugate_mul A)

theorem p381_l126 (i : Fin n) :
    (∑ k, A i k*A.adjugate k i) = A.det ∧ (∑ k, A.adjugate i k*A k i) = A.det :=
  ⟨by simpa using theorem_6_1_11_a A i i,by simpa using theorem_6_1_11_b A i i⟩

abbrev p382_l13 := @Matrix.det_one

theorem p382_l22 : A*A.adjugate = A.det • (1 : Mat n n) ∧
    A.adjugate*A = A.det • (1 : Mat n n) := ⟨mul_adjugate A,adjugate_mul A⟩

lemma unit_det : IsUnit A ↔ A.det ≠ 0 := A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero

theorem theorem_6_1_12 : (IsUnit A ↔ A.det ≠ 0) ∧ (A.det ≠ 0 →
    A⁻¹ = A.det⁻¹ • A.adjugate ∧ A*A⁻¹ = 1 ∧ A⁻¹*A = 1 ∧
    ∀ B : Mat n n, A*B = 1 → B = A⁻¹) := by
  refine ⟨unit_det A,fun h => ⟨?_,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h),
    A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h),fun B e => (Matrix.inv_eq_right_inv e).symm⟩⟩
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul,mul_adjugate,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem theorem_6_1_13 : (Surjective A.mulVec ↔ IsUnit A) ∧
    (IsUnit A → ∀ x y, A *ᵥ x = y ↔ x = A⁻¹ *ᵥ y) := by
  refine ⟨Matrix.mulVec_surjective_iff_isUnit,fun h x y => ?_⟩
  have d := A.isUnit_iff_isUnit_det.mp h
  constructor
  · rintro rfl; rw [mulVec_mulVec,A.nonsing_inv_mul d,one_mulVec]
  · rintro rfl; rw [mulVec_mulVec,A.mul_nonsing_inv d,one_mulVec]

theorem p383_l58 (B : Mat n n) (h : ∀ j, A *ᵥ (fun i => B i j) = fun i => (1 : Mat n n) i j) :
    A*B = 1 ∧ B*A = 1 := by
  have k : A*B = 1 := by ext i j; exact congrFun (h j) i
  exact ⟨k,mul_eq_one_comm.mp k⟩

theorem theorem_6_1_14 (d : A.det ≠ 0) (x y : Fin n → ℝ) :
    A *ᵥ x = y ↔ ∀ i, x i = (A.updateCol i y).det / A.det := by
  rw [(theorem_6_1_13 A).2 ((unit_det A).mpr d),funext_iff]
  apply forall_congr'; intro i
  have e := congrFun (A.det_smul_inv_mulVec_eq_cramer y (isUnit_iff_ne_zero.mpr d)) i
  rw [Pi.smul_apply,smul_eq_mul,cramer_apply,mul_comm] at e
  rw [← (eq_div_iff d).mpr e]

abbrev p385_l110 := @Matrix.mulVec_zero

theorem theorem_6_1_15 : (∃ x ≠ 0, A *ᵥ x = 0) ↔ A.det = 0 := by
  rw [← not_iff_not]
  push Not
  rw [← unit_det,← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x y e
    by_contra hn
    exact h (x-y) (sub_ne_zero.mpr hn) (by rw [mulVec_sub,e,sub_self])
  · intro h x hx e; exact hx (h (e.trans (mulVec_zero A).symm))

theorem theorem_6_1_16 (l : List (Mat n n)) (u : ∀ M ∈ l, IsUnit M) :
    IsUnit l.prod ∧ l.prod⁻¹ = (l.reverse.map Inv.inv).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,e⟩ := ih (fun M hm => u M (List.mem_cons_of_mem _ hm))
    have v := u a (by simp)
    simp only [List.prod_cons,List.reverse_cons,List.map_append,List.prod_append,
      List.map_singleton,List.prod_singleton,← e]
    refine ⟨v.mul h,Matrix.inv_eq_right_inv ?_⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc l.prod,l.prod.mul_nonsing_inv
      (l.prod.isUnit_iff_isUnit_det.mp h),Matrix.one_mul,List.prod_nil,Matrix.mul_one,a.mul_nonsing_inv (a.isUnit_iff_isUnit_det.mp v)]

abbrev DeterminantOfSquareArray := @p379_l44 -- 379:44-90
abbrev TransposeInterchangesIndices := @p380_l03 -- 380:3-32
abbrev ConcreteTranspose := @p380_l04 -- 380:3-32
abbrev TranspositionPreservesDeterminant := @p380_l33 -- 380:33-36
abbrev MultiplicationOfDeterminants := @theorem_6_1_9 -- 380:37-38
abbrev IdentityAndMainDiagonal := @p380_l39 -- 380:39-58
abbrev TwoSidedInverseCriterion := @p380_l57 -- 380:57-60
abbrev CofactorAndTransposedAdjugate := @definition_6_1_10 -- 380:61-65
abbrev RowExpansionAgainstAnotherRow := @theorem_6_1_11_a -- 381:99-112
abbrev ColumnExpansionAgainstAnotherColumn := @theorem_6_1_11_b -- 381:113-125
abbrev EitherCofactorExpansion := @p381_l126 -- 381:126-382:12
abbrev IdentityHasDeterminantOne := @p382_l13 -- 382:13-13
abbrev BothAdjugateProducts := @p382_l22 -- 382:22-26
abbrev InverseByCofactors := @theorem_6_1_12 -- 382:14-30
abbrev SolvabilityForAllColumns := @theorem_6_1_13 -- 383:48-50
abbrev RightInverseFromBasisSolutions := @p383_l58 -- 383:58-70
abbrev ColumnReplacementRule := @theorem_6_1_14 -- 384:3-385:30
abbrev ZeroSolutionOfHomogeneousSystem := @p385_l110 -- 385:110-125
abbrev NontrivialHomogeneousSolution := @theorem_6_1_15 -- 386:5-6
abbrev InvertOrderedProductInReverse := @theorem_6_1_16 -- 386:7-12

end Trench.IntroductionToRealAnalysis.Chapter06
