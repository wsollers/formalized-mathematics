import Trench.IntroductionToRealAnalysis.Chapter05.Differential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix WithLp
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (axis)

abbrev p371_l16 {n m : ℕ} (f : Fin m → E n → ℝ) (x : E n) : E m :=
  toLp 2 (fun i => f i x)

abbrev p373_l100 (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Mat := p373_l100
variable {n m p q : ℕ}

theorem example_6_1_1 (x y : ℝ) :
    p371_l16 ![fun z : E 2 => 2*z 0+3*z 1,fun z => -z 0+4*z 1,fun z => z 0-z 1]
      !₂[x,y] = (!₂[2*x+3*y,-x+4*y,x-y] : E 3) := by ext i; fin_cases i <;> rfl

abbrev definition_6_1_1 (n m : ℕ) := E n →ₗ[ℝ] E m

theorem exercise_6_1_1 (L : E n →ₗ[ℝ] E m) (a : ℕ → ℝ) (v : ℕ → E n) (k : ℕ) :
    L (∑ i ∈ Finset.range k, a i • v i) = ∑ i ∈ Finset.range k, a i • L (v i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,map_add,ih,map_smul]

theorem exercise_6_1_2 (A : Mat m n) :
    let L := fun x : E n => toLp 2 (fun i => ∑ j, A i j*x j)
    (∀ x y, L (x+y) = L x+L y) ∧ ∀ (c : ℝ) x, L (c • x) = c • L x :=
  ⟨map_add A.toEuclideanLin,map_smul A.toEuclideanLin⟩

def act (A : Mat m n) : E n →L[ℝ] E m := A.toEuclideanLin.toContinuousLinearMap

theorem theorem_6_1_7_a (A : Mat m n) (x : E n) (i : Fin m) :
    act A x i = ∑ j, A i j*x j := rfl

theorem theorem_6_1_2 (L : E n → E m) :
    ((∀ x y, L (x+y) = L x+L y) ∧ (∀ (a : ℝ) x, L (a • x) = a • L x)) ↔
    ∃! A : Mat m n, ∀ x i, L x i = ∑ j, A i j*x j := by
  constructor
  · rintro ⟨h,k⟩
    let T : E n →ₗ[ℝ] E m := { toFun := L, map_add' := h, map_smul' := k }
    obtain ⟨A,hA⟩ := Matrix.toEuclideanLin.surjective T
    refine ⟨A,fun x i => congrArg (fun f : E n →ₗ[ℝ] E m => f x i) hA.symm,?_⟩
    intro B hB
    apply Matrix.toEuclideanLin.injective
    rw [hA]; ext x i; exact (hB x i).symm
  · rintro ⟨A,hA,_⟩
    have e : L = act A := by funext x; ext i; exact hA x i
    rw [e]; exact ⟨map_add _,map_smul _⟩

theorem p373_l18 (T : E n →ₗ[ℝ] E m) (x : E n) :
    x = ∑ j, x j • axis j ∧ T x = ∑ j, x j • T (axis j) := by
  have h : x = ∑ j, x j • axis j := by
    ext i; simp [axis,EuclideanSpace.single_apply,Pi.single_apply,mul_ite]
  exact ⟨h,by simpa using congrArg T h⟩

lemma act_axis (A : Mat m n) (j : Fin n) (i : Fin m) : act A (axis j) i = A i j := by
  simp [theorem_6_1_7_a,axis,EuclideanSpace.single_apply]

theorem example_6_1_2 (x y : ℝ) :
    act !![2,3;-1,4;1,-1] !₂[x,y] = !₂[2*x+3*y,-x+4*y,x-y] := by
  ext i; fin_cases i <;> simp [theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring

theorem definition_6_1_3 (c : ℝ) (A B : Mat m n) (C : Mat m p) (D : Mat p n)
    (i : Fin m) (j : Fin n) :
    (c • A) i j = c*A i j ∧ (A+B) i j = A i j+B i j ∧
    (C*D) i j = ∑ k, C i k*D k j := ⟨rfl,rfl,rfl⟩

theorem theorem_6_1_4 (A B C : Mat m n) : (A+B)+C = A+(B+C) := add_assoc ..

theorem theorem_6_1_5 (r s : ℝ) (A B : Mat m n) :
    r • s • A = (r*s) • A ∧ (r+s) • A = r • A+s • A ∧ r • (A+B) = r • A+r • B :=
  ⟨(mul_smul ..).symm, add_smul .., smul_add ..⟩

abbrev theorem_6_1_6 := @Matrix.mul_assoc

theorem theorem_6_1_7_b (a b : ℝ) (A B : Mat m n) :
    act (a • A+b • B) = a • act A+b • act B := by
  ext x i; simp [act,map_add,map_smul]

theorem theorem_6_1_7_c (B : Mat m p) (A : Mat p n) :
    act (B*A) = (act B).comp (act A) := by
  ext x i
  exact congrFun (Matrix.mulVec_mulVec (ofLp x) B A).symm i

lemma act_one : act (1 : Mat n n) = ContinuousLinearMap.id ℝ (E n) := by
  ext x i; simp [theorem_6_1_7_a, Matrix.one_apply]

abbrev exercise_6_1_7 := @theorem_6_1_4
abbrev exercise_6_1_8 := @theorem_6_1_5
abbrev exercise_6_1_9 := @theorem_6_1_6

theorem exercise_6_1_10 : (m = p ∧ n = q ∧ n = p) ↔ m = n ∧ n = p ∧ p = q := by omega

abbrev exercise_6_1_11_a := @theorem_6_1_7_a
abbrev exercise_6_1_11_b := @theorem_6_1_7_b
abbrev exercise_6_1_11_c := @theorem_6_1_7_c

abbrev ColumnOfComponents := @p371_l16 -- 371:16-372:28
abbrev RealRectangularArray := @p373_l100 -- 373:100-374:6
abbrev ThreeLinearComponents := @example_6_1_1 -- 372:29-42
abbrev RealLinearTransformation := @definition_6_1_1 -- 372:45-49
abbrev LinearMapOfFiniteCombination := @exercise_6_1_1 -- 386:14-17
abbrev LinearActionOfArray := @exercise_6_1_2 -- 386:18-19
abbrev MatrixTimesColumn := @theorem_6_1_7_a -- 375:119-132
abbrev LinearExactlyWhenRepresentable := @theorem_6_1_2 -- 373:3-99
abbrev ExpansionByCoordinateColumns := @p373_l18 -- 373:18-84
abbrev MatrixOfThreeComponents := @example_6_1_2 -- 374:7-17
abbrev ArrayOperationsEntrywise := @definition_6_1_3 -- 374:20-45
abbrev ArrayAdditionAssociates := @theorem_6_1_4 -- 375:111-112
abbrev ArrayScalarLaws := @theorem_6_1_5 -- 375:113-114
abbrev RectangularMultiplicationAssociates := @theorem_6_1_6 -- 375:115-116
abbrev MatrixOfSuperposition := @theorem_6_1_7_b -- 376:3-6
abbrev MatrixOfComposition := @theorem_6_1_7_c -- 376:7-11
abbrev ProveArrayAddition := @exercise_6_1_7 -- 387:3-4
abbrev ProveScalarLaws := @exercise_6_1_8 -- 387:5-6
abbrev ProveArrayAssociativity := @exercise_6_1_9 -- 387:7-8
abbrev SimultaneousSumAndProduct := @exercise_6_1_10 -- 387:9-10
abbrev ProveColumnAction := @exercise_6_1_11_a -- 387:11-12
abbrev ProveSuperposition := @exercise_6_1_11_b -- 387:11-12
abbrev ProveComposition := @exercise_6_1_11_c -- 387:11-12

end Trench.IntroductionToRealAnalysis.Chapter06
