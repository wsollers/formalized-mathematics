import Trench.IntroductionToRealAnalysis.Chapter07.Jordan
import Mathlib.LinearAlgebra.Matrix.Swap

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def stretch (i : ι) (c : ℝ) := diagonal fun k => if k = i then c else 1
inductive p498_l47 : Matrix ι ι ℝ → Prop
  | exchange (i j : ι) (h : i ≠ j) : p498_l47 (Matrix.swap ℝ i j)
  | dilate (i : ι) (c : ℝ) (h : c ≠ 0) : p498_l47 (stretch i c)
  | shear (i j : ι) (h : i ≠ j) (c : ℝ) : p498_l47 (transvection i j c)

def factors (A : Matrix ι ι ℝ) :=
  ∃ L : List (Matrix ι ι ℝ), (∀ B ∈ L, p498_l47 B) ∧ L.prod = A

lemma oneStep {A : Matrix ι ι ℝ} (h : p498_l47 A) : factors A :=
  ⟨[A],by simpa,by simp⟩

lemma concatenate {A B : Matrix ι ι ℝ} (a : factors A) (b : factors B) : factors (A*B) := by
  obtain ⟨L,h,rfl⟩ := a
  obtain ⟨K,g,rfl⟩ := b
  exact ⟨L ++ K,fun C e => (List.mem_append.mp e).elim (h C) (g C),List.prod_append⟩

theorem lemma_7_3_6 (A : Matrix ι ι ℝ) (e : A.det ≠ 0) : factors A := by
  refine diagonal_transvection_induction_of_det_ne_zero factors A e ?_
    (fun t => oneStep (.shear t.i t.j t.hij t.c)) (fun _ _ _ _ => concatenate)
  intro D ne
  rw [det_diagonal,Finset.prod_ne_zero_iff] at ne
  have k (F : Finset ι) : factors (diagonal fun i => if i ∈ F then D i else 1) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | @insert i F h ih =>
      convert concatenate (oneStep (.dilate i (D i) (ne i (Finset.mem_univ i)))) ih using 1
      rw [stretch,diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases q : j = i <;> simp [q,h]
  simpa using k Finset.univ

theorem exercise_7_3_6 {κ : Type} (M : Matrix ι κ ℝ) (i j k : ι) (u : κ) (c : ℝ) :
    (Matrix.swap ℝ i j * M) k u = M (Equiv.swap i j k) u ∧
    (stretch i c * M) k u = (if k = i then c else 1) * M k u ∧
    (transvection i j c * M) k u = M k u + (if k = i then c*M j u else 0) := by
  refine ⟨?_,diagonal_mul _ _ _ _,?_⟩
  · by_cases a : k = i
    · subst k; simp
    by_cases b : k = j
    · subst k; simp
    rw [swap_mul_of_ne a b,Equiv.swap_apply_of_ne_of_ne a b]
  by_cases a : k = i
  · subst k; simp
  simp [transvection,a,Matrix.add_mul]

theorem exercise_7_3_7_a (i : ι) (c : ℝ) :
    (stretch i c).det = c ∧ ∀ j, i ≠ j →
    (Matrix.swap ℝ i j).det = -1 ∧ (transvection i j c).det = 1 := by
  refine ⟨by simp [stretch,det_diagonal],fun j h => ⟨?_,det_transvection_of_ne i j h c⟩⟩
  simp [Matrix.swap,det_permutation,Equiv.Perm.sign_swap h]

theorem exercise_7_3_7_b (i : ι) (c : ℝ) :
    (c ≠ 0 → stretch i c * stretch i c⁻¹ = 1) ∧ ∀ j, i ≠ j →
    Matrix.swap ℝ i j * Matrix.swap ℝ i j = 1 ∧
    transvection i j c * transvection i j (-c) = 1 := by
  refine ⟨fun k => ?_,fun j h => ⟨swap_mul_self _ _,?_⟩⟩
  · rw [stretch,stretch,diagonal_mul_diagonal]
    convert! diagonal_one (n := ι) (α := ℝ) using 2
    funext x; by_cases e : x = i <;> simp [e,k]
  rw [transvection_mul_transvection_same i j h,add_neg_cancel,transvection_zero]

local notation "S" => (Matrix.swap ℝ (0 : Fin 3) 1)
local notation "T" => (transvection (n := Fin 3) (R := ℝ))
local notation "D" => (stretch (ι := Fin 3))

private lemma rowAdd (i j a b : Fin 3) (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (T i j c * M) a b = if a = i then M a b + c * M j b else M a b := by
  by_cases h : a = i
  · subst a; rw [transvection_mul_apply_same,if_pos rfl]
  rw [if_neg h,transvection_mul_apply_of_ne _ _ _ _ h]

theorem example_7_3_1 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,1;1,0,1;2,2,0]
    A.det = 4 ∧ A = S * (T 2 0 2 * (T 2 1 2 * (D 2 (-4) * (T 0 2 1 * T 1 2 1)))) := by
  intro A
  constructor
  · norm_num [Matrix.cons_val_two,show (2 : Fin 3) = ⟨2,by decide⟩ from rfl,A,det_fin_three]
  unfold A
  ext i j; fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [show (2 : Fin 3) = ⟨2,by decide⟩ from rfl,swap_mul_apply_left,swap_mul_apply_right,swap_mul_of_ne,
      rowAdd,stretch,diagonal_mul] <;>
      (try simp (disch := decide) only [rowAdd,diagonal_mul,show (2 : Fin 3) = ⟨2,by decide⟩ from rfl]) <;>
      norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply,transvection,Matrix.one_apply,Matrix.single_apply,
        show (2 : Fin 3) = ⟨2,by decide⟩ from rfl] <;> norm_num [Fin.ext_iff,Matrix.swap,PEquiv.toMatrix,Equiv.toPEquiv,Equiv.swap_apply_def]

theorem exercise_7_3_7_c :
    S*S = 1 ∧ T 2 0 (-2)*T 2 0 2 = 1 ∧ T 2 1 (-2)*T 2 1 2 = 1 ∧
    D 2 (-1/4)*D 2 (-4) = 1 ∧ T 0 2 (-1)*T 0 2 1 = 1 ∧ T 1 2 (-1)*T 1 2 1 = 1 := by
  refine ⟨swap_mul_self _ _,?_,?_,?_,?_,?_⟩
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp (disch := decide) only [show (2 : Fin 3) = ⟨2,by decide⟩ from rfl,swap_mul_apply_left,swap_mul_apply_right,swap_mul_of_ne,
      rowAdd,stretch,diagonal_mul] <;>
      (try simp (disch := decide) only [rowAdd,diagonal_mul,show (2 : Fin 3) = ⟨2,by decide⟩ from rfl]) <;>
      norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply,transvection,Matrix.one_apply,Matrix.single_apply,
        show (2 : Fin 3) = ⟨2,by decide⟩ from rfl] <;> norm_num [Fin.ext_iff,Matrix.swap,PEquiv.toMatrix,Equiv.toPEquiv,Equiv.swap_apply_def]

theorem exercise_7_3_8_a :
    (!![1,0,1;1,1,0;0,1,1] : Matrix (Fin 3) (Fin 3) ℝ) =
      T 1 0 1 * (T 2 1 1 * (D 2 2 * (T 0 2 1 * T 1 2 (-1)))) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [show (2 : Fin 3) = ⟨2,by decide⟩ from rfl,swap_mul_apply_left,swap_mul_apply_right,swap_mul_of_ne,
      rowAdd,stretch,diagonal_mul] <;>
      (try simp (disch := decide) only [rowAdd,diagonal_mul,show (2 : Fin 3) = ⟨2,by decide⟩ from rfl]) <;>
      norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply,transvection,Matrix.one_apply,Matrix.single_apply,
        show (2 : Fin 3) = ⟨2,by decide⟩ from rfl] <;> norm_num [Fin.ext_iff,Matrix.swap,PEquiv.toMatrix,Equiv.toPEquiv,Equiv.swap_apply_def]

theorem exercise_7_3_8_b :
    (!![2,3,-2;0,-1,5;0,-2,4] : Matrix (Fin 3) (Fin 3) ℝ) =
      T 2 1 2 * (D 0 2 * (D 1 (-1) * (D 2 (-6) * (T 1 2 (-5) * (T 0 1 (3/2) * T 0 2 (-1)))))) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [show (2 : Fin 3) = ⟨2,by decide⟩ from rfl,swap_mul_apply_left,swap_mul_apply_right,swap_mul_of_ne,
      rowAdd,stretch,diagonal_mul] <;>
      (try simp (disch := decide) only [rowAdd,diagonal_mul,show (2 : Fin 3) = ⟨2,by decide⟩ from rfl]) <;>
      norm_num [Matrix.cons_val_two,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply,transvection,Matrix.one_apply,Matrix.single_apply,
        show (2 : Fin 3) = ⟨2,by decide⟩ from rfl] <;> norm_num [Fin.ext_iff,Matrix.swap,PEquiv.toMatrix,Equiv.toPEquiv,Equiv.swap_apply_def]

abbrev ElementaryRowOperations := @p498_l47 -- 498:40-51
abbrev FactorNonsingularMatrix := @lemma_7_3_6 -- 498:36-46
abbrev SixStepElimination := @example_7_3_1 -- 499:3-500:158
abbrev LeftMultiplicationRows := @exercise_7_3_6 -- 524:60-63
abbrev ThreeElementaryDeterminants := @exercise_7_3_7_a -- 524:64-67
abbrev ElementaryUndo := @exercise_7_3_7_b -- 524:68-70
abbrev CheckSixUndoOperations := @exercise_7_3_7_c -- 524:71-72
abbrev BinaryMatrixFactors := @exercise_7_3_8_a -- 525:3-18
abbrev SignedMatrixFactors := @exercise_7_3_8_b -- 525:19-32
end Trench.IntroductionToRealAnalysis.Chapter07
