import Trench.IntroductionToRealAnalysis.Chapter05.Hessian

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Real Set Filter
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed)

theorem example_5_3_8 :
    let S := {x : E 2 | x 0 ≠ x 1}
    let f := fun x : E 2 => (x 0^2+x 1^2)/(x 0-x 1)
    p339_l37 f S ∧ ∀ x ∈ S, rowAt f x
      ![2*x 0/(x 0-x 1)-(x 0^2+x 1^2)/(x 0-x 1)^2,
        2*x 1/(x 0-x 1)+(x 0^2+x 1^2)/(x 0-x 1)^2] := by
  intro S f
  have o : IsOpen S := isOpen_ne_fun (coord 0) (coord 1)
  constructor
  · refine ⟨S,o,Subset.rfl,(Lebl.BasicAnalysis2.Chapter08.scalarCriterion o).mp ?_⟩
    have d (x) (hx : x ∈ S) : x 0-x 1 ≠ 0 := sub_ne_zero.mpr hx
    unfold f; fun_prop (disch := exact d _ ‹_›)
  · intro x hx i
    have ne : x 0-x 1 ≠ 0 := sub_ne_zero.mpr hx
    have d := ray x (axis i)
    have t := (((d 0).pow 2).add ((d 1).pow 2)).div ((d 0).sub (d 1)) (by simpa using ne)
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    convert! t using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply] <;> field_simp <;> ring

def diagonalExp (a b : ℝ) (x : E 2) := exp (a*x 0^2+b*x 1^2)
def gaussianRow (a b : ℝ) (x : E 2) (i : Fin 2) :=
  2*(![a,b] i)*x i*diagonalExp a b x
def gaussianMatrix (a b : ℝ) (x : E 2) (i j : Fin 2) :=
  ((if i = j then 2*(![a,b] i) else 0) + 4*(![a,b] i)*(![a,b] j)*x i*x j)*diagonalExp a b x

theorem p366_l20 (a b : ℝ) (x : E 2) :
    rowAt (diagonalExp a b) x (gaussianRow a b x) ∧
    tableAt (diagonalExp a b) x (gaussianMatrix a b x) := by
  have r (y : E 2) : rowAt (diagonalExp a b) y (gaussianRow a b y) := by
    intro i
    have s := ray y (axis i)
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    convert! ((((s 0).pow 2).const_mul a).add (((s 1).pow 2).const_mul b)).exp using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply,gaussianRow,diagonalExp] <;> ring <;> rfl
  refine ⟨r x,fromRow (g := gaussianRow a b) (Eventually.of_forall r) ?_⟩
  intro i j
  have q : HasDerivAt (fun t : ℝ => diagonalExp a b (x+t • axis j)) (gaussianRow a b x j) 0 :=
    r x j
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  convert! ((ray x (axis j) i).const_mul (2*(![a,b] i))).mul q using 1
  fin_cases i <;> fin_cases j <;> norm_num [gaussianRow,gaussianMatrix,axis,
    EuclideanSpace.single_apply] <;> ring

theorem example_5_4_11 (a b : ℝ) :
    let f := diagonalExp a b
    p345_l09 f 0 ∧ determinant f 0 = 4*a*b ∧
    (0 < a → 0 < b → IsLocalMin f 0) ∧ (a < 0 → b < 0 → IsLocalMax f 0) ∧
    (a*b < 0 → ¬IsLocalExtr f 0) ∧ (a = 0 ∨ b = 0 → determinant f 0 = 0) := by
  intro f
  have d : ∀ᶠ z in 𝓝 (0:E 2), through 1 f z :=
    Eventually.of_forall (smoothThrough 1 (by unfold f diagonalExp; fun_prop))
  have z : p345_l09 f 0 := by
    intro i; simpa [gaussianRow] using (p366_l20 a b 0).1 i
  have h (i j) : Mixed f j i = fun x => gaussianMatrix a b x i j :=
    funext fun x => ((p366_l20 a b x).2 i j).lineDeriv
  have c (i j) : ContinuousAt (Mixed f i j) 0 := by
    rw [h]; unfold gaussianMatrix diagonalExp; fun_prop
  have l := corollary_5_4_11_corrected d z (c 0 0) (c 1 1) (c 1 0)
  have m : Mixed f 0 0 0 = 2*a := by simp [h,gaussianMatrix,diagonalExp]
  have e : determinant f 0 = 4*a*b := by
    norm_num [determinant,h,gaussianMatrix,diagonalExp]; ring
  rw [e,m] at l
  exact ⟨z,e,fun p q => (l.1 (by positivity)).1 (by positivity),
    fun p q => (l.1 (by nlinarith [mul_pos_of_neg_of_neg p q])).2.1 (by linarith),
    fun p => l.2 (by linarith),fun p => by rcases p with rfl|rfl <;> simp [e]⟩

theorem exercise_5_4_21_b_counterexample (a : ℝ) :
    Mixed (quart a) 0 0 0*Mixed (quart a) 1 0 0-(Mixed (quart a) 1 0 0)^2 = -8 := by
  have q (i j : Fin 2) : Mixed (quart a) j i 0 = quartH a 0 i j :=
    (quartMatrix a 0 i j).lineDeriv
  norm_num [q,quartH]

theorem theorem_5_4_10_c :
    ∃ p q : E 2 → ℝ, ContDiff ℝ 3 p ∧ ContDiff ℝ 3 q ∧ p345_l09 p 0 ∧ p345_l09 q 0 ∧
    (∀ v, definition_5_4_7 2 p 0 v = definition_5_4_7 2 q 0 v ∧
      0 ≤ definition_5_4_7 2 p 0 v) ∧ (∃ v, definition_5_4_7 2 p 0 v ≠ 0) ∧
    IsLocalMin p 0 ∧ ¬IsLocalExtr q 0 := by
  have a := exercise_5_4_21_a 1
  have b := exercise_5_4_21_a (-1)
  exact ⟨quart 1,quart (-1),by unfold quart; fun_prop,by unfold quart; fun_prop,a.1,b.1,
    fun v => ⟨(a.2 v).1.trans (b.2 v).1.symm,(a.2 v).2⟩,
    ⟨!₂[1,0],by rw [(a.2 _).1]; norm_num⟩,exercise_5_4_21_c⟩

abbrev RationalFunctionOffTheDiagonal := @example_5_3_8 -- 339:41-61
abbrev DiagonalExponentialHessian := @p366_l20 -- 366:20-33
abbrev ExtremeTypesForDiagonalExponentials := @example_5_4_11 -- 366:20-36
abbrev PrintedDeterminantOfBothQuartics := @exercise_5_4_21_b_counterexample -- 369:18-19
abbrev SemidefiniteDataDoNotDecide := @theorem_5_4_10_c -- 364:21-24

end Trench.IntroductionToRealAnalysis.Chapter05
