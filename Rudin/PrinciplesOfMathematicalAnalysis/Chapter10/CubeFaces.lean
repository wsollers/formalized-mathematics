import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SquareFaces

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "P" => remark_10_41_vertices
variable {k n : ℕ}

def helper_tetra_boundary (f : (Fin 3 → R 3) → ℝ) (a b c d : R 3) :=
  helper_signed_sum (definition_10_29 ![a,b,c,d]) f
noncomputable abbrev TetrahedronFaceEvaluation := @helper_tetra_boundary

theorem helper_four_faces (f : (Fin 3 → R 3) → ℝ) (a b c d : R 3) :
    helper_tetra_boundary f a b c d =
      f ![b,c,d] - f ![a,c,d] + f ![a,b,d] - f ![a,b,c] := by
  have e : definition_10_29 ![a,b,c,d] =
      [(1,![b,c,d]),(-1,![a,c,d]),(1,![a,b,d]),(-1,![a,b,c])] := by
    simp only [definition_10_29,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ,
      List.cons.injEq,Prod.mk.injEq]
    norm_num
    <;> repeat' first | constructor | rfl | (funext i; fin_cases i <;> rfl)
  rw [helper_tetra_boundary,e]
  simp [helper_signed_sum]
  ring
noncomputable abbrev TetrahedronBoundaryExpansion := @helper_four_faces

def helper_square_eval (f : (Fin 3 → R 3) → ℝ) (a b c d : R 3) :=
  f ![a,b,d] - f ![a,c,d]
noncomputable abbrev TwoTriangleEvaluation := @helper_square_eval

local notation "B" => helper_tetra_boundary
local notation "D" => helper_square_eval

theorem exercise_10_18_boundary (f : (Fin 3 → R 3) → ℝ)
    (a b c d e g h i : R 3) :
    B f a b e i - B f a b g i - B f a c e i + B f a c h i +
      B f a d g i - B f a d h i =
    D f b e g i - D f a c d h - (D f c e h i - D f a b d g) +
      D f d g h i - D f a b c e := by
  simp only [helper_four_faces,helper_square_eval]
  ring
noncomputable abbrev CubeTwelveTriangles := @exercise_10_18_boundary

def exercise_10_19_face (j : Fin 3) (r : ℝ) (x : R 2) : R 3 := j.insertNth r x
noncomputable abbrev InsertCubeCoordinate := @exercise_10_19_face

local notation "β" => exercise_10_19_face

theorem exercise_10_19_affine (j : Fin 3) (r : ℝ) :
    definition_10_26 (β j r) := by
  let L : (R 2) →ₗ[ℝ] (R 3) := {
    toFun := β j 0
    map_add' := by
      intro a b; funext i; cases i using Fin.succAboveCases j <;> simp [exercise_10_19_face]
    map_smul' := by
      intro a b; funext i; cases i using Fin.succAboveCases j <;> simp [exercise_10_19_face] }
  refine ⟨L,?_⟩
  intro a; funext i; cases i using Fin.succAboveCases j <;> simp [L,exercise_10_19_face]
noncomputable abbrev AffineCubeFaces := @exercise_10_19_affine

def helper_cube_face (f : (Fin 3 → R 3) → ℝ) (j : Fin 3) (r : ℝ) :=
  D f (β j r 0) (β j r ![1,0]) (β j r ![0,1]) (β j r 1)
noncomputable abbrev SquareOnCubeFace := @helper_cube_face

theorem exercise_10_19 (f : (Fin 3 → R 3) → ℝ) :
    let b : R 3 := ![1,0,0]
    let c : R 3 := ![0,1,0]
    let d : R 3 := ![0,0,1]
    let e : R 3 := ![1,1,0]
    let g : R 3 := ![1,0,1]
    let h : R 3 := ![0,1,1]
    B f 0 b e 1 - B f 0 b g 1 - B f 0 c e 1 + B f 0 c h 1 +
      B f 0 d g 1 - B f 0 d h 1 =
      ∑ j : Fin 3, (-1:ℝ)^j.val * (helper_cube_face f j 1 - helper_cube_face f j 0) := by
  intro b c d e g h
  rw [exercise_10_18_boundary,Fin.sum_univ_three]
  norm_num
  change D f b e g 1 - D f 0 c d h - (D f c e h 1 - D f 0 b d g) +
      D f d g h 1 - D f 0 b c e = _
  have a0 : helper_cube_face f 0 0 = D f 0 c d h := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have a1 : helper_cube_face f 0 1 = D f b e g 1 := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have a2 : helper_cube_face f 1 0 = D f 0 b d g := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have a3 : helper_cube_face f 1 1 = D f c e h 1 := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have a4 : helper_cube_face f 2 0 = D f 0 b c e := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have a5 : helper_cube_face f 2 1 = D f d g h 1 := by
    unfold helper_cube_face
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  rw [a0,a1,a2,a3,a4,a5]
  ring
noncomputable abbrev CubeFaceFormula := @exercise_10_19

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
