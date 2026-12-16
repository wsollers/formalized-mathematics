import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BoundarySquared
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Staircase

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "P" => remark_10_41_vertices
variable {k n : ℕ}

theorem exercise_10_17 (f : (Fin 2 → R 2) → ℝ) (w : ℝ) :
    let a : R 2 := ![1,0]
    let b : R 2 := ![0,1]
    helper_signed_sum (definition_10_29 ![0,a,1]) f +
      w * helper_signed_sum (definition_10_29 ![0,b,1]) f =
      f ![0,a] + f ![a,1] + w * (f ![0,b] + f ![b,1]) - (1+w)*f ![0,1] := by
  intro a b
  rw [definition_10_29_triangle,definition_10_29_triangle]
  simp [helper_signed_sum]
  ring
noncomputable abbrev SquareOrientedBoundary := @exercise_10_17

def exercise_10_18_vertices (σ : Equiv.Perm (Fin k)) : Fin (k+1) → R k :=
  Fin.cons 0 fun i j => if σ.symm j ≤ i then 1 else 0
noncomputable abbrev DecreasingChamberVertices := @exercise_10_18_vertices
local notation "C" => exercise_10_18_vertices

theorem exercise_10_18_sign (σ : Equiv.Perm (Fin k)) (x : R k) :
    (fderiv ℝ (S (C σ)) x).det = ((σ.sign : ℤ) : ℝ) := by
  obtain ⟨L,h,e⟩ := definition_10_26_linear (C σ)
  have d : HasFDerivAt (S (C σ)) L.toContinuousLinearMap x := by
    rw [show S (C σ) = fun y => C σ 0 + L.toContinuousLinearMap y from funext h]
    exact L.toContinuousLinearMap.hasFDerivAt.const_add _
  rw [d.fderiv,LinearMap.det_toContinuousLinearMap,← LinearMap.det_toMatrix']
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if i ≤ j then 1 else 0
  have b : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · simp [M]
    exact fun i j l => if_neg (not_le.mpr l)
  have a : LinearMap.toMatrix' L = M.submatrix σ.symm id := by
    ext i j
    rw [LinearMap.toMatrix'_apply,e]
    simp [exercise_10_18_vertices,M]
  rw [a,Matrix.det_permute,b]
  simp
noncomputable abbrev CubePositiveOrientations := @exercise_10_18_sign

theorem exercise_10_18_det (x : R 3) :
    C (1 : Equiv.Perm (Fin 3)) = ![0,![1,0,0],![1,1,0],1] ∧
    (fderiv ℝ (S (C 1)) x).det = 1 := by
  constructor
  · funext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [exercise_10_18_sign]
noncomputable abbrev CubeInitialOrientation := @exercise_10_18_det

theorem helper_reverse_chamber (σ : Equiv.Perm (Fin k)) (x : R k) :
    S (C σ) x = S (P (σ * Fin.revPerm)) (x ∘ Fin.rev) := by
  simp only [definition_10_26_simplex,exercise_10_18_vertices,remark_10_41_vertices,
    Fin.cons_zero,Fin.cons_succ,zero_add,sub_zero]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have e (j : Fin k) : (σ * Fin.revPerm).symm j = (σ.symm j).rev := rfl
  simp [e,Fin.rev_le_rev]
noncomputable abbrev ReverseChamberCoordinates := @helper_reverse_chamber

theorem helper_reverse_image (σ : Equiv.Perm (Fin k)) :
    S (C σ) '' Q k = S (P (σ * Fin.revPerm)) '' Q k := by
  have a (x : R k) (h : x ∈ Q k) : x ∘ Fin.rev ∈ Q k :=
    ⟨fun i => h.1 i.rev,by rw [show (∑ i, (x ∘ Fin.rev) i) = ∑ i, x i from
      Equiv.sum_comp Fin.revPerm x]; exact h.2⟩
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,a x h,(helper_reverse_chamber σ x).symm⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨_,a x h,by rw [helper_reverse_chamber]; simp [Function.comp_def]⟩
noncomputable abbrev ReverseChamberImage := @helper_reverse_image

theorem exercise_10_18 :
    (⋃ σ : Equiv.Perm (Fin 3), S (C σ) '' Q 3) = Icc 0 1 ∧
    ∀ σ τ : Equiv.Perm (Fin 3), σ ≠ τ →
      Disjoint (interior (S (C σ) '' Q 3)) (interior (S (C τ) '' Q 3)) := by
  simp_rw [helper_reverse_image]
  constructor
  · rw [← remark_10_41_cover]
    exact (Equiv.mulRight Fin.revPerm).surjective.iUnion_comp (fun σ => S (P σ) '' Q 3)
  intro σ τ e
  have h := remark_10_41_overlap (σ := σ * Fin.revPerm) (τ := τ * Fin.revPerm) (fun z => e (mul_right_cancel z))
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra b
  have p := (isOpen_interior.inter isOpen_interior).measure_pos volume
    (Set.nonempty_iff_ne_empty.mpr b)
  exact p.ne' (measure_mono_null (inter_subset_inter interior_subset interior_subset) h)
noncomputable abbrev OrderedCubeTriangulation := @exercise_10_18

theorem exercise_10_18_first (x : R 3) :
    x ∈ S (C (1 : Equiv.Perm (Fin 3))) '' Q 3 ↔
      0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := by
  rw [helper_reverse_image,one_mul,remark_10_41_image]
  constructor
  · rintro ⟨h,b⟩
    exact ⟨h.1 2,b (show (0 : Fin 3) ≤ 1 by decide),b (show (1 : Fin 3) ≤ 2 by decide),h.2 0⟩
  rintro ⟨u,v,w,z⟩
  have a : Monotone (x ∘ Fin.revPerm) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact v
    exact w
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,a⟩
  · fin_cases i
    · exact u.trans (v.trans w)
    · exact u.trans v
    exact u
  fin_cases i
  · exact z
  · exact w.trans z
  exact v.trans (w.trans z)
noncomputable abbrev FirstTetrahedronRegion := @exercise_10_18_first

theorem exercise_10_17_orientation (x : R 2) :
    C (1 : Equiv.Perm (Fin 2)) = ![0,![1,0],1] ∧
    C (Equiv.swap (0 : Fin 2) 1) = ![0,![0,1],1] ∧
    (fderiv ℝ (S (C 1)) x).det = 1 ∧
    (fderiv ℝ (S (C (Equiv.swap 0 1))) x).det = -1 ∧
    S (C (1 : Equiv.Perm (Fin 2))) '' Q 2 ∪ S (C (Equiv.swap 0 1)) '' Q 2 = Icc 0 1 := by
  refine ⟨?_,?_,by simp [exercise_10_18_sign],by simp [exercise_10_18_sign,Equiv.Perm.sign_swap],?_⟩
  · funext i j; fin_cases i <;> fin_cases j <;> rfl
  · funext i j; fin_cases i <;> fin_cases j <;> rfl
  simp_rw [helper_reverse_image,remark_10_41_image]
  ext y
  constructor
  · exact fun h => h.elim And.left And.left
  intro h
  rcases le_total (y 1) (y 0) with a|a
  · left; exact ⟨h,Fin.monotone_iff_le_succ.mpr (fun i => by fin_cases i; exact a)⟩
  right; exact ⟨h,Fin.monotone_iff_le_succ.mpr (fun i => by fin_cases i; exact a)⟩
noncomputable abbrev SquarePositiveChambers := @exercise_10_17_orientation

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
