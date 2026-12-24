import Zorich.MathematicalAnalysis2.Chapter09.SeparatingTraces
import Mathlib.Topology.Instances.Matrix

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set

variable {X : Type*} [TopologicalSpace X]

-- PDF 37:19–20. The side containing the common point meets every
-- subspace. Apply connectedness to one that meets the other side.
theorem exercise_9_4_2_a (family : Set (Set X)) (a : X)
    (common : ∀ E ∈ family, a ∈ E) (connected : ∀ E ∈ family, definition_9_4_2 E) :
    definition_9_4_2 (⋃₀ family) := by
  rw [connected_iff_preconnected]
  intro U V first second cover left right
  obtain ⟨x,hx,inU⟩ := left
  obtain ⟨y,hy,inV⟩ := right
  obtain ⟨A,chosen,hA⟩ := mem_sUnion.mp hx
  obtain ⟨B,chosen',hB⟩ := mem_sUnion.mp hy
  rcases cover (mem_sUnion.mpr ⟨A,chosen,common A chosen⟩) with side | side
  · obtain ⟨z,inside,both⟩ := (connected_iff_preconnected B).mp (connected B chosen')
      U V first second ((subset_sUnion_of_mem chosen').trans cover)
      ⟨a,common B chosen',side⟩ ⟨y,hB,inV⟩
    exact ⟨z,mem_sUnion.mpr ⟨B,chosen',inside⟩,both⟩
  obtain ⟨z,inside,both⟩ := (connected_iff_preconnected A).mp (connected A chosen)
    U V first second ((subset_sUnion_of_mem chosen).trans cover)
    ⟨x,hA,inU⟩ ⟨a,common A chosen,side⟩
  exact ⟨z,mem_sUnion.mpr ⟨A,chosen,inside⟩,both⟩

-- An open set containing a point of the closure already meets E.
-- We keep the intermediate-set version for the oscillating graphs.
theorem betweenClosure {E F : Set X} (connected : definition_9_4_2 E)
    (contains : E ⊆ F) (inside : F ⊆ closure E) : definition_9_4_2 F := by
  rw [connected_iff_preconnected] at connected ⊢
  rintro U V first second cover ⟨x,hx,inU⟩ ⟨y,hy,inV⟩
  obtain ⟨a,left,member⟩ := mem_closure_iff.mp (inside hx) U first inU
  obtain ⟨b,right,member'⟩ := mem_closure_iff.mp (inside hy) V second inV
  obtain ⟨z,hz,both⟩ := connected U V first second (contains.trans cover)
    ⟨a,member,left⟩ ⟨b,member',right⟩
  exact ⟨z,contains hz,both⟩

-- PDF 37:21. The line and the parabola meet at (−1,0) and (1,0).
theorem exercise_9_4_2_b :
    ∃ A B : Set (ℝ × ℝ), definition_9_4_2 A ∧ definition_9_4_2 B ∧
      ¬ definition_9_4_2 (A ∩ B) := by
  let f := fun x : ℝ => (x,(0:ℝ))
  let g := fun x : ℝ => (x,x^2-1)
  have graph (h : ℝ → ℝ × ℝ) (continuous : Continuous h) :
      definition_9_4_2 (range h) := by
    have real : definition_9_4_2 (univ : Set ℝ) := p036_l37 ordConnected_univ
    rw [connected_iff_preconnected,← image_univ]
    exact ((connected_iff_preconnected _).mp real).image h continuous.continuousOn
  refine ⟨range f,range g,graph f (by unfold f; fun_prop),graph g (by unfold g; fun_prop),?_⟩
  intro connected
  apply (exercise_9_4_1_b_corrected _).1.mp connected
  let U := {p : ℝ × ℝ | p.1 < 0}
  let V := {p : ℝ × ℝ | 0 < p.1}
  refine ⟨U,V,isOpen_Iio.preimage continuous_fst,isOpen_Ioi.preimage continuous_fst,
    ⟨f (-1),⟨mem_range_self _,⟨-1,by norm_num [f,g]⟩⟩,by norm_num [U,f]⟩,
    ⟨f 1,⟨mem_range_self _,⟨1,by norm_num [f,g]⟩⟩,by norm_num [V,f]⟩,?_,?_⟩
  · rintro _ ⟨⟨x,rfl⟩,⟨y,equal⟩⟩
    have same : y = x := congrArg Prod.fst equal
    have root : y^2-1 = 0 := congrArg Prod.snd equal
    exact lt_or_gt_of_ne (show x ≠ 0 by intro zero; norm_num [same,zero] at root)
  exact disjoint_left.mpr fun p first second => lt_asymm (show p.1 < 0 from first.2) second.2

-- PDF 37:22.
theorem exercise_9_4_2_c {E : Set X} (connected : definition_9_4_2 E) :
    definition_9_4_2 (closure E) := betweenClosure connected subset_closure Subset.rfl

-- PDF 37:23–26. The entry coordinates carry the product topology.
abbrev SquareMatrices (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def p037_l23 (n : ℕ) : Set (SquareMatrices n) := {M | M.det ≠ 0}

theorem p037_l24 (n : ℕ) : IsOpen (p037_l23 n) := by
  have determinant : Continuous (fun M : SquareMatrices n => M.det) := continuous_id.matrix_det
  exact isOpen_ne_fun determinant continuous_const

theorem exercise_9_4_3 (n : ℕ) : definition_9_4_2 (p037_l23 n) ↔ n = 0 := by
  constructor
  · intro connected
    by_contra positive
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero positive⟩
    let reflection : SquareMatrices n := Matrix.diagonal (fun j => if j = i then -1 else 1)
    have negative : reflection.det = -1 := by
      rw [show reflection = _ from rfl,Matrix.det_diagonal]
      simp
    have determinant : Continuous (fun M : SquareMatrices n => M.det) := continuous_id.matrix_det
    apply (exercise_9_4_1_b_corrected _).1.mp connected
    let U := {M : SquareMatrices n | M.det < 0}
    let V := {M : SquareMatrices n | 0 < M.det}
    refine ⟨U,V,isOpen_Iio.preimage determinant,isOpen_Ioi.preimage determinant,
      ⟨reflection,by norm_num [p037_l23,negative],by norm_num [U,negative]⟩,
      ⟨1,by simp [p037_l23],by simp [V]⟩,
      fun M member => lt_or_gt_of_ne (show M.det ≠ 0 from member),?_⟩
    exact disjoint_left.mpr fun M first second =>
      lt_asymm (show M.det < 0 from first.2) second.2
  rintro rfl
  apply (connected_iff_preconnected _).mpr
  have unique : (p037_l23 0).Subsingleton := by
    intro M _ N _
    ext i
    exact Fin.elim0 i
  exact unique.isPreconnected

abbrev ConnectedUnionWithCommonPoint := @exercise_9_4_2_a
abbrev DisconnectedIntersection := @exercise_9_4_2_b
abbrev ConnectedClosure := @exercise_9_4_2_c
abbrev InvertibleRealMatrices := @p037_l23
abbrev InvertibleMatricesOpen := @p037_l24
abbrev DeterminantSeparation := @exercise_9_4_3

end
end Zorich.MathematicalAnalysis2.Chapter09
