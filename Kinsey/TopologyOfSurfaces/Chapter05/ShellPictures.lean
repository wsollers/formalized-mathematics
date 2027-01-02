import Kinsey.TopologyOfSurfaces.Chapter05.SphereShells

/-! Figure 4.5: three different complexes on the sphere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter02 Set Function Topology Metric
noncomputable section

/-- The nonempty sets of vertices other than the full one. -/
def shellSets (n : ℕ) : Set (Finset (Fin n)) := {s | s.Nonempty} \ {Finset.univ}

private lemma place_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : AffineBasis (Fin n) ℝ E) {x : Fin n → ℝ} (hx : ∑ i, x i = 1) (i : Fin n) :
    b.coord i (place b x) = x i := by
  have h := b.coord_apply_combination_of_mem (Finset.mem_univ i) hx
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hx] at h

/-- The boundary of a tetrahedron with its vertices, edges and faces. -/
theorem tetrahedron_shell (b : AffineBasis (Fin 4) ℝ (Point 3)) :
    CellComplex (drawnCells b) (shellSets 4) ∧
    Realization (drawnCells b) (shellSets 4) = frontier (convexHull ℝ (range b)) ∧
    Nonempty (↥(Realization (drawnCells b) (shellSets 4)) ≃ₜ UnitTwoSphere) := by
  have h := figure_4_1_simplex b b.ind
  have d := drop_cell h.1 (t := Finset.univ) Finset.univ_nonempty fun s _ k =>
    k.2.2 (Finset.subset_univ s)
  have c : (drawnCells b).core Finset.univ = interior (convexHull ℝ (range b)) := by
    rw [b.interior_convexHull]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      rw [place_coord b hx.1.2]
      exact (hx.2 i).mpr (Finset.mem_univ i)
    · intro hy
      have one := b.sum_coord_apply_eq_one y
      refine ⟨fun i => b.coord i y,⟨⟨fun i => (hy i).le,one⟩,fun i => iff_of_true (hy i) (Finset.mem_univ i)⟩,?_⟩
      have h := b.affineCombination_coord_eq_self y
      rwa [Finset.affineCombination_eq_linear_combination _ _ _ one] at h
  have cl : IsClosed (convexHull ℝ (range b)) := (finite_range b).isClosed_convexHull ℝ
  have r : Realization (drawnCells b) (shellSets 4) = frontier (convexHull ℝ (range b)) := by
    rw [frontier,cl.closure_eq,← c,← h.2.1]
    exact d.2
  refine ⟨d.1,r,?_⟩
  obtain ⟨e⟩ := body_shell (E := Point 3) (by simp [Point]) (convex_convexHull ℝ (range b))
    ⟨_,b.centroid_mem_interior_convexHull⟩ (isBounded_convexHull.mpr (finite_range b).isBounded)
  exact ⟨(Homeomorph.setCongr r).trans e⟩

/-- The cells of a cube: products of ends and open intervals. -/
def cubeCells : Cells ((Option Bool × Option Bool) × Option Bool) ((ℝ × ℝ) × ℝ) :=
  (intervalCells.times intervalCells).times intervalCells

/-- All cells of the cube but the solid one. -/
def cubeSides : Set ((Option Bool × Option Bool) × Option Bool) := {((none,none),none)}ᶜ

/-- The boundary of a cube with its vertices, edges and faces. -/
theorem cube_shell :
    CellComplex cubeCells cubeSides ∧
    Realization cubeCells cubeSides = frontier ((Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) ∧
    Nonempty (↥(Realization cubeCells cubeSides) ≃ₜ UnitTwoSphere) := by
  have i := figure_4_1_segment
  have q := times_complex i.1 i.1
  have h := times_complex q.1 i.1
  rw [q.2,i.2,univ_prod_univ,univ_prod_univ] at h
  have low (p : Option Bool) : intervalCells.dim p ≤ 1 := by rcases p with _ | _ <;> simp [intervalCells]
  have d := drop_cell h.1 (t := ((none,none),none)) (mem_univ _) fun s _ k => by
    have a := ((h.1.2.1 s (mem_univ s)).1.2.2.1 _ k).1
    have b : 1 + 1 + 1 < intervalCells.dim s.1.1 + intervalCells.dim s.1.2 + intervalCells.dim s.2 := a
    have := low s.1.1; have := low s.1.2; have := low s.2
    omega
  have e : (univ : Set ((Option Bool × Option Bool) × Option Bool)) \ {((none,none),none)} = cubeSides :=
    (compl_eq_univ_sdiff _).symm
  rw [e,h.2] at d
  have cv : Convex ℝ ((Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc (-1:ℝ) 1) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)
  have cp : IsCompact ((Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc (-1:ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have inner : interior ((Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc (-1:ℝ) 1) =
      (Ioo (-1) 1 ×ˢ Ioo (-1) 1) ×ˢ Ioo (-1) 1 := by
    rw [interior_prod_eq,interior_prod_eq,interior_Icc]
  have r : Realization cubeCells cubeSides = frontier ((Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) := by
    rw [frontier,cp.isClosed.closure_eq,inner]
    exact d.2
  refine ⟨d.1,r,?_⟩
  obtain ⟨e⟩ := body_shell (E := (ℝ × ℝ) × ℝ) (by simp) cv
    ⟨((0,0),0),by rw [inner]; simp⟩ cp.isBounded
  exact ⟨(Homeomorph.setCongr r).trans e⟩

private def size : Option Bool → ℕ
  | none => 1
  | some _ => 0

private lemma size_eq (p) : intervalCells.dim p = size p := by rcases p with _ | _ <;> rfl

private lemma cube_count (k : ℕ) : cellCount cubeCells cubeSides k = (Finset.univ.filter
    fun p : (Option Bool × Option Bool) × Option Bool => p ≠ ((none,none),none) ∧
      size p.1.1 + size p.1.2 + size p.2 = k).card := by
  refine cell_count _ fun p => ?_
  rw [Finset.mem_filter,← size_eq,← size_eq,← size_eq]
  exact ⟨fun h => ⟨Finset.mem_univ _,h.1,h.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩

private lemma tetra_count (b : AffineBasis (Fin 4) ℝ (Point 3)) (k : ℕ) :
    cellCount (drawnCells b) (shellSets 4) k = (Finset.univ.filter
    fun s : Finset (Fin 4) => (s.Nonempty ∧ s ≠ Finset.univ) ∧ s.card - 1 = k).card := by
  refine cell_count _ fun s => ?_
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _,h.1,h.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩

private lemma round_count (k : ℕ) : cellCount (roundCells 3) univ k = (Finset.univ.filter
    fun p : Fin 3 × Bool => p.1.val = k).card := by
  refine cell_count _ fun p => ?_
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _,h.2⟩,fun h => ⟨mem_univ _,h.2⟩⟩

/-- Figure 4.5. Three complexes on the sphere: the round sphere with two vertices and two edges on
its equator and two hemispheres, the boundary of any tetrahedron, and the boundary of a cube. Their
spaces are homeomorphic, but they have `2,2,2`, `4,6,4` and `8,12,6` cells of dimensions `0,1,2`. -/
theorem figure_4_5 :
    (CellComplex (roundCells 3) univ ∧ Realization (roundCells 3) univ = sphere 0 1 ∧
      cellCount (roundCells 3) univ 0 = 2 ∧ cellCount (roundCells 3) univ 1 = 2 ∧
      cellCount (roundCells 3) univ 2 = 2) ∧
    Nonempty (AffineBasis (Fin 4) ℝ (Point 3)) ∧
    (∀ b : AffineBasis (Fin 4) ℝ (Point 3), CellComplex (drawnCells b) (shellSets 4) ∧
      Realization (drawnCells b) (shellSets 4) = frontier (convexHull ℝ (range b)) ∧
      Nonempty (↥(Realization (drawnCells b) (shellSets 4)) ≃ₜ UnitTwoSphere) ∧
      cellCount (drawnCells b) (shellSets 4) 0 = 4 ∧ cellCount (drawnCells b) (shellSets 4) 1 = 6 ∧
      cellCount (drawnCells b) (shellSets 4) 2 = 4) ∧
    CellComplex cubeCells cubeSides ∧
    Realization cubeCells cubeSides = frontier ((Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) ∧
    Nonempty (↥(Realization cubeCells cubeSides) ≃ₜ UnitTwoSphere) ∧
    cellCount cubeCells cubeSides 0 = 8 ∧ cellCount cubeCells cubeSides 1 = 12 ∧
    cellCount cubeCells cubeSides 2 = 6 := by
  refine ⟨⟨round_complex.1,round_complex.2,?_,?_,?_⟩,
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [Point]),fun b => ?_,
    cube_shell.1,cube_shell.2.1,cube_shell.2.2,?_,?_,?_⟩
  iterate 3 rw [round_count]; decide
  · have h := tetrahedron_shell b
    refine ⟨h.1,h.2.1,h.2.2,?_,?_,?_⟩ <;> rw [tetra_count] <;> decide
  all_goals rw [cube_count]; decide

abbrev ThreeComplexesOnTheSphere := figure_4_5

end
end Kinsey.TopologyOfSurfaces.Chapter05
