import Kinsey.TopologyOfSurfaces.Chapter04.SurfaceTriangulation
import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop
import Kinsey.TopologyOfSurfaces.Chapter05.SurfaceClassification
import Kinsey.TopologyOfSurfaces.Chapter05.SphereShells
import Kinsey.TopologyOfSurfaces.Chapter05.PastedCells

/-! Every compact surface has planar diagrams and complexes with arbitrarily many faces. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter04.Words Set Function Topology

section Growth
set_option synthInstance.maxSize 1000

/-- Dividing twice gives thirty-six triangles for each old one. -/
lemma second_subdivision_count {V E F : Type*} [Fintype F] (K : Incidences V E F) :
    ∃ n, Nonempty (Triangulation (Fin (36 * Fintype.card F)) (Fin n) (Bary.Realized K)) := by
  classical
  obtain ⟨e⟩ := trim_space K
  obtain ⟨T,_⟩ := second_subdivision (trim K)
  obtain ⟨n,⟨j⟩⟩ := Finite.exists_equiv_fin (NewPoint (NewPoint (range (uncurry K.corner))
    (range (uncurry K.side)) F) (NewSide (range (uncurry K.side)) F) (Flag F))
  let i : Fin (36 * Fintype.card F) ≃ Flag (Flag F) := (Fintype.equivFinOfCardEq (by
    simp only [Chapter04.Flag,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ring)).symm
  exact ⟨n,⟨T.rename i j e⟩⟩

/-- A diagram gives a triangulation with more triangles than the diagram has polygons. -/
lemma larger_triangulation {W : List Word} (W0 : W ≠ []) (ne : ∀ w ∈ W, w ≠ []) :
    ∃ m n, W.length < m ∧ Nonempty (Triangulation (Fin m) (Fin n) (Pasted W)) := by
  have len : 0 < W.length := List.length_pos_iff.mpr W0
  have ne' (j) : W.get j ≠ [] := ne _ (List.get_mem W j)
  have : Nonempty (Pasted W) := ⟨tile W ⟨0,len⟩ (Chapter01.rim 1)⟩
  obtain ⟨e,-⟩ := figure_4_35 W ne'
  obtain ⟨n,⟨T⟩⟩ := second_subdivision_count (fan W)
  have le : W.length ≤ Fintype.card (Slice W) := by
    have := Fintype.card_le_of_injective (β := Slice W)
      (fun j : Fin W.length => ⟨j,0,List.length_pos_iff.mpr (ne' j)⟩) fun a b h => congrArg Sigma.fst h
    rwa [Fintype.card_fin] at this
  exact ⟨_,n,by omega,⟨T.rename (.refl _) (.refl _) e⟩⟩
end Growth

/-- The triangles of a triangulated surface form a planar diagram. -/
lemma triangle_diagram {X : Type} [TopologicalSpace X] (h : Surface X) {m n : ℕ}
    (T : Triangulation (Fin m) (Fin n) X) :
    ∃ W : List Word, W.length = m ∧ (∀ w ∈ W, w.length = 3) ∧ Nonempty (X ≃ₜ Pasted W) := by
  have := h.1
  obtain ⟨g⟩ : Nonempty (X ≃ₜ MeshSpace T.labels) := meshCoordinates T
  obtain ⟨three,inj,-,stars⟩ := closed_incidence T h
  choose p up hp using fun i => rising_triple (three i)
  have star (v : Fin n) : ∃ l : List (Fin m), (∀ i, i ∈ l ↔ v ∈ T.labels i) ∧
      Words.linked T.labels l = true := by
    rcases (incident T.labels v).eq_empty_or_nonempty with e | ne
    · exact ⟨[],fun i => ⟨fun h => absurd h List.not_mem_nil,
        fun h => absurd h (Set.eq_empty_iff_forall_notMem.mp e i)⟩,rfl⟩
    · obtain ⟨i,l,-,hs,hl⟩ := stars v ne
      refine ⟨i :: l,hs,linked_of _ ?_⟩
      rw [← List.cons_append] at hl
      exact hl.left_of_append
  choose fan fans using star
  have thin (i j : Fin m) (ij : i ≠ j) : (T.labels i ∩ T.labels j).card ≤ 2 := by
    by_contra! big
    have a : T.labels i ∩ T.labels j = T.labels i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [three i]; omega)
    have b : T.labels i ∩ T.labels j = T.labels j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [three j]; omega)
    exact ij (inj (a.symm.trans b))
  obtain ⟨e⟩ := mesh_triangles p _ fan up hp thin fans
  refine ⟨triangles p,List.length_ofFn,fun w hw => ?_,⟨g.trans e⟩⟩
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hw
  rfl

/-- The complex of a triangulation has one two-dimensional cell for each triangle. -/
lemma triangle_count {X : Type*} [TopologicalSpace X] [T2Space X] {m n : ℕ}
    (T : Triangulation (Fin m) (Fin n) X) :
    cellCount (simplexCells T) {s | Simplex T.labels s} 2 = m := by
  rw [cell_count (Finset.univ.image T.labels) fun s => ?_,
    Finset.card_image_of_injective _ T.unique,Finset.card_univ,Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨_,i,hi⟩,c⟩
    change s.card - 1 = 2 at c
    exact ⟨i,Finset.mem_univ i,(Finset.eq_of_subset_of_card_le hi (by rw [T.three i]; omega)).symm⟩
  · rintro ⟨i,-,rfl⟩
    refine ⟨⟨Finset.card_pos.mp (by rw [T.three i]; omega),i,Finset.Subset.refl _⟩,?_⟩
    change (T.labels i).card - 1 = 2
    rw [T.three i]

/-- The complex of a diagram has one two-dimensional cell for each polygon. -/
lemma polygon_count (W : List Word) : cellCount (pastedCells W) (pile W) 2 = W.length := by
  classical
  rw [cell_count (Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩) fun a => ?_,
    Finset.card_map,Finset.card_univ,Fintype.card_fin]
  rw [Finset.mem_map]
  constructor
  · rintro ⟨-,c⟩
    rcases a with j | l | x
    · exact ⟨j,Finset.mem_univ j,rfl⟩
    · exact absurd (show 1 = 2 from c) (by decide)
    · exact absurd (show 0 = 2 from c) (by decide)
  · rintro ⟨j,-,rfl⟩
    exact ⟨.inl ⟨j,rfl⟩,rfl⟩

/-- A diagram whose polygons have at least two sides can be cut into one with one more polygon. -/
lemma one_more_polygon {W : List Word} (W0 : W ≠ []) (two : ∀ w ∈ W, 2 ≤ w.length) :
    ∃ V : List Word, V.length = W.length + 1 ∧ (∀ w ∈ V, 2 ≤ w.length) ∧ Same W V := by
  obtain ⟨w,R,rfl⟩ := List.exists_cons_of_ne_nil W0
  obtain ⟨d,hd⟩ := fresh (w :: R)
  have hw := two w List.mem_cons_self
  obtain ⟨a,B,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (by omega : 0 < w.length))
  have hB : B ≠ [] := List.length_pos_iff.mp (by rw [List.length_cons] at hw; omega)
  have f := free_cons.mp (hd _ List.mem_cons_self)
  refine ⟨_,?_,?_,cut (A := [a]) (B := B) (by simp) hB (free_cons.mpr ⟨f.1,free_nil⟩) f.2
    fun w hw => hd w (List.mem_cons_of_mem _ hw)⟩
  · simp
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · rcases List.mem_cons.mp hv with rfl | hv
      · have := List.length_pos_iff.mpr hB
        simp only [List.length_append,List.length_singleton]; omega
      · exact two v (List.mem_cons_of_mem _ hv)

/-- Any Hausdorff space with a planar diagram, for example a surface with boundary, has diagrams
with every larger number of polygons, and complexes with that many two-dimensional cells. -/
theorem p068_l12_diagrams {X : Type*} [TopologicalSpace X] [T2Space X] {W : List Word} (W0 : W ≠ [])
    (two : ∀ w ∈ W, 2 ≤ w.length) (e : X ≃ₜ Pasted W) (k : ℕ) :
    ∃ V : List Word, V.length = W.length + k ∧ (∀ w ∈ V, 2 ≤ w.length) ∧ Nonempty (X ≃ₜ Pasted V) ∧
      CellComplex (pastedCells V) (pile V) ∧ Realization (pastedCells V) (pile V) = univ ∧
      cellCount (pastedCells V) (pile V) 2 = W.length + k := by
  have grow : ∃ V : List Word, V.length = W.length + k ∧ (∀ w ∈ V, 2 ≤ w.length) ∧ Same W V := by
    induction k with
    | zero => exact ⟨W,rfl,two,Same.refl W⟩
    | succ k ih =>
      obtain ⟨V,l,t,s⟩ := ih
      have V0 : V ≠ [] := List.length_pos_iff.mp (by have := List.length_pos_iff.mpr W0; omega)
      obtain ⟨U,l',t',s'⟩ := one_more_polygon V0 t
      exact ⟨U,by omega,t',s.trans s'⟩
  obtain ⟨V,l,t,⟨f⟩⟩ := grow
  have : T2Space (Pasted V) := (e.trans f).symm.isEmbedding.t2Space
  exact ⟨V,l,t,⟨e.trans f⟩,
    pasted_complex fun w hw => List.length_pos_iff.mp (by have := t w hw; omega),pasted_fills,
    (polygon_count V).trans l⟩

/-- A diagram has finitely many polygons, so a noncompact space has none. -/
lemma p068_l12_noncompact {X : Type*} [TopologicalSpace X] [NoncompactSpace X] (W : List Word) :
    IsEmpty (X ≃ₜ Pasted W) :=
  ⟨fun e => not_compactSpace_iff.mpr ‹_› e.symm.compactSpace⟩

/-- A nonempty compact surface has planar diagrams made of arbitrarily many triangles, and
complexes with arbitrarily many two-dimensional cells. -/
theorem p068_l12 {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (h : Surface X) (N : ℕ) :
    ∃ m ≥ N,
      (∃ W : List Word, W.length = m ∧ (∀ w ∈ W, w.length = 3) ∧ Nonempty (X ≃ₜ Pasted W)) ∧
      ∃ (A : Type) (C : Cells A X) (K : Set A), CellComplex C K ∧ Realization C K = univ ∧
        (∀ i ∈ K, C.dim i ≤ 2) ∧ cellCount C K 2 = m := by
  have := h.1
  have grow : ∃ m n, N ≤ m ∧ 0 < m ∧ Nonempty (Triangulation (Fin m) (Fin n) X) := by
    induction N with
    | zero =>
      obtain ⟨m,n,m0,T⟩ := surface_triangulable h
      exact ⟨m,n,Nat.zero_le _,m0,T⟩
    | succ N ih =>
      obtain ⟨m,n,le,m0,⟨T⟩⟩ := ih
      obtain ⟨W,rfl,three,⟨e⟩⟩ := triangle_diagram h T
      obtain ⟨m,n,lt,⟨S⟩⟩ := larger_triangulation (List.length_pos_iff.mp m0)
        fun w hw => List.length_pos_iff.mp (by rw [three w hw]; omega)
      exact ⟨m,n,by omega,by omega,⟨S.rename (.refl _) (.refl _) e.symm⟩⟩
  obtain ⟨m,n,le,-,⟨T⟩⟩ := grow
  exact ⟨m,le,triangle_diagram h T,_,_,_,simplex_complex T,simplex_fills T,
    fun _ hs => simplex_flat T hs,triangle_count T⟩

abbrev ManyDiagramsForOneSurface := @p068_l12

end Kinsey.TopologyOfSurfaces.Chapter05
