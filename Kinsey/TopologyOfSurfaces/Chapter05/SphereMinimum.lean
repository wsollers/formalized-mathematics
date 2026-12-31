import Kinsey.TopologyOfSurfaces.Chapter05.Meshes

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter02 Chapter04 Finset

-- The smallest bound does not require invariance of the Euler number.
-- A second triangle misses some vertex of the first. The other triangle
-- on an edge through that vertex is a third, and the face count is even.
private lemma closedBounds {I V : Type*} [Fintype I] [Nonempty I] [DecidableEq V]
    (L : I → Finset V) (h : ClosedSurfaceIncidence L) :
    4 ≤ (used L).card ∧ 6 ≤ (sides L).card ∧ 4 ≤ Fintype.card I := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a,b,c,hab,_,_,eq⟩ := card_eq_three.mp (h.1 i)
  have other (x y : V) (ne : x ≠ y) (hx : x ∈ L i) (hy : y ∈ L i) :
      ∃ j, i ≠ j ∧ x ∈ L j := by
    have sub : ({x,y} : Finset V) ⊆ L i :=
      insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    obtain ⟨j,k,diff,pair⟩ := h.2.2.1 {x,y} (by simp [ne]) ⟨i,sub⟩
    have mem (l) (hl : l ∈ ({j,k} : Set I)) : x ∈ L l := by
      rw [← pair] at hl
      exact (show ({x,y} : Finset V) ⊆ L l from hl) (by simp)
    by_cases same : i = j
    · exact ⟨k,same.symm ▸ diff,mem k (by simp)⟩
    · exact ⟨j,same,mem j (by simp)⟩
  have ha : a ∈ L i := by simp [eq]
  have hb : b ∈ L i := by simp [eq]
  obtain ⟨j,ij,_⟩ := other a b hab ha hb
  have missing : ∃ v ∈ L i, v ∉ L j := by
    by_contra! sub
    exact ij (h.2.1 (eq_of_subset_of_card_le sub (by rw [h.1,h.1])))
  obtain ⟨v,hv,away⟩ := missing
  obtain ⟨k,ik,hit⟩ : ∃ k, i ≠ k ∧ v ∈ L k := by
    by_cases same : v = a
    · exact other v b (same.symm ▸ hab) hv hb
    · exact other v a same hv ha
  have jk : j ≠ k := fun same => away (same.symm ▸ hit)
  have three : 3 ≤ Fintype.card I := by
    have card : ({i,j,k} : Finset I).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    rw [← card]
    exact card_le_univ _
  have inc := count_incidence L h
  exact ⟨four_vertices L h,by omega,by omega⟩

theorem exercise_5_15_3_sphere :
    ∃ T : Triangulation (Fin 4) (Fin 4) UnitTwoSphere, T.labels = tetra ∧
      TriangulatedSurface T ∧ census T.labels = ⟨4,6,4⟩ := by
  obtain ⟨e⟩ := tetraSphere
  have h := exercise_5_15_3_incidence.1
  exact ⟨triangulateMesh h e,rfl,h,exercise_5_15_2_examples.1⟩
abbrev TetrahedralTriangulationOfTheUnitSphere := exercise_5_15_3_sphere

theorem exercise_5_15_2_sphere :
    (∀ {I V : Type*} [Fintype I] [DecidableEq V] (T : Triangulation I V UnitTwoSphere),
      TriangulatedSurface T →
        4 ≤ (used T.labels).card ∧ 6 ≤ (sides T.labels).card ∧ 4 ≤ Fintype.card I) ∧
    (∃ T : Triangulation (Fin 4) (Fin 4) UnitTwoSphere, TriangulatedSurface T ∧
      census T.labels = ⟨4,6,4⟩) := by
  obtain ⟨S,_,hs,counts⟩ := exercise_5_15_3_sphere
  refine ⟨?_,S,hs,counts⟩
  intro I V fi dv T h
  obtain ⟨i,_⟩ := Set.iUnion_eq_univ_iff.mp T.cover (center S 0)
  letI : Nonempty I := ⟨i⟩
  exact closedBounds T.labels h
abbrev SharpSphereTriangulationCounts := exercise_5_15_2_sphere

end Kinsey.TopologyOfSurfaces.Chapter05
