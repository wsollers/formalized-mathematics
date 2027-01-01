import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop
import Kinsey.TopologyOfSurfaces.Chapter05.Distinct

/-! Two triangulations of the same surface lead to the same standard polygon. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words

variable {m n m' n' : ℕ}

/-- A word whose labels come in pairs presents one of the standard polygons. -/
lemma word_normal {w : Word} (hp : Paired w) (ne : w ≠ []) :
    ∃ a : Normal, a.holes = 0 ∧ Nonempty (Pasted [w] ≃ₜ Pasted [a.word]) := by
  rcases word_types hp ne with ⟨_,⟨c,⟨e⟩⟩ | ⟨k,e⟩⟩ | ⟨_,k,e⟩
  · obtain ⟨f⟩ := sphere_word c
    obtain ⟨g⟩ := sphere_word 0
    exact ⟨⟨false,0,0,by simp⟩,rfl,⟨(e.trans f).trans g.symm⟩⟩
  · exact ⟨⟨false,k+1,0,by simp⟩,rfl,e⟩
  · exact ⟨⟨true,k+1,0,by simp⟩,rfl,e⟩

/-- The triangles of a closed connected surface are cut and pasted into a standard polygon. -/
theorem triangulated_normal {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    (T : Triangulation (Fin m) (Fin n) X) (h : TriangulatedSurface T) :
    ∃ a : Normal, a.holes = 0 ∧ Nonempty (X ≃ₜ Pasted [a.word]) := by
  obtain ⟨e⟩ := meshCoordinates T
  have c : ConnectedSpace (MeshSpace T.labels) := e.surjective.connectedSpace e.continuous
  have hm : 0 < m := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i,_⟩ := Set.iUnion_eq_univ_iff.mp T.cover x
    exact i.pos
  obtain ⟨v,v0,vp,⟨f⟩⟩ := develop_mesh hm h c
  obtain ⟨a,ha,⟨g⟩⟩ := word_normal vp v0
  exact ⟨a,ha,⟨(e.trans f).trans g⟩⟩

/-- Two triangulated closed connected surfaces are the same surface exactly when their triangles
reduce to one and the same standard polygon. -/
theorem triangulations_same_polygon {X Y : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space Y]
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    (T : Triangulation (Fin m') (Fin n') Y) (hT : TriangulatedSurface T) :
    (∃! a : Normal, a.holes = 0 ∧ Nonempty (X ≃ₜ Pasted [a.word])) ∧
    (∃! b : Normal, b.holes = 0 ∧ Nonempty (Y ≃ₜ Pasted [b.word])) ∧
    (Nonempty (X ≃ₜ Y) ↔ ∃ a : Normal, a.holes = 0 ∧
      Nonempty (X ≃ₜ Pasted [a.word]) ∧ Nonempty (Y ≃ₜ Pasted [a.word])) := by
  obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal S hS
  obtain ⟨b,hb,⟨f⟩⟩ := triangulated_normal T hT
  refine ⟨⟨a,⟨ha,⟨e⟩⟩,fun c ⟨hc,⟨g⟩⟩ => (p096_l07 hc ha).mp ⟨g.symm.trans e⟩⟩,
    ⟨b,⟨hb,⟨f⟩⟩,fun c ⟨hc,⟨g⟩⟩ => (p096_l07 hc hb).mp ⟨g.symm.trans f⟩⟩,fun ⟨g⟩ => ?_,?_⟩
  · exact ⟨a,ha,⟨e⟩,⟨g.symm.trans e⟩⟩
  · rintro ⟨c,_,⟨g⟩,⟨k⟩⟩
    exact ⟨g.trans k.symm⟩

end Kinsey.TopologyOfSurfaces.Chapter05
