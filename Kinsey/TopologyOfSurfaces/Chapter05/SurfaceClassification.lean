import Kinsey.TopologyOfSurfaces.Chapter04.SurfaceTriangulation
import Kinsey.TopologyOfSurfaces.Chapter04.ArbitrarySums
import Kinsey.TopologyOfSurfaces.Chapter04.RimCharts
import Kinsey.TopologyOfSurfaces.Chapter05.NaturalStars
import Kinsey.TopologyOfSurfaces.Chapter05.Refinements
import Kinsey.TopologyOfSurfaces.Chapter10.HalfBall

/-! Every compact connected surface is one of the standard ones. A surface has a finite
triangulation, and no edge of it is exposed, since boundary points are not surface points. The
triangles are then cut and pasted into a standard polygon. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter04.Words
noncomputable section

/-- No triangulation of a surface without boundary has an exposed edge. -/
lemma no_exposed {I V X : Type} [Finite I] [Finite V] [DecidableEq V] [TopologicalSpace X]
    (T : Triangulation I V X) (h : Surface X) (e : Finset V) : ¬ BoundaryEdge T.labels e := by
  intro he
  have s : definition_4_6 1 X := fun x => .inl (h.2 x)
  obtain ⟨edges,stars⟩ := natural_stars T s
  obtain ⟨two,i,hi⟩ := id he
  have sub : e ⊆ T.labels i := by
    have : i ∈ edgeStar T.labels e := by rw [hi]; rfl
    exact this
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  obtain ⟨y,_,hy⟩ := coordinate_onto T i (fun w => if w = v then 1 else 0)
    (fun w => by split_ifs <;> norm_num)
    (fun w hw => if_neg fun (q : w = v) => hw (q ▸ sub hv)) (by simp [sub hv])
  have rim : OnRim T y := ⟨e,he,fun w hw => by
    rw [hy]; exact if_neg fun (q : w = v) => hw (q ▸ hv)⟩
  rcases rim_chart T edges stars y with ⟨_,b⟩ | ⟨n,_⟩
  · exact Chapter10.boundary_not_round b (h.2 y)
  · exact n rim

/-- Every finite triangulation of a surface satisfies the three conditions of Definition 4.11. -/
theorem closed_incidence {I V X : Type} [Finite I] [Finite V] [DecidableEq V] [TopologicalSpace X]
    (T : Triangulation I V X) (h : Surface X) : TriangulatedSurface T := by
  have s : definition_4_6 1 X := fun x => .inl (h.2 x)
  obtain ⟨edges,stars⟩ := natural_stars T s
  refine ⟨T.three,T.unique,fun e two ne => ?_,fun v hv => ?_⟩
  · exact (edges e two ne).resolve_left (no_exposed T h e)
  · refine (stars v hv).resolve_right ?_
    rintro ⟨_,_,_,a,_,_,_,_,_,_,r,_⟩
    exact no_exposed T h a r.1

/-- A compact connected surface is homeomorphic to one of the standard polygons. -/
theorem surface_normal {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) : ∃ a : Normal, a.holes = 0 ∧ Nonempty (X ≃ₜ Pasted [a.word]) := by
  have := h.1
  obtain ⟨m,n,_,⟨T⟩⟩ := surface_triangulable h
  exact triangulated_normal T (closed_incidence T h)

/-- A nonempty compact connected surface is a sphere, a sum of tori or a sum of projective planes.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem theorem_4_14_corrected {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) : Standard X := by
  have := h.1
  obtain ⟨m,n,_,⟨T⟩⟩ := surface_triangulable h
  exact (triangulated_standard T (closed_incidence T h)).2.2
abbrev ClosedSurfacesAreStandard := @theorem_4_14_corrected

/-- Exercise 4.11 for compact surfaces: their connected sum has a finite triangulation. -/
theorem exercise_4_11_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) :
    ∃ m n, Nonempty (Triangulation (Fin m) (Fin n) (definition_4_8 hX hY p q φ)) := by
  have a : CompactSpace p.rest := isCompact_iff_compactSpace.mp p.openCore.isClosed_compl.isCompact
  have b : CompactSpace q.rest := isCompact_iff_compactSpace.mp q.openCore.isClosed_compl.isCompact
  have c : CompactSpace (definition_4_8 hX hY p q φ) := Quotient.compactSpace
  exact p083_l04 (exercise_4_7_surface hX hY p q φ)

end
end Kinsey.TopologyOfSurfaces.Chapter05
