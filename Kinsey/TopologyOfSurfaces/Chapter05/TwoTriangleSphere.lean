import Kinsey.TopologyOfSurfaces.Chapter04.BarycentricSpaces
import Kinsey.TopologyOfSurfaces.Chapter04.SecondSubdivision
import Kinsey.TopologyOfSurfaces.Chapter05.KleinTriangulations

/-! Figures 4.36 and 4.38: two triangles with the same three sides form a sphere. They are not a
triangulation, but the twelve triangles of their barycentric subdivision are. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Function Set Topology
noncomputable section

/-- Two triangles glued along all three sides. Side `i` is opposite to corner `i`. -/
@[reducible] def twoTriangles : Incidences (Fin 3) (Fin 3) (Fin 2) where
  tip i b := if b then i+2 else i+1
  side _ i := i
  corner _ i := i
  cornerAt _ i b := if b then i+2 else i+1
  tipMatchesCorner _ _ _ := rfl
  distinct := by decide
  opposite := by decide

lemma two_regular : regularIncidence twoTriangles := ⟨by decide,fun _ => injective_id⟩

def eyeTriples : Fin 12 → Corners 8 := ![
  (1,3,6),(2,3,6),(2,4,6),(0,4,6),(0,5,6),(1,5,6),
  (1,3,7),(2,3,7),(2,4,7),(0,4,7),(0,5,7),(1,5,7)]

private lemma eye_closed : ClosedSurfaceIncidence fun i => corners (eyeTriples i) := by
  refine closed_table _ ![3,0,1,0,2,4,0,6]
    ![[4,10,9],[5,11,6],[2,8,7],[1,7,6],[3,9,8],[5,11,10],[1,2,3,4,5],[7,8,9,10,11]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma eye_directed : Directed eyeTriples :=
  ⟨![1,-1,1,-1,1,-1,-1,1,-1,1,-1,1],by decide +kernel,by decide +kernel⟩

theorem eye_sphere :
    Nonempty (MeshSpace (fun i => corners (eyeTriples i)) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := closed_named ⟨false,0,0,by simp⟩ rfl eyeTriples 0 (by decide +kernel) eye_closed
    (linked_mesh _ 0 ![0,0,1,2,5,0,0,1,2,3,4,5] 4 (by decide +kernel) (by decide +kernel))
    ((by decide +kernel : (meshEuler fun i => corners (eyeTriples i)) = 2).trans (by decide))
    ⟨fun _ => rfl,fun _ => eye_directed⟩
  obtain ⟨f⟩ := sphere_named 0 (by simp)
  exact ⟨e.trans f⟩

def eyeFlag : Fin 12 ≃ Chapter04.Flag (Fin 2) where
  toFun := ![(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),
    (1,0,false),(1,0,true),(1,1,false),(1,1,true),(1,2,false),(1,2,true)]
  invFun p := ⟨6*p.1.val+2*p.2.1.val+p.2.2.toNat,by
    have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.toNat_le; omega⟩
  left_inv := by decide
  right_inv := by decide

def eyePoint : NewPoint (Fin 3) (Fin 3) (Fin 2) ≃ Fin 8 where
  toFun := Sum.elim ![0,1,2] (Sum.elim ![3,4,5] ![6,7])
  invFun := ![.inl 0,.inl 1,.inl 2,.inr (.inl 0),.inr (.inl 1),.inr (.inl 2),
    .inr (.inr 0),.inr (.inr 1)]
  left_inv := by decide
  right_inv := by decide

private lemma eye_labels (i : Fin 12) :
    (Bary.names twoTriangles (eyeFlag i)).map eyePoint.toEmbedding = corners (eyeTriples i) := by
  revert i
  decide +kernel

/-- The two triangles of Figure 4.36 form a sphere, and their barycentric subdivision, with its
twelve triangles and eight vertices numbered, is a triangulation of that sphere as a closed
surface. -/
theorem figure_4_38 : Nonempty (Bary.Realized twoTriangles ≃ₜ Chapter01.Globe) ∧
    ∃ T : Triangulation (Fin 12) (Fin 8) Chapter01.Globe, TriangulatedSurface T ∧
      ∀ i, T.labels i = (Bary.names twoTriangles (eyeFlag i)).map eyePoint.toEmbedding := by
  let S := Bary.firstSubdivision twoTriangles two_regular
  let R : Triangulation (Fin 12) (Fin 8) (Bary.Realized twoTriangles) :=
    S.rename eyeFlag eyePoint (.refl _)
  have labels : R.labels = fun i => corners (eyeTriples i) := funext eye_labels
  obtain ⟨d⟩ := meshCoordinates R
  obtain ⟨f⟩ := eye_sphere
  rw [labels] at d
  refine ⟨⟨d.trans f⟩,S.rename eyeFlag eyePoint (d.trans f),?_,fun _ => rfl⟩
  have h := eye_closed
  rwa [← labels] at h
abbrev TwoTriangleSphereSubdivision := figure_4_38

end
end Kinsey.TopologyOfSurfaces.Chapter05
