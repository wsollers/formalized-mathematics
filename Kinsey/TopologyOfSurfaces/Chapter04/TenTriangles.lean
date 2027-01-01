import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop

/-! The ten-triangle example of Section 4.4 and its hexagon (Figure 4.46). -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03

/-- The ten triangles `ABC, BDF, CEF, DAF, EBF, CDE, BCD, DEA, EAB, ACF` of the example in Step 1,
with the vertices `A, …, F` numbered from zero. -/
def tenMesh : Mesh 10 6 :=
  ![
    {0,1,2},{1,3,5},{2,4,5},{0,3,5},{1,4,5},{2,3,4},{1,2,3},{0,3,4},{0,1,4},{0,2,5}]

def tenMeshTriples : Fin 10 → Corners 6 :=
  ![
    (0,1,2),(1,3,5),(2,4,5),(0,3,5),(1,4,5),(2,3,4),(1,2,3),(0,3,4),(0,1,4),(0,2,5)]

def tenMeshFans : Fin 6 → List (Fin 10) :=
  ![
    [0,8,7,3,9],[0,6,1,4,8],[0,6,5,2,9],[1,3,7,5,6],[2,4,8,7,5],[1,3,9,2,4]]

lemma tenMesh_pasted : Nonempty (MeshSpace tenMesh ≃ₜ Pasted (triangles tenMeshTriples)) :=
  mesh_triangles tenMeshTriples tenMesh tenMeshFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma tenMesh_script : Same (triangles tenMeshTriples) [[Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false,
      Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false]] :=
  run_same [
    .roll 2,.pick 6,.roll 1,.over,.roll 1,.pick 1,.join 8,.roll 3,.pick 1,.roll 1,.over,.roll 1,
    .pick 1,.join 9,.pick 2,.roll 2,.join 23,.pick 2,.pick 1,.join 11,.roll 3,.pick 2,.roll 1,
    .join 15,.roll 2,.pick 1,.roll 1,.join 16,.roll 8,.pick 1,.roll 1,.over,.roll 1,.pick 1,
    .join 3,.roll 5,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 1,.roll 8,.pick 1,.roll 2,
    .join 17,.roll 3,.zip 2,.roll 3,.flip 10,.zip 10,.roll 5,.flip 22,.zip 22,.over] (by decide +kernel)

/-- Figure 4.45. A finite connected closed triangulated surface is developed, triangle by triangle
along edges, into one polygon with its sides paired. For the ten triangles of the example this
leaves the hexagon with the sides `EA, AF, FE, EA, AF, FE`. -/
theorem figure_4_45 :
    (∀ {m n : ℕ} {L : Mesh m n}, 0 < m → ClosedSurfaceIncidence L → ConnectedSpace (MeshSpace L) →
      ∃ v, v ≠ [] ∧ Paired v ∧ Nonempty (MeshSpace L ≃ₜ Pasted [v])) ∧
    Nonempty (MeshSpace tenMesh ≃ₜ Pasted [[Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false,
      Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false]]) := by
  refine ⟨fun hm h hc => develop_mesh hm h hc,?_⟩
  obtain ⟨e⟩ := tenMesh_pasted
  obtain ⟨f⟩ := tenMesh_script
  exact ⟨e.trans f⟩
abbrev DevelopingTriangulation := figure_4_45

/-- Figure 4.46. With `a = EA`, `b = AF` and `c = EF` the hexagon of the example reads
`a b c⁻¹ a b c⁻¹`. It is a projective plane. -/
theorem figure_4_46 :
    Nonempty (MeshSpace tenMesh ≃ₜ Pasted [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 false,
      Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 false]]) ∧
    Nonempty (MeshSpace tenMesh ≃ₜ ProjectivePlane) := by
  obtain ⟨e⟩ := figure_4_45.2
  obtain ⟨f⟩ : Same [[Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false,
      Mark.mk 4 false,Mark.mk 5 true,Mark.mk 29 false]] [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 false,
      Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 false]] :=
    run_same [.flip 4,.name 4 0,.name 5 1,.name 29 2] (by decide +kernel)
  obtain ⟨g⟩ := (figure_4_47 (Mark.mk 0 true) [Mark.mk 1 true,Mark.mk 2 false] (A := []) (B := [])
    (C := []) (by decide) (by simp [free_nil])).1
  obtain ⟨k⟩ := plane_word 0
  exact ⟨⟨e.trans f⟩,⟨e.trans (f.trans (g.trans k))⟩⟩
abbrev RelabelledHexagon := figure_4_46

end Kinsey.TopologyOfSurfaces.Chapter04.Words
