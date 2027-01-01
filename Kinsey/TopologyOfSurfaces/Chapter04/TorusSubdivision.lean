import Kinsey.TopologyOfSurfaces.Chapter04.PolygonFans
import Kinsey.TopologyOfSurfaces.Chapter04.WordModels

/-! The second barycentric subdivision always triangulates, and Figure 4.39 for the torus. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Words Bary
noncomputable section
set_option synthInstance.maxSize 1000

/-- The square of Figure 4.39 with its sides named. -/
def torusSquare : List Word := [[⟨0,true⟩,⟨1,true⟩,⟨0,false⟩,⟨1,false⟩]]

instance : Nonempty (Pasted torusSquare) := ⟨Words.tile torusSquare ⟨0,by decide⟩ (Chapter01.rim 1)⟩

open scoped Classical in
/-- The second barycentric subdivision of any complex of triangles is a triangulation. For the
torus, cut from the center of its square into four triangles, it has 144 triangles. -/
theorem p081_l17 {V E F : Type*} (K : Incidences V E F) :
    (∃ T : Triangulation (Flag (Flag F)) (NewPoint (NewPoint V E F) (NewSide E F) (Flag F))
      (Realized K), T.labels = names (definition_4_10 K)) ∧
    Nonempty (Realized (fan torusSquare) ≃ₜ Torus) ∧
    Fintype.card (Flag (Flag (Slice torusSquare))) = 144 ∧
    ∃ T : Triangulation (Flag (Flag (Slice torusSquare))) _ Torus,
      T.labels = names (definition_4_10 (fan torusSquare)) := by
  refine ⟨second_subdivision K,?_⟩
  obtain ⟨d⟩ := torus_word (a := 0) (b := 1) (by decide)
  obtain ⟨e,_⟩ := figure_4_35 torusSquare (by decide)
  let c : Realized (fan torusSquare) ≃ₜ Torus := e.trans d
  refine ⟨⟨c⟩,(figure_4_39 (by decide)).2,?_⟩
  obtain ⟨T,hT⟩ := second_subdivision (fan torusSquare)
  refine ⟨T.rename (.refl _) (.refl _) c,?_⟩
  funext p
  exact Finset.map_refl.trans (congrFun hT p)
abbrev SecondSubdivisionTriangulates := @p081_l17

end
end Kinsey.TopologyOfSurfaces.Chapter04
