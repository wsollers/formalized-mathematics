import Kinsey.TopologyOfSurfaces.Chapter06.Betti
import Kinsey.TopologyOfSurfaces.Chapter05.Graphs
import Kinsey.TopologyOfSurfaces.Chapter09.Homotopies

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter01 Chapter05 Chapter06 Module
open scoped ContinuousMap
noncomputable section

def circuits : Glyph → ℕ
  | .B | .eight => 2
  | .A | .D | .O | .P | .Q | .R | .zero | .four | .six | .nine => 1
  | _ => 0

private lemma spans (a : Outline) : Spans (ports a.graph) Finset.univ := by
  let r : Fin a.graph.vertices := ⟨0,by cases a <;> decide⟩
  let L := ports a.graph
  have short : ∀ v, v = r ∨ ∃ i, L i true = v ∧
      (L i false = r ∨ ∃ j, L j false = r ∧ L j true = L i false) := by
    unfold L r
    cases a <;> decide
  refine ⟨⟨r⟩,fun x y p hp => ?_⟩
  have edge (i) : p (L i false) = p (L i true) := hp i (Finset.mem_univ i)
  have root (v) : p v = p r := by
    rcases short v with e | ⟨i,rfl,h⟩
    · rw [e]
    rw [← edge]
    rcases h with h | ⟨j,hj,hi⟩
    · rw [h]
    · rw [← hi,← edge,hj]
  exact (root x).trans (root y).symm

def glyphBetti (g : Glyph) :=
  Betti (incidence (ports g.outline.graph)) (0 : Null →ₗ[ℤ] Chain (Fin g.outline.graph.strokes))

theorem exercise_9_2_ranks (g : Glyph) :
    Graph g.outline.graph ∧ glyphBetti g = circuits g := by
  let G := g.outline.graph
  let L := ports G
  have h := spans g.outline
  refine ⟨(p097_l24_connected _).2 h,?_⟩
  let d := (0 : Chain (Fin G.vertices) →ₗ[ℤ] Null)
  let b := (0 : Null →ₗ[ℤ] Chain (Fin G.strokes))
  have base : Betti d (incidence L) = 1 := by
    rw [p149_l02 L (fun _ => ()) (fun _ => ⟨h.1.some,rfl⟩)
      (fun x y => ⟨fun _ => h.2 x y,fun _ => rfl⟩)]
    simp
  have v := p148_l13 d (incidence L) (fun _ => rfl)
  rw [base] at v
  have fullKernel : LinearMap.ker d = ⊤ := LinearMap.ker_eq_top.mpr rfl
  have vertexRank : finrank ℤ (LinearMap.ker d) = G.vertices := by
    rw [fullKernel]
    exact (finrank_top ℤ (Chain (Fin G.vertices))).trans
      ((p147_l11 (Fin G.vertices)).trans (Fintype.card_fin _))
  have vertexCount : G.vertices = 1 + finrank ℤ (LinearMap.range (incidence L)) :=
    vertexRank.symm.trans v
  have strokeCount : G.strokes = Betti (incidence L) b + finrank ℤ (LinearMap.range b) +
      finrank ℤ (LinearMap.range (incidence L)) := by
    have e := p148_l10 (incidence L)
    rw [p147_l11,Fintype.card_fin,p148_l13 _ b (fun _ => map_zero _)] at e
    exact e
  have boundaryRank : finrank ℤ (LinearMap.range b) = 0 := by simp [b]
  have census : G.strokes + 1 = G.vertices + circuits g := by
    unfold G
    cases g <;> decide
  change Betti (incidence L) b = circuits g
  omega
abbrev StrokeGraphCycleRanks := exercise_9_2_ranks

theorem exercise_9_2_same (g h : Glyph) (e : g.outline = h.outline) :
    Nonempty (g.space ≃ₕ h.space) :=
  ((exercise_1_1 g h).2 e).map Homeomorph.toHomotopyEquiv
abbrev SameOutlineSameHomotopyType := exercise_9_2_same

end
end Kinsey.TopologyOfSurfaces.Chapter09
