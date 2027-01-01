import Kinsey.TopologyOfSurfaces.Chapter05.Caps
import Kinsey.TopologyOfSurfaces.Chapter05.TorusMeshes

/-! The remark after Exercise 5.16: the eight-vertex Klein bottle is not unique. In the list
of Exercise 5.16 the side with ends 4 and 6 is exchanged for the other diagonal of its two
triangles. Vertex 4 then lies in only four triangles, which never happens in the old list. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words EdgeValues

/-- A connected closed list is the standard polygon with its Euler number and kind. -/
theorem closed_named {m n : ℕ} (a : Normal) (ha : a.holes = 0) (T : Fin m → Corners n)
    (root : Fin m) (up : ∀ i, Rising (T i)) (closed : ClosedSurfaceIncidence fun i => corners (T i))
    (conn : ConnectedSpace (Space T)) (chi : (meshEuler fun i => corners (T i)) = a.chi)
    (dir : Directed T ↔ a.twisted = false) : Nonempty (Space T ≃ₜ Pasted [a.word]) := by
  obtain ⟨v,ne,hp,⟨e⟩⟩ := develop_mesh (Fin.pos root) closed conn
  obtain ⟨b,hb,⟨f⟩⟩ := word_normal hp ne
  have t := mesh_type up root closed hb (e.trans f)
  have kind : a.twisted = b.twisted := by
    have := dir.symm.trans t.2
    cases h1 : a.twisted <;> cases h2 : b.twisted <;> simp [h1,h2] at this ⊢
  have same : a = b := (theorem_5_14_normal a b ha hb).mpr ⟨chi.symm.trans t.1,kind⟩
  exact same ▸ ⟨e.trans f⟩

def flippedTriples : Fin 16 → Corners 8 := ![
    (0,1,3),(0,1,6),(0,2,4),(0,2,6),(0,3,5),(0,4,7),(0,5,7),(1,2,3),(1,2,5),(1,5,6),(2,3,4),(2,
    5,7),(2,6,7),(3,4,7),(3,5,6),(3,6,7)]

/-- The list of Exercise 5.16 with one side flipped. -/
def flippedEight : Mesh 16 8 := ![
    {0,1,3},{0,1,6},{0,2,4},{0,2,6},{0,3,5},{0,4,7},{0,5,7},{1,2,3},{1,2,5},{1,5,6},{2,3,4},{2,
    5,7},{2,6,7},{3,4,7},{3,5,6},{3,6,7}]

private lemma flipped_corners : (fun i => corners (flippedTriples i)) = flippedEight := by
  decide +kernel

private lemma spread : Spread flippedTriples 0 ![0,0,3,1,0,6,4,0,7,1,7,8,3,10,4,14]
    ![1,-1,-1,1,1,-1,1,1,-1,-1,-1,1,-1,1,-1,-1]
    ![(0,1),(0,1),(0,2),(0,6),(0,3),(0,7),(0,5),(1,3),(1,2),(1,6),(2,3),(2,5),(2,6),(3,4),(3,5),(3,6)] 3 := by
  constructor <;> decide +kernel

lemma flipped_closed : ClosedSurfaceIncidence flippedEight := by
  refine closed_table _ ![0,0,2,0,2,4,1,5]
    ![[1,3,2,5,6,4],[1,9,8,7],[3,12,11,8,7,10],[4,14,15,13,10,7],[5,13,10],[6,11,8,9,14],[3,12,15,14,9],[6,11,12,15,13]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

theorem flippedEight_klein : Nonempty (MeshSpace flippedEight ≃ₜ KleinBottle) := by
  have closed : ClosedSurfaceIncidence fun i => corners (flippedTriples i) :=
    flipped_corners ▸ flipped_closed
  have chi : (meshEuler fun i => corners (flippedTriples i)) = 0 := by decide +kernel
  obtain ⟨e⟩ := closed_named ⟨true,2,0,by simp⟩ rfl flippedTriples 0 (by decide +kernel) closed
    (linked_mesh _ 0 _ _ spread.reach (by decide +kernel)) (chi.trans (by decide))
    ⟨fun h => absurd h (spread.undirected (a := 5) (b := 7) (by decide +kernel)),fun h => nomatch h⟩
  obtain ⟨f⟩ := klein_named 0 (by simp)
  have g : Nonempty (MeshSpace (fun i => corners (flippedTriples i)) ≃ₜ KleinBottle) := ⟨e.trans f⟩
  rwa [flipped_corners] at g

/-- There are two triangulations of the Klein bottle on eight vertices, with equal counts, that
no renaming of vertices and triangles carries to each other. -/
theorem p115_l11 : ∃ S T : Triangulation (Fin 16) (Fin 8) KleinBottle,
    TriangulatedSurface S ∧ TriangulatedSurface T ∧
    census S.labels = ⟨8,24,16⟩ ∧ census T.labels = ⟨8,24,16⟩ ∧
    ¬ ∃ (f : Fin 16 ≃ Fin 16) (g : Fin 8 ≃ Fin 8), ∀ i v, v ∈ S.labels i ↔ g v ∈ T.labels (f i) := by
  letI : T2Space KleinBottle := p073_l16.1
  obtain ⟨e⟩ := twistedEight_klein
  obtain ⟨d⟩ := flippedEight_klein
  have count : census flippedEight = ⟨8,24,16⟩ := by decide +kernel
  refine ⟨triangulateMesh exercise_5_16_incidence e,triangulateMesh flipped_closed d,
    exercise_5_16_incidence,flipped_closed,exercise_5_15_2_examples.2.2.2,count,?_⟩
  rintro ⟨f,g,h⟩
  have h' : ∀ i v, v ∈ twistedEight i ↔ g v ∈ flippedEight (f i) := h
  have four : (Finset.univ.filter fun i => (4 : Fin 8) ∈ flippedEight i).card = 4 := by decide +kernel
  have more : ∀ v, 5 ≤ (Finset.univ.filter fun i => v ∈ twistedEight i).card := by decide +kernel
  have same : (Finset.univ.filter fun i => g.symm 4 ∈ twistedEight i).card =
      (Finset.univ.filter fun i => (4 : Fin 8) ∈ flippedEight i).card := by
    refine Finset.card_equiv f fun i => ?_
    simp [h' i (g.symm 4)]
  have := more (g.symm 4)
  omega
abbrev EightVertexKleinBottleNotUnique := p115_l11

end Kinsey.TopologyOfSurfaces.Chapter05
