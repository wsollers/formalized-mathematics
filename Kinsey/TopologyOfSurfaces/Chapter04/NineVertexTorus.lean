import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop

/-! Exercise 4.13(5): the nine-vertex list is a torus. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03

def mesh₅Triples : Fin 18 → Corners 9 :=
  ![
    (0,1,3),(1,3,4),(0,2,3),(2,3,5),(1,2,5),(1,4,5),(0,1,6),(1,6,7),(2,7,8),(0,2,8),(1,2,7),
    (0,6,8),(4,6,7),(4,5,7),(5,7,8),(3,5,8),(3,6,8),(3,4,6)]

def mesh₅Fans : Fin 9 → List (Fin 18) :=
  ![
    [0,2,9,11,6],[0,1,5,4,10,7,6],[2,3,4,10,8,9],[0,1,17,16,15,3,2],[1,5,13,12,17],
    [3,4,5,13,14,15],[6,7,12,17,16,11],[7,10,8,14,13,12],[8,9,11,16,15,14]]

lemma mesh₅_pasted : Nonempty (MeshSpace mesh₅ ≃ₜ Pasted (triangles mesh₅Triples)) :=
  mesh_triangles mesh₅Triples mesh₅ mesh₅Fans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma mesh₅_script : Same (triangles mesh₅Triples) [HandleWord 1] :=
  run_same [
    .roll 2,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 12,.roll 1,.pick 1,.over,.roll 1,.join 3,
    .roll 1,.pick 1,.roll 1,.join 21,.roll 2,.pick 1,.roll 2,.join 23,.roll 1,.pick 1,.over,
    .roll 1,.join 14,.roll 5,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 1,.pick 1,.roll 1,
    .join 15,.roll 2,.pick 3,.over,.roll 1,.join 16,.roll 1,.pick 1,.roll 1,.join 25,.roll 2,
    .pick 1,.roll 2,.join 26,.roll 1,.pick 1,.over,.roll 1,.join 8,.roll 13,.pick 1,.roll 2,.over,
    .roll 1,.pick 1,.join 61,.roll 9,.pick 1,.roll 1,.join 41,.roll 1,.pick 1,.roll 1,.over,
    .roll 1,.pick 1,.join 52,.roll 15,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 32,.roll 1,
    .flip 53,.zip 53,.roll 10,.pick 1,.roll 2,.join 62,.roll 2,.pick 1,.pick 1,.join 33,.roll 2,
    .split 2 0,.roll 2,.pick 1,.roll 5,.pick 1,.join 13,.roll 3,.flip 11,.zip 11,.roll 15,
    .split 2 1,.roll 2,.pick 1,.roll 9,.join 2,.roll 1,.zip 0,.roll 2,.split 2 0,.roll 2,.pick 1,
    .roll 4,.join 43,.roll 1,.flip 71,.zip 71,.roll 11,.split 2 2,.roll 2,.pick 1,.roll 6,
    .join 35,.roll 1,.zip 0,.roll 3,.split 2 0,.roll 2,.pick 1,.roll 4,.pick 1,.join 31,.roll 3,
    .flip 2,.zip 2,.roll 1,.split 2 2,.roll 2,.pick 1,.roll 2,.join 42,.roll 1,.zip 6,.roll 5,
    .split 2 3,.roll 2,.pick 1,.roll 2,.pick 1,.join 1,.roll 3,.zip 2,.flip 0,.flip 3,
    .assemble 0 3 0 0 0,.name 3 1] (by decide +kernel)

/-- Exercise 4.13, list 5: the torus. -/
theorem exercise_4_13_5 : Nonempty (MeshSpace mesh₅ ≃ₜ Torus) := by
  obtain ⟨e⟩ := mesh₅_pasted
  obtain ⟨f⟩ := mesh₅_script
  obtain ⟨g⟩ := handle_word 0
  have h : HandleWord 1 = handle 0 := by rw [handle_step]; rfl
  rw [h] at f
  exact ⟨e.trans (f.trans g)⟩
abbrev FifthMeshIsTorus := exercise_4_13_5

end Kinsey.TopologyOfSurfaces.Chapter04.Words
