import Kinsey.TopologyOfSurfaces.Chapter04.ClosedLists
import Kinsey.TopologyOfSurfaces.Chapter05.Meshes

/-! The seven-vertex torus and the eight-vertex Klein bottle of Exercises 5.15 and 5.16. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words

def cyclicSevenTriples : Fin 14 → Corners 7 :=
  ![
    (0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6),(0,2,3),(1,3,4),(2,4,5),(3,5,6),
    (0,4,6),(0,1,5),(1,2,6)]

def cyclicSevenFans : Fin 7 → List (Fin 14) :=
  ![
    [0,7,6,11,4,12],[0,8,1,13,5,12],[1,9,2,7,6,13],[0,7,2,10,3,8],[1,8,3,11,4,9],[2,9,4,12,5,10],
    [3,10,5,13,6,11]]

lemma cyclicSeven_pasted : Nonempty (MeshSpace cyclicSeven ≃ₜ Pasted (triangles cyclicSevenTriples)) :=
  mesh_triangles cyclicSevenTriples cyclicSeven cyclicSevenFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma cyclicSeven_script : Same (triangles cyclicSevenTriples) [HandleWord 1] :=
  run_same [
    .pick 7,.over,.roll 1,.join 3,.roll 1,.pick 2,.roll 1,.join 17,.roll 3,.pick 5,.roll 1,
    .join 2,.roll 4,.pick 5,.roll 1,.over,.roll 1,.pick 1,.join 10,.roll 6,.pick 1,.pick 1,
    .join 11,.roll 3,.pick 4,.over,.roll 1,.join 19,.roll 3,.pick 7,.roll 2,.over,.roll 1,.pick 1,
    .join 20,.roll 5,.pick 1,.roll 1,.join 25,.roll 2,.pick 3,.over,.roll 1,.join 27,.roll 3,
    .flip 26,.zip 26,.roll 4,.pick 2,.pick 1,.join 13,.roll 1,.pick 2,.over,.roll 1,.join 6,
    .roll 2,.pick 1,.roll 1,.join 4,.roll 2,.pick 1,.over,.roll 1,.join 5,.roll 3,.flip 1,.zip 1,
    .split 2 0,.roll 2,.pick 1,.roll 4,.pick 1,.join 18,.roll 3,.zip 9,.roll 9,.split 2 1,.roll 2,
    .pick 1,.roll 4,.pick 1,.join 12,.roll 3,.zip 0,.split 2 0,.roll 2,.pick 1,.roll 3,.join 41,
    .roll 1,.zip 34,.roll 5,.split 2 2,.roll 2,.pick 1,.roll 3,.pick 1,.join 33,.roll 1,
    .split 2 3,.roll 2,.pick 1,.roll 2,.join 1,.roll 1,.zip 0,.flip 3,.assemble 2 3 0 0 0,
    .name 2 0,.name 3 1] (by decide +kernel)

def twistedEightTriples : Fin 16 → Corners 8 :=
  ![
    (0,1,3),(1,2,3),(2,3,4),(0,2,4),(0,3,5),(3,5,6),(3,4,6),(4,6,7),(0,4,7),(0,5,7),(1,5,6),
    (0,1,6),(2,6,7),(0,2,6),(2,5,7),(1,2,5)]

def twistedEightFans : Fin 8 → List (Fin 16) :=
  ![
    [0,4,9,8,3,13,11],[0,1,15,10,11],[1,2,3,13,12,14,15],[0,1,2,6,5,4],[2,3,8,7,6],
    [4,5,10,15,14,9],[5,6,7,12,13,11,10],[7,8,9,14,12]]

lemma twistedEight_pasted : Nonempty (MeshSpace twistedEight ≃ₜ Pasted (triangles twistedEightTriples)) :=
  mesh_triangles twistedEightTriples twistedEight twistedEightFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma twistedEight_script : Same (triangles twistedEightTriples) [CrosscapWord 2] :=
  run_same [
    .roll 2,.pick 1,.pick 1,.join 11,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 19,.roll 4,
    .pick 1,.roll 2,.over,.roll 1,.pick 1,.join 20,.roll 2,.pick 1,.roll 1,.join 3,.roll 1,
    .pick 1,.roll 1,.over,.roll 1,.pick 1,.join 29,.roll 6,.pick 1,.roll 1,.join 28,.roll 3,
    .flip 30,.zip 30,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 38,.roll 6,.pick 1,.roll 1,.over,
    .roll 1,.pick 1,.join 4,.roll 1,.flip 39,.zip 39,.roll 3,.pick 1,.roll 1,.join 5,.pick 1,
    .roll 2,.join 46,.roll 1,.pick 1,.roll 2,.join 14,.roll 1,.pick 2,.over,.roll 1,.join 6,
    .roll 1,.pick 1,.roll 1,.join 22,.roll 1,.flip 55,.zip 55,.roll 1,.pick 1,.over,.roll 1,
    .join 23,.roll 2,.pick 1,.roll 2,.join 21,.roll 11,.split 2 0,.roll 2,.pick 1,.roll 4,
    .join 13,.roll 1,.flip 47,.zip 47,.roll 9,.split 2 3,.roll 2,.pick 1,.roll 4,.join 7,.roll 1,
    .zip 0,.split 2 0,.roll 2,.pick 1,.roll 5,.over,.roll 1,.join 2,.roll 1,.zip 10,.roll 5,
    .split 2 2,.roll 2,.pick 1,.roll 2,.over,.roll 1,.join 1,.roll 5,.split 2 1,.roll 2,.pick 1,
    .roll 2,.join 3,.roll 1,.zip 0,.roll 3,.gather 2 1,.flip 1,.name 1 0,.name 2 1] (by decide +kernel)

theorem cyclicSeven_torus : Nonempty (MeshSpace cyclicSeven ≃ₜ Torus) := by
  obtain ⟨e⟩ := cyclicSeven_pasted
  obtain ⟨f⟩ := cyclicSeven_script
  obtain ⟨g⟩ := torus_word (a := 0) (b := 1) (by decide)
  exact ⟨(e.trans f).trans g⟩

theorem twistedEight_klein : Nonempty (MeshSpace twistedEight ≃ₜ KleinBottle) := by
  obtain ⟨e⟩ := twistedEight_pasted
  obtain ⟨f⟩ := twistedEight_script
  obtain ⟨r⟩ : Same [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 0 true,Mark.mk 1 false]]
      [CrosscapWord 2] :=
    run_same [.roll 3,.gather 0 1,.name 0 1] (by decide +kernel)
  obtain ⟨g⟩ := klein_word (a := 0) (b := 1) (by decide)
  exact ⟨((e.trans f).trans r.symm).trans g⟩

/-- Exercise 5.15(3) for the torus: the seven-vertex list with fourteen triangles. -/
theorem exercise_5_15_3_torus :
    ∃ T : Triangulation (Fin 14) (Fin 7) Torus, T.labels = cyclicSeven ∧
      TriangulatedSurface T ∧ census T.labels = ⟨7,21,14⟩ := by
  obtain ⟨e⟩ := cyclicSeven_torus
  have h := exercise_5_15_3_incidence.2.2
  exact ⟨triangulateMesh h e,rfl,h,exercise_5_15_2_examples.2.2.1⟩
abbrev SevenVertexTriangulationOfTheTorus := exercise_5_15_3_torus

/-- Exercise 5.16: a triangulation of the Klein bottle on eight vertices. -/
theorem exercise_5_16 :
    ∃ T : Triangulation (Fin 16) (Fin 8) KleinBottle, T.labels = twistedEight ∧
      TriangulatedSurface T ∧ census T.labels = ⟨8,24,16⟩ := by
  obtain ⟨e⟩ := twistedEight_klein
  letI : T2Space KleinBottle := p073_l16.1
  exact ⟨triangulateMesh exercise_5_16_incidence e,rfl,exercise_5_16_incidence,
    exercise_5_15_2_examples.2.2.2⟩
abbrev EightVertexTriangulationOfTheKleinBottle := exercise_5_16

end Kinsey.TopologyOfSurfaces.Chapter05
