import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop

/-! Exercise 4.16: three closed triangle lists. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03

/-- List (1) of Exercise 4.16, in the printed order. The letters `A, …, L` that occur
are numbered from zero in alphabetical order. -/
def firstMesh : Mesh 26 12 :=
  ![
    {0,1,3},{1,9,11},{1,9,10},{0,2,8},{1,2,7},{0,6,8},{4,6,7},{4,5,7},{4,9,10},{4,10,11},{1,3,4},
    {0,2,3},{2,3,5},{1,2,5},{1,4,11},{4,5,9},{1,5,10},{0,1,6},{2,7,8},{5,7,8},{5,10,11},{5,9,11},
    {3,5,8},{3,6,8},{3,4,6},{1,6,7}]

def firstMeshTriples : Fin 26 → Corners 12 :=
  ![
    (0,1,3),(1,9,11),(1,9,10),(0,2,8),(1,2,7),(0,6,8),(4,6,7),(4,5,7),(4,9,10),(4,10,11),(1,3,4),
    (0,2,3),(2,3,5),(1,2,5),(1,4,11),(4,5,9),(1,5,10),(0,1,6),(2,7,8),(5,7,8),(5,10,11),(5,9,11),
    (3,5,8),(3,6,8),(3,4,6),(1,6,7)]

def firstMeshFans : Fin 12 → List (Fin 26) :=
  ![
    [0,11,3,5,17],[0,10,14,1,2,16,13,4,25,17],[3,11,12,13,4,18],[0,10,24,23,22,12,11],
    [6,7,15,8,9,14,10,24],[7,15,21,20,16,13,12,22,19],[5,17,25,6,24,23],[4,18,19,7,6,25],
    [3,5,23,22,19,18],[1,2,8,15,21],[2,8,9,20,16],[1,14,9,20,21]]

lemma firstMesh_pasted : Nonempty (MeshSpace firstMesh ≃ₜ Pasted (triangles firstMeshTriples)) :=
  mesh_triangles firstMeshTriples firstMesh firstMeshFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma firstMesh_script : Same (triangles firstMeshTriples) [CrosscapWord 3] :=
  run_same [
    .roll 2,.pick 10,.roll 1,.over,.roll 1,.pick 1,.join 15,.roll 1,.pick 10,.over,.roll 1,
    .join 3,.roll 2,.pick 3,.roll 1,.join 2,.roll 2,.pick 4,.over,.roll 1,.join 8,.roll 2,
    .pick 13,.over,.roll 1,.join 6,.roll 3,.flip 1,.zip 1,.roll 3,.pick 8,.roll 1,.join 27,
    .roll 2,.pick 8,.roll 2,.join 29,.roll 2,.pick 3,.roll 1,.over,.roll 1,.pick 1,.join 14,
    .roll 1,.pick 10,.pick 1,.join 32,.roll 9,.flip 31,.zip 31,.roll 3,.pick 16,.roll 1,.join 18,
    .roll 1,.pick 3,.roll 2,.over,.roll 1,.pick 1,.join 79,.roll 3,.pick 14,.roll 1,.join 40,
    .roll 2,.pick 13,.roll 1,.join 42,.roll 2,.pick 12,.over,.roll 1,.join 44,.roll 3,.flip 41,
    .zip 41,.roll 3,.pick 9,.roll 2,.over,.roll 1,.pick 1,.join 92,.roll 3,.pick 3,.pick 1,
    .join 55,.roll 2,.pick 5,.roll 1,.over,.roll 1,.pick 1,.join 16,.roll 13,.pick 1,.pick 1,
    .join 23,.roll 14,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 21,.roll 6,.pick 4,.roll 1,
    .join 17,.roll 12,.pick 1,.roll 2,.join 118,.roll 1,.pick 1,.roll 1,.join 58,.roll 3,.pick 1,
    .pick 1,.join 57,.roll 6,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 70,.roll 14,.pick 1,
    .roll 1,.over,.roll 1,.pick 1,.join 69,.roll 1,.flip 119,.zip 119,.roll 2,.split 2 0,.roll 2,
    .pick 1,.roll 6,.join 68,.roll 1,.zip 80,.roll 17,.split 2 1,.roll 2,.pick 1,.roll 10,
    .join 54,.roll 1,.zip 0,.roll 3,.split 2 0,.roll 2,.pick 1,.roll 3,.join 67,.roll 1,.zip 19,
    .roll 13,.split 2 2,.roll 2,.pick 1,.roll 9,.pick 1,.join 22,.roll 3,.zip 0,.roll 2,
    .split 2 0,.roll 2,.pick 1,.roll 7,.pick 1,.join 131,.roll 3,.flip 2,.zip 2,.roll 2,
    .split 2 2,.roll 2,.pick 1,.roll 3,.over,.roll 1,.join 59,.roll 9,.split 2 3,.roll 2,.pick 1,
    .roll 6,.over,.roll 1,.join 71,.roll 1,.flip 0,.zip 0,.split 2 0,.roll 2,.pick 1,.roll 2,
    .over,.roll 1,.pick 1,.join 53,.roll 1,.split 2 4,.roll 2,.pick 1,.roll 4,.over,.roll 1,
    .pick 1,.join 2,.roll 3,.flip 1,.zip 1,.roll 5,.gather 3 1,.flip 0,.roll 4,.gather 0 3,
    .roll 4,.gather 4 2,.flip 0,.flip 3,.name 3 1,.name 4 2] (by decide +kernel)

/-- Exercise 4.16(1): the surface is the sum of three projective planes. -/
theorem exercise_4_16_1 : Surface (MeshSpace firstMesh) ∧ IteratedSum ProjectivePlane 3 (MeshSpace firstMesh) := by
  obtain ⟨e⟩ := firstMesh_pasted
  obtain ⟨f⟩ := firstMesh_script
  have h := p078_l10 (n := 3) (by decide)
  exact ⟨Surface.pull (e.trans f) h.1,h.2.congr (e.trans f)⟩
abbrev FirstClosedList := exercise_4_16_1

/-- List (2) of Exercise 4.16, in the printed order. The letters `A, …, Z` that occur
are numbered from zero in alphabetical order. -/
def secondMesh : Mesh 54 26 :=
  ![
    {0,1,7},{0,6,7},{0,6,14},{0,5,14},{0,5,23},{0,3,23},{0,3,9},{0,2,9},{0,2,18},{0,4,18},
    {0,4,25},{0,1,25},{2,18,22},{17,18,22},{13,17,18},{4,13,18},{4,24,25},{21,24,25},{20,21,24},
    {15,16,20},{21,22,25},{17,21,22},{1,22,25},{1,2,22},{1,2,8},{1,7,8},{7,8,11},{7,10,11},
    {6,7,10},{5,6,10},{5,6,19},{14,15,19},{6,14,19},{5,10,14},{10,14,15},{10,11,15},{11,15,16},
    {11,12,16},{12,16,17},{16,17,21},{16,20,21},{5,19,23},{19,20,23},{15,19,20},{20,23,24},
    {3,23,24},{3,4,24},{3,4,13},{3,9,13},{9,12,13},{12,13,17},{8,9,12},{2,8,9},{8,11,12}]

def secondMeshTriples : Fin 54 → Corners 26 :=
  ![
    (0,1,7),(0,6,7),(0,6,14),(0,5,14),(0,5,23),(0,3,23),(0,3,9),(0,2,9),(0,2,18),(0,4,18),
    (0,4,25),(0,1,25),(2,18,22),(17,18,22),(13,17,18),(4,13,18),(4,24,25),(21,24,25),(20,21,24),
    (15,16,20),(21,22,25),(17,21,22),(1,22,25),(1,2,22),(1,2,8),(1,7,8),(7,8,11),(7,10,11),
    (6,7,10),(5,6,10),(5,6,19),(14,15,19),(6,14,19),(5,10,14),(10,14,15),(10,11,15),(11,15,16),
    (11,12,16),(12,16,17),(16,17,21),(16,20,21),(5,19,23),(19,20,23),(15,19,20),(20,23,24),
    (3,23,24),(3,4,24),(3,4,13),(3,9,13),(9,12,13),(12,13,17),(8,9,12),(2,8,9),(8,11,12)]

def secondMeshFans : Fin 26 → List (Fin 54) :=
  ![
    [0,1,2,3,4,5,6,7,8,9,10,11],[0,11,22,23,24,25],[7,8,12,23,24,52],[5,6,48,47,46,45],
    [9,10,16,46,47,15],[3,4,41,30,29,33],[1,2,32,30,29,28],[0,1,28,27,26,25],[24,25,26,53,51,52],
    [6,7,52,51,49,48],[27,28,29,33,34,35],[26,27,35,36,37,53],[37,38,50,49,51,53],
    [14,15,47,48,49,50],[2,3,33,34,31,32],[19,36,35,34,31,43],[19,36,37,38,39,40],
    [13,14,50,38,39,21],[8,9,15,14,13,12],[30,32,31,43,42,41],[18,40,19,43,42,44],
    [17,18,40,39,21,20],[12,13,21,20,22,23],[4,5,45,44,42,41],[16,17,18,44,45,46],
    [10,11,22,20,17,16]]

lemma secondMesh_pasted : Nonempty (MeshSpace secondMesh ≃ₜ Pasted (triangles secondMeshTriples)) :=
  mesh_triangles secondMeshTriples secondMesh secondMeshFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma secondMesh_script : Same (triangles secondMeshTriples) [CrosscapWord 3] :=
  run_same [
    .pick 1,.over,.roll 1,.join 7,.roll 2,.pick 1,.roll 1,.join 6,.roll 2,.pick 1,.over,.roll 1,
    .join 14,.roll 2,.pick 1,.roll 1,.join 5,.roll 2,.pick 1,.over,.roll 1,.join 23,.roll 2,
    .pick 1,.roll 1,.join 3,.roll 2,.pick 1,.over,.roll 1,.join 9,.roll 2,.pick 1,.roll 1,.join 2,
    .roll 2,.pick 1,.over,.roll 1,.join 18,.roll 2,.pick 1,.roll 1,.join 4,.roll 2,.pick 1,.over,
    .roll 1,.join 25,.roll 3,.flip 1,.zip 1,.roll 9,.pick 1,.roll 1,.over,.roll 1,.pick 1,
    .join 70,.pick 1,.roll 2,.join 490,.roll 2,.pick 1,.roll 2,.over,.roll 1,.pick 1,.join 460,
    .roll 1,.pick 1,.over,.roll 1,.join 122,.roll 1,.zip 356,.roll 2,.pick 1,.pick 1,.join 129,
    .pick 1,.roll 2,.over,.roll 1,.pick 1,.join 649,.roll 15,.pick 1,.roll 2,.join 570,.roll 3,
    .pick 2,.pick 1,.join 571,.roll 11,.pick 2,.over,.roll 1,.join 464,.roll 9,.pick 2,.roll 2,
    .over,.roll 1,.pick 1,.join 597,.roll 1,.zip 51,.roll 9,.pick 2,.roll 2,.over,.roll 1,.pick 1,
    .join 74,.roll 18,.pick 2,.roll 1,.join 28,.roll 2,.pick 2,.over,.roll 1,.join 34,.roll 20,
    .pick 28,.over,.roll 1,.join 61,.roll 3,.flip 60,.zip 60,.roll 1,.pick 2,.roll 1,.join 190,
    .roll 2,.pick 2,.over,.roll 1,.join 193,.roll 2,.pick 2,.roll 2,.join 192,.roll 1,.pick 2,
    .roll 2,.join 166,.roll 1,.pick 5,.roll 1,.join 140,.roll 3,.pick 2,.roll 1,.over,.roll 1,
    .pick 1,.join 136,.roll 15,.pick 3,.roll 1,.over,.roll 1,.pick 1,.join 170,.roll 2,.pick 10,
    .pick 1,.join 153,.roll 25,.pick 2,.over,.roll 1,.join 383,.roll 2,.pick 2,.roll 2,.join 379,
    .roll 1,.pick 2,.over,.roll 1,.join 275,.roll 1,.pick 2,.roll 1,.join 301,.roll 1,.pick 1,
    .roll 1,.over,.roll 1,.pick 1,.join 406,.roll 25,.pick 4,.roll 2,.over,.roll 1,.pick 1,
    .join 541,.roll 28,.pick 3,.roll 2,.join 463,.roll 14,.pick 4,.roll 1,.join 409,.roll 3,
    .flip 410,.zip 410,.roll 7,.pick 3,.pick 1,.join 517,.roll 19,.pick 3,.over,.roll 1,.join 544,
    .roll 1,.pick 3,.roll 2,.join 622,.roll 1,.pick 3,.over,.roll 1,.join 102,.roll 1,.zip 128,
    .roll 1,.pick 3,.roll 1,.join 82,.roll 1,.flip 117,.zip 117,.roll 1,.pick 3,.over,.roll 1,
    .join 91,.roll 14,.pick 1,.over,.roll 1,.join 302,.roll 1,.pick 1,.roll 1,.join 328,.roll 2,
    .pick 2,.over,.roll 1,.join 329,.roll 2,.pick 1,.roll 2,.join 325,.roll 2,.pick 1,.roll 2,
    .over,.roll 1,.pick 1,.join 246,.roll 1,.pick 1,.roll 2,.join 298,.roll 1,.zip 220,.roll 39,
    .split 2 0,.roll 2,.pick 1,.roll 10,.over,.roll 1,.pick 1,.join 219,.roll 3,.flip 217,
    .zip 217,.roll 14,.split 2 1,.roll 2,.pick 1,.roll 16,.pick 1,.join 163,.roll 3,.flip 175,
    .zip 175,.roll 21,.split 2 2,.roll 2,.pick 1,.roll 10,.join 568,.roll 1,.zip 48,.roll 23,
    .split 2 3,.roll 2,.pick 1,.roll 8,.join 437,.roll 1,.flip 2,.zip 2,.roll 2,.split 2 2,
    .roll 2,.pick 1,.roll 9,.over,.roll 1,.pick 1,.join 144,.roll 3,.flip 149,.zip 149,.roll 2,
    .split 2 4,.roll 2,.pick 1,.roll 11,.pick 1,.join 87,.roll 3,.flip 101,.zip 101,.roll 27,
    .split 2 5,.roll 2,.pick 1,.roll 15,.join 543,.roll 1,.zip 4,.roll 5,.split 2 4,.roll 2,
    .pick 1,.roll 6,.join 3,.roll 1,.flip 33,.zip 33,.roll 6,.split 2 3,.roll 2,.pick 1,.roll 6,
    .over,.roll 1,.join 271,.roll 1,.flip 0,.zip 0,.roll 5,.split 2 0,.roll 2,.pick 1,.roll 9,
    .over,.roll 1,.pick 1,.join 355,.roll 3,.zip 247,.roll 8,.split 2 6,.roll 2,.pick 1,.roll 5,
    .over,.roll 1,.pick 1,.join 274,.roll 3,.flip 3,.zip 3,.roll 4,.split 2 3,.roll 2,.pick 1,
    .roll 8,.over,.roll 1,.join 433,.roll 1,.flip 0,.zip 0,.roll 7,.split 2 0,.roll 2,.pick 1,
    .roll 4,.over,.roll 1,.pick 1,.join 2,.roll 3,.flip 6,.zip 6,.roll 6,.split 2 2,.roll 2,
    .pick 1,.roll 4,.join 4,.roll 1,.flip 1,.zip 1,.roll 1,.split 2 1,.roll 2,.pick 1,.roll 4,
    .over,.roll 1,.join 514,.roll 11,.split 2 4,.roll 2,.pick 1,.roll 8,.over,.roll 1,.join 436,
    .roll 1,.flip 5,.zip 5,.roll 1,.split 2 5,.roll 2,.pick 1,.roll 2,.over,.roll 1,.pick 1,
    .join 0,.roll 1,.split 2 0,.roll 2,.pick 1,.roll 5,.over,.roll 1,.pick 1,.join 1,.roll 3,
    .zip 2,.roll 7,.split 2 1,.roll 2,.pick 1,.roll 6,.over,.roll 1,.pick 1,.join 4,.roll 1,
    .split 2 2,.roll 2,.pick 1,.roll 4,.over,.roll 1,.pick 1,.join 3,.roll 1,.split 2 3,.roll 2,
    .pick 1,.roll 2,.over,.roll 1,.join 5,.roll 1,.zip 0,.flip 2,.roll 5,.gather 2 2,.flip 3,
    .name 3 0] (by decide +kernel)

/-- Exercise 4.16(2): the surface is the sum of three projective planes. -/
theorem exercise_4_16_2 : Surface (MeshSpace secondMesh) ∧ IteratedSum ProjectivePlane 3 (MeshSpace secondMesh) := by
  obtain ⟨e⟩ := secondMesh_pasted
  obtain ⟨f⟩ := secondMesh_script
  have h := p078_l10 (n := 3) (by decide)
  exact ⟨Surface.pull (e.trans f) h.1,h.2.congr (e.trans f)⟩
abbrev SecondClosedList := exercise_4_16_2

/-- List (3) of Exercise 4.16, in the printed order. The letters `A, …, O` that occur
are numbered from zero in alphabetical order. -/
def thirdMesh : Mesh 34 15 :=
  ![
    {0,1,3},{0,1,4},{1,4,6},{4,5,6},{3,4,5},{1,3,5},{5,6,8},{1,6,8},{5,8,9},{8,9,13},{9,12,13},
    {10,12,13},{5,9,12},{5,11,12},{5,11,13},{10,11,13},{5,7,13},{7,13,14},{7,11,14},{10,11,14},
    {7,8,11},{8,11,12},{10,12,14},{8,12,14},{8,13,14},{1,2,8},{0,2,4},{2,4,8},{3,4,8},{3,7,8},
    {0,2,3},{2,3,7},{1,2,7},{1,5,7}]

def thirdMeshTriples : Fin 34 → Corners 15 :=
  ![
    (0,1,3),(0,1,4),(1,4,6),(4,5,6),(3,4,5),(1,3,5),(5,6,8),(1,6,8),(5,8,9),(8,9,13),(9,12,13),
    (10,12,13),(5,9,12),(5,11,12),(5,11,13),(10,11,13),(5,7,13),(7,13,14),(7,11,14),(10,11,14),
    (7,8,11),(8,11,12),(10,12,14),(8,12,14),(8,13,14),(1,2,8),(0,2,4),(2,4,8),(3,4,8),(3,7,8),
    (0,2,3),(2,3,7),(1,2,7),(1,5,7)]

def thirdMeshFans : Fin 15 → List (Fin 34) :=
  ![
    [0,1,26,30],[0,1,2,7,25,32,33,5],[25,27,26,30,31,32],[0,5,4,28,29,31,30],[1,2,3,4,28,27,26],
    [3,4,5,33,16,14,13,12,8,6],[2,3,6,7],[16,17,18,20,29,31,32,33],
    [6,7,25,27,28,29,20,21,23,24,9,8],[8,9,10,12],[11,15,19,22],[13,14,15,19,18,20,21],
    [10,11,22,23,21,13,12],[9,10,11,15,14,16,17,24],[17,18,19,22,23,24]]

lemma thirdMesh_pasted : Nonempty (MeshSpace thirdMesh ≃ₜ Pasted (triangles thirdMeshTriples)) :=
  mesh_triangles thirdMeshTriples thirdMesh thirdMeshFans (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma thirdMesh_script : Same (triangles thirdMeshTriples) [HandleWord 2] :=
  run_same [
    .roll 1,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 1,.pick 1,.roll 1,.join 19,.roll 1,
    .pick 1,.pick 1,.join 66,.roll 5,.pick 1,.roll 2,.over,.roll 1,.pick 1,.join 65,.roll 3,
    .pick 1,.roll 1,.over,.roll 1,.pick 1,.join 18,.roll 5,.pick 1,.roll 1,.over,.roll 1,.pick 1,
    .join 81,.roll 1,.pick 1,.roll 1,.join 21,.roll 1,.flip 98,.zip 98,.pick 1,.roll 1,.over,
    .roll 1,.pick 1,.join 83,.pick 1,.roll 1,.join 129,.roll 1,.pick 1,.pick 1,.join 148,.roll 9,
    .pick 2,.roll 1,.over,.roll 1,.pick 1,.join 84,.roll 1,.flip 147,.zip 147,.roll 1,.pick 1,
    .roll 2,.over,.roll 1,.pick 1,.join 193,.roll 9,.pick 1,.pick 1,.join 87,.roll 11,.pick 1,
    .roll 1,.over,.roll 1,.pick 1,.join 86,.roll 3,.pick 1,.pick 1,.join 163,.roll 9,.pick 1,
    .pick 1,.join 88,.roll 8,.pick 17,.roll 1,.over,.roll 1,.pick 1,.join 20,.roll 7,.pick 1,
    .roll 1,.over,.roll 1,.pick 1,.join 118,.roll 6,.pick 7,.roll 1,.join 133,.roll 12,.pick 1,
    .pick 1,.join 119,.roll 5,.pick 1,.roll 1,.over,.roll 1,.pick 1,.join 161,.roll 18,.pick 3,
    .roll 1,.join 162,.roll 3,.flip 164,.zip 164,.roll 4,.pick 3,.over,.roll 1,.join 134,.roll 2,
    .pick 2,.over,.roll 1,.join 132,.roll 2,.pick 1,.roll 2,.join 131,.roll 3,.pick 1,.over,
    .roll 1,.join 23,.roll 2,.pick 7,.roll 1,.join 17,.roll 3,.flip 22,.zip 22,.roll 4,.pick 1,
    .pick 1,.join 4,.roll 17,.pick 1,.over,.roll 1,.join 38,.roll 1,.pick 1,.roll 2,.join 68,
    .roll 1,.pick 1,.over,.roll 1,.join 53,.roll 1,.zip 113,.roll 7,.pick 1,.over,.roll 1,.join 3,
    .roll 3,.flip 2,.zip 2,.roll 17,.pick 1,.roll 2,.join 52,.roll 2,.split 2 0,.roll 2,.pick 1,
    .roll 5,.join 34,.roll 1,.zip 49,.roll 4,.split 2 1,.roll 2,.pick 1,.roll 4,.join 178,.roll 1,
    .flip 209,.zip 209,.roll 7,.split 2 2,.roll 2,.pick 1,.roll 3,.join 50,.roll 1,.flip 82,
    .zip 82,.roll 3,.split 2 3,.roll 2,.pick 1,.roll 3,.pick 1,.join 194,.roll 3,.zip 177,.roll 2,
    .split 2 4,.roll 2,.pick 1,.roll 4,.join 0,.roll 15,.split 2 0,.roll 2,.pick 1,.roll 12,
    .pick 1,.join 2,.roll 3,.zip 33,.roll 3,.split 2 2,.roll 2,.pick 1,.roll 3,.join 1,.roll 13,
    .split 2 1,.roll 2,.pick 1,.roll 10,.pick 1,.join 3,.roll 3,.zip 179,.roll 2,.split 2 3,
    .roll 2,.pick 1,.roll 2,.join 37,.roll 11,.split 2 5,.roll 2,.pick 1,.roll 2,.pick 1,.join 0,
    .roll 3,.flip 116,.zip 116,.roll 4,.split 2 0,.roll 2,.pick 1,.roll 3,.join 4,.roll 9,
    .split 2 4,.roll 2,.pick 1,.roll 7,.pick 1,.join 5,.roll 1,.split 2 5,.roll 2,.pick 1,.roll 6,
    .pick 1,.join 0,.roll 3,.flip 3,.zip 3,.flip 5,.assemble 4 5 0 0 0,.flip 2,.roll 4,
    .assemble 2 1 4 0 0,.name 4 0,.name 5 1,.name 5 3] (by decide +kernel)

/-- Exercise 4.16(3): the surface is the sum of two tori. -/
theorem exercise_4_16_3 : Surface (MeshSpace thirdMesh) ∧ IteratedSum Torus 2 (MeshSpace thirdMesh) := by
  obtain ⟨e⟩ := thirdMesh_pasted
  obtain ⟨f⟩ := thirdMesh_script
  have h := p076_l05_models (n := 2) (by decide)
  exact ⟨Surface.pull (e.trans f) h.1,h.2.congr (e.trans f)⟩
abbrev ThirdClosedList := exercise_4_16_3

end Kinsey.TopologyOfSurfaces.Chapter04.Words
