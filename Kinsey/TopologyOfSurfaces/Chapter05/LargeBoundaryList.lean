import Kinsey.TopologyOfSurfaces.Chapter05.Caps
import Kinsey.TopologyOfSurfaces.Chapter05.Meshes

/-! Exercises 4.21 and 5.14, list (3): thirty-eight triangles with two boundary circuits. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words EdgeValues

/-- List (3) of Exercise 4.21, in the printed order, with the letters numbered
alphabetically from zero. -/
def punctured₃ : Mesh 38 20 := ![
    {0,4,15},{0,2,15},{2,14,15},{6,14,15},{4,6,15},{1,4,19},{4,8,19},{6,8,12},{1,12,13},{2,12,
    13},{2,12,14},{6,12,14},{3,5,16},{5,16,17},{6,16,17},{4,16,18},{3,16,18},{0,2,9},{0,3,9},{3,
    9,10},{7,9,10},{2,7,9},{4,11,18},{3,11,18},{8,10,11},{4,8,11},{3,10,11},{7,8,10},{2,5,7},{2,
    5,13},{1,5,13},{0,1,4},{1,12,19},{8,12,19},{6,7,17},{5,7,17},{1,3,5},{4,6,16}]

def boundaryTriples₃ : Fin 38 → Corners 20 := ![
    (0,4,15),(0,2,15),(2,14,15),(6,14,15),(4,6,15),(1,4,19),(4,8,19),(6,8,12),(1,12,13),(2,12,
    13),(2,12,14),(6,12,14),(3,5,16),(5,16,17),(6,16,17),(4,16,18),(3,16,18),(0,2,9),(0,3,9),(3,
    9,10),(7,9,10),(2,7,9),(4,11,18),(3,11,18),(8,10,11),(4,8,11),(3,10,11),(7,8,10),(2,5,7),(2,
    5,13),(1,5,13),(0,1,4),(1,12,19),(8,12,19),(6,7,17),(5,7,17),(1,3,5),(4,6,16)]

/-- The same list with a cone over each of its two boundary circuits. -/
def cappedTriples₃ : Fin 44 → Corners 22 := ![
    (0,4,15),(0,2,15),(2,14,15),(6,14,15),(4,6,15),(1,4,19),(4,8,19),(6,8,12),(1,12,13),(2,12,
    13),(2,12,14),(6,12,14),(3,5,16),(5,16,17),(6,16,17),(4,16,18),(3,16,18),(0,2,9),(0,3,9),(3,
    9,10),(7,9,10),(2,7,9),(4,11,18),(3,11,18),(8,10,11),(4,8,11),(3,10,11),(7,8,10),(2,5,7),(2,
    5,13),(1,5,13),(0,1,4),(1,12,19),(8,12,19),(6,7,17),(5,7,17),(1,3,5),(4,6,16),(0,1,20),(1,3,
    20),(0,3,20),(6,7,21),(7,8,21),(6,8,21)]

private lemma spread₃ : Spread cappedTriples₃ 0
    ![
      0,0,1,4,0,31,5,11,32,10,2,3,36,14,37,37,15,1,17,18,21,17,15,16,25,6,19,20,21,28,36,0,5,6,
      14,13,39,4,31,38,38,34,41,7]
    ![
      1,-1,-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1,1,1,1,1,-1,1,1,1,-1,-1,1,1,
      -1,-1,-1,1,1,1,-1]
    ![
      (0,4),(0,15),(2,15),(6,15),(4,15),(1,4),(4,19),(6,12),(1,12),(2,12),(2,14),(6,14),(3,5),
      (16,17),(6,16),(4,16),(16,18),(0,2),(0,9),(3,9),(7,9),(2,9),(4,18),(3,18),(8,11),(4,8),(3,
      10),(7,10),(2,7),(2,5),(1,5),(0,4),(1,19),(8,19),(6,17),(5,17),(1,3),(4,6),(0,1),(1,20),
      (0,20),(6,7),(7,21),(6,8)] 6 := by
  constructor <;> decide +kernel

private lemma closed₃ : ClosedSurfaceIncidence fun i => corners (cappedTriples₃ i) := by
  refine closed_table _ ![
    0,5,1,12,0,12,3,20,6,17,19,22,7,8,2,0,12,13,15,5,38,41]
    ![
    [1,17,18,40,38,31],[31,38,39,36,30,8,32],[2,10,9,29,28,21,17],[16,23,26,19,18,40,39,36],[4,
    37,15,22,25,6,5,31],[13,35,28,29,30,36],[4,37,14,34,41,43,7,11],[21,28,35,34,41,42,27],[25,
    24,27,42,43,7,33],[18,19,20,21],[20,27,24,26],[23,26,24,25],[11,10,9,8,32,33],[9,29,30],[3,
    11,10],[1,2,3,4],[13,14,37,15,16],[14,34,35],[16,23,22],[6,33,32],[39,40],[42,43]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma fans₃ (i : Fin 2) : Fan (fun i => corners (cappedTriples₃ i)) (Fin.natAdd 20 i)
    ((![3,3] : Fin 2 → ℕ) i) ((![fun i => ([0,1,3].getD (i % 3) 0),fun i => ([6,7,8].getD (i % 3) 0)] : Fin 2 → ℕ → Fin 22) i) := by
  fin_cases i <;> constructor <;> decide +kernel

private lemma pierced₃ : Pierced (MeshSpace punctured₃) ⟨true,2,2,by simp⟩ := by
  have chi : (meshEuler fun i => corners (cappedTriples₃ i)) = 0 := by decide +kernel
  exact capped (n := 20) (m' := 44) ⟨true,2,2,by simp⟩ punctured₃ cappedTriples₃ 0 (by decide +kernel) closed₃
    (linked_mesh _ 0 _ _ spread₃.reach (by decide +kernel)) (chi.trans (by decide))
    ⟨fun d => absurd d (spread₃.undirected (a := 5) (b := 16) (by decide +kernel)),by simp⟩ _ _ fans₃ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exercise 4.21(3): the Klein bottle with two holes. -/
theorem exercise_4_21_3 : Holed (MeshSpace punctured₃) KleinBottle 2 := by
  obtain ⟨e⟩ := klein_named 2 _
  exact Holed.congr pierced₃ e
abbrev ThirdBoundaryList := exercise_4_21_3

/-- Exercise 5.14(3): characteristic -2, two boundary circuits, no consistent directions. -/
theorem exercise_5_14_3 :
    (census punctured₃).chi = -2 ∧ Circuits punctured₃ [[0,1,3],[6,7,8]] ∧ ¬ DirectedInside boundaryTriples₃ ∧
    (∀ a : Normal, a.holes = 2 → a.twisted = true → a.chi = (census punctured₃).chi → a = ⟨true,2,2,by simp⟩) ∧
    Pierced (MeshSpace punctured₃) ⟨true,2,2,by simp⟩ := by
  have c : (census punctured₃).chi = -2 := by decide +kernel
  refine ⟨c,by decide +kernel,chain_undirected (r := 10) (fun i => [0,4,37,14,13,35,28,21,17,1,0].getD i 0) (fun i => [(4,15),(4,6),(6,16),(16,17),(5,17),(5,7),(2,7),(2,9),(0,2),(0,15)].getD i (0,0)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),fun a h t x => ?_,pierced₃⟩
  exact (theorem_5_17_normal _ _).mpr ⟨h,t,x.trans (c.trans (by decide))⟩
abbrev ThirdBoundaryListFromCounts := exercise_5_14_3

end Kinsey.TopologyOfSurfaces.Chapter05
