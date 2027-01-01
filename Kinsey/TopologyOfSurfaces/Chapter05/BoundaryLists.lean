import Kinsey.TopologyOfSurfaces.Chapter05.Caps
import Kinsey.TopologyOfSurfaces.Chapter05.Meshes

/-! Exercises 4.21 and 5.14, lists (1), (2) and (4): triangle lists with boundary. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words EdgeValues

def boundaryTriples₁ : Fin 9 → Corners 9 := ![
    (0,1,6),(1,6,7),(1,2,7),(2,3,7),(3,7,8),(3,4,8),(6,7,8),(0,6,8),(4,5,8)]

/-- The same list with a cone over its boundary circuit. -/
def cappedTriples₁ : Fin 16 → Corners 10 := ![
    (0,1,6),(1,6,7),(1,2,7),(2,3,7),(3,7,8),(3,4,8),(6,7,8),(0,6,8),(4,5,8),(0,1,9),(1,2,9),(2,
    3,9),(3,4,9),(4,5,9),(5,8,9),(0,8,9)]

private lemma spread₁ : Spread cappedTriples₁ 0
    ![
      0,0,1,2,6,4,1,0,14,0,9,10,11,14,15,9]
    ![
      1,-1,1,1,-1,1,1,1,1,-1,-1,-1,-1,-1,-1,1]
    ![
      (0,1),(1,6),(1,7),(2,7),(7,8),(3,8),(6,7),(0,6),(5,8),(0,1),(1,9),(2,9),(3,9),(5,9),(8,9),
      (0,9)] 4 := by
  constructor <;> decide +kernel

private lemma closed₁ : ClosedSurfaceIncidence fun i => corners (cappedTriples₁ i) := by
  refine closed_table _ ![
    0,0,2,3,5,8,0,1,4,9]
    ![
    [7,15,9],[1,2,10,9],[3,11,10],[4,5,12,11],[8,13,12],[13,14],[1,6,7],[2,3,4,6],[5,8,14,15,7,
    6],[10,11,12,13,14,15]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma fans₁ (i : Fin 1) : Fan (fun i => corners (cappedTriples₁ i)) (Fin.natAdd 9 i)
    ((![7] : Fin 1 → ℕ) i) ((![fun i => ([0,1,2,3,4,5,8].getD (i % 7) 0)] : Fin 1 → ℕ → Fin 10) i) := by
  fin_cases i; constructor <;> decide +kernel

private lemma pierced₁ : Pierced (MeshSpace punctured₁) ⟨false,0,1,by simp⟩ := by
  have chi : (meshEuler fun i => corners (cappedTriples₁ i)) = 2 := by decide +kernel
  exact capped (n := 9) (m' := 16) ⟨false,0,1,by simp⟩ punctured₁ cappedTriples₁ 0 (by decide +kernel) closed₁
    (linked_mesh _ 0 _ _ spread₁.reach (by decide +kernel)) (chi.trans (by decide))
    ⟨fun _ => rfl,fun _ => spread₁.directed (by decide +kernel)⟩ _ _ fans₁ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exercise 4.21(1): the sphere with one hole. -/
theorem exercise_4_21_1 : Holed (MeshSpace punctured₁) Chapter01.Globe 1 := by
  obtain ⟨e⟩ := sphere_named 1 _
  exact Holed.congr pierced₁ e
abbrev FirstBoundaryList := exercise_4_21_1

/-- Exercise 5.14(1): characteristic one, one boundary circuit, consistent directions. -/
theorem exercise_5_14_1 :
    (census punctured₁).chi = 1 ∧ Circuits punctured₁ [[0,1,2,3,4,5,8]] ∧ DirectedInside boundaryTriples₁ ∧
    (∀ a : Normal, a.holes = 1 → a.twisted = false → a.chi = (census punctured₁).chi → a = ⟨false,0,1,by simp⟩) ∧
    Pierced (MeshSpace punctured₁) ⟨false,0,1,by simp⟩ := by
  have c : (census punctured₁).chi = 1 := by decide +kernel
  refine ⟨c,by decide +kernel,⟨![
    1,-1,1,1,-1,1,1,1,1],by decide +kernel,by decide +kernel⟩,fun a h t x => ?_,pierced₁⟩
  exact (theorem_5_17_normal _ _).mpr ⟨h,t,x.trans (c.trans (by decide))⟩
abbrev FirstBoundaryListFromCounts := exercise_5_14_1

def boundaryTriples₂ : Fin 10 → Corners 10 := ![
    (0,3,7),(0,3,5),(0,5,6),(2,5,6),(2,5,8),(2,8,9),(1,8,9),(1,4,9),(1,4,7),(3,4,7)]

/-- The same list with a cone over its boundary circuit. -/
def cappedTriples₂ : Fin 20 → Corners 11 := ![
    (0,3,7),(0,3,5),(0,5,6),(2,5,6),(2,5,8),(2,8,9),(1,8,9),(1,4,9),(1,4,7),(3,4,7),(0,6,10),(2,
    6,10),(2,9,10),(4,9,10),(3,4,10),(3,5,10),(5,8,10),(1,8,10),(1,7,10),(0,7,10)]

private lemma spread₂ : Spread cappedTriples₂ 0
    ![
      0,0,1,2,16,4,7,8,9,0,19,10,13,14,9,1,15,18,19,0]
    ![
      1,-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,1,1,1,-1,1]
    ![
      (0,3),(0,3),(0,5),(5,6),(5,8),(2,8),(1,9),(1,4),(4,7),(3,7),(0,10),(6,10),(9,10),(4,10),
      (3,4),(3,5),(5,10),(1,10),(7,10),(0,7)] 5 := by
  constructor <;> decide +kernel

private lemma closed₂ : ClosedSurfaceIncidence fun i => corners (cappedTriples₂ i) := by
  refine closed_table _ ![
    0,6,3,0,7,1,2,0,4,5,10]
    ![
    [1,2,10,19],[7,8,18,17],[4,5,12,11],[1,15,14,9],[8,9,14,13],[2,3,4,16,15],[3,11,10],[9,8,18,
    19],[5,6,17,16],[6,7,13,12],[11,12,13,14,15,16,17,18,19]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma fans₂ (i : Fin 1) : Fan (fun i => corners (cappedTriples₂ i)) (Fin.natAdd 10 i)
    ((![10] : Fin 1 → ℕ) i) ((![fun i => ([0,6,2,9,4,3,5,8,1,7].getD (i % 10) 0)] : Fin 1 → ℕ → Fin 11) i) := by
  fin_cases i; constructor <;> decide +kernel

private lemma pierced₂ : Pierced (MeshSpace punctured₂) ⟨true,1,1,by simp⟩ := by
  have chi : (meshEuler fun i => corners (cappedTriples₂ i)) = 1 := by decide +kernel
  exact capped (n := 10) (m' := 20) ⟨true,1,1,by simp⟩ punctured₂ cappedTriples₂ 0 (by decide +kernel) closed₂
    (linked_mesh _ 0 _ _ spread₂.reach (by decide +kernel)) (chi.trans (by decide))
    ⟨fun d => absurd d (spread₂.undirected (a := 8) (b := 9) (by decide +kernel)),by simp⟩ _ _ fans₂ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exercise 4.21(2): the projective plane with one hole. -/
theorem exercise_4_21_2 : Holed (MeshSpace punctured₂) ProjectivePlane 1 := by
  obtain ⟨e⟩ := plane_named 1 _
  exact Holed.congr pierced₂ e
abbrev SecondBoundaryList := exercise_4_21_2

/-- Exercise 5.14(2): characteristic zero, one boundary circuit, no consistent directions. -/
theorem exercise_5_14_2 :
    (census punctured₂).chi = 0 ∧ Circuits punctured₂ [[0,6,2,9,4,3,5,8,1,7]] ∧ ¬ DirectedInside boundaryTriples₂ ∧
    (∀ a : Normal, a.holes = 1 → a.twisted = true → a.chi = (census punctured₂).chi → a = ⟨true,1,1,by simp⟩) ∧
    Pierced (MeshSpace punctured₂) ⟨true,1,1,by simp⟩ := by
  have c : (census punctured₂).chi = 0 := by decide +kernel
  refine ⟨c,by decide +kernel,chain_undirected (r := 10) (fun i => [0,1,2,3,4,5,6,7,8,9,0].getD i 0) (fun i => [(0,3),(0,5),(5,6),(2,5),(2,8),(8,9),(1,9),(1,4),(4,7),(3,7)].getD i (0,0)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),fun a h t x => ?_,pierced₂⟩
  exact (theorem_5_17_normal _ _).mpr ⟨h,t,x.trans (c.trans (by decide))⟩
abbrev SecondBoundaryListFromCounts := exercise_5_14_2

def boundaryTriples₄ : Fin 15 → Corners 10 := ![
    (2,3,7),(1,2,7),(1,6,7),(5,6,9),(2,4,9),(1,2,9),(1,8,9),(0,1,8),(0,5,8),(5,7,8),(4,5,7),(2,
    3,4),(4,5,9),(3,4,7),(1,5,6)]

/-- The same list with a cone over each of its two boundary circuits. -/
def cappedTriples₄ : Fin 22 → Corners 12 := ![
    (2,3,7),(1,2,7),(1,6,7),(5,6,9),(2,4,9),(1,2,9),(1,8,9),(0,1,8),(0,5,8),(5,7,8),(4,5,7),(2,
    3,4),(4,5,9),(3,4,7),(1,5,6),(0,1,10),(1,5,10),(0,5,10),(6,7,11),(7,8,11),(8,9,11),(6,9,11)]

private lemma spread₄ : Spread cappedTriples₄ 0
    ![
      0,0,1,12,11,1,5,6,9,10,13,0,4,0,2,7,14,8,2,9,6,18]
    ![
      1,1,-1,-1,-1,-1,1,-1,-1,-1,1,-1,-1,1,-1,1,1,1,1,1,-1,-1]
    ![
      (2,3),(2,7),(1,7),(5,9),(2,4),(1,2),(1,9),(1,8),(5,8),(5,7),(4,7),(2,3),(4,9),(3,7),(1,6),
      (0,1),(1,5),(0,5),(6,7),(7,8),(8,9),(6,11)] 5 := by
  constructor <;> decide +kernel

private lemma closed₄ : ClosedSurfaceIncidence fun i => corners (cappedTriples₄ i) := by
  refine closed_table _ ![
    7,1,0,0,4,3,2,0,6,3,15,18]
    ![
    [8,17,15],[2,14,16,15,7,6,5],[1,5,4,11],[11,13],[11,13,10,12],[12,10,9,8,17,16,14],[14,3,21,
    18],[1,2,18,19,9,10,13],[7,8,9,19,20],[12,4,5,6,20,21],[16,17],[19,20,21]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma fans₄ (i : Fin 2) : Fan (fun i => corners (cappedTriples₄ i)) (Fin.natAdd 10 i)
    ((![3,4] : Fin 2 → ℕ) i) ((![fun i => ([0,1,5].getD (i % 3) 0),fun i => ([6,7,8,9].getD (i % 4) 0)] : Fin 2 → ℕ → Fin 12) i) := by
  fin_cases i <;> constructor <;> decide +kernel

private lemma pierced₄ : Pierced (MeshSpace punctured₄) ⟨true,1,2,by simp⟩ := by
  have chi : (meshEuler fun i => corners (cappedTriples₄ i)) = 1 := by decide +kernel
  exact capped (n := 10) (m' := 22) ⟨true,1,2,by simp⟩ punctured₄ cappedTriples₄ 0 (by decide +kernel) closed₄
    (linked_mesh _ 0 _ _ spread₄.reach (by decide +kernel)) (chi.trans (by decide))
    ⟨fun d => absurd d (spread₄.undirected (a := 5) (b := 6) (by decide +kernel)),by simp⟩ _ _ fans₄ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exercise 4.21(4): the projective plane with two holes. -/
theorem exercise_4_21_4 : Holed (MeshSpace punctured₄) ProjectivePlane 2 := by
  obtain ⟨e⟩ := plane_named 2 _
  exact Holed.congr pierced₄ e
abbrev FourthBoundaryList := exercise_4_21_4

/-- Exercise 5.14(4): characteristic -1, two boundary circuits, no consistent directions. -/
theorem exercise_5_14_4 :
    (census punctured₄).chi = -1 ∧ Circuits punctured₄ [[0,1,5],[6,7,8,9]] ∧ ¬ DirectedInside boundaryTriples₄ ∧
    (∀ a : Normal, a.holes = 2 → a.twisted = true → a.chi = (census punctured₄).chi → a = ⟨true,1,2,by simp⟩) ∧
    Pierced (MeshSpace punctured₄) ⟨true,1,2,by simp⟩ := by
  have c : (census punctured₄).chi = -1 := by decide +kernel
  refine ⟨c,by decide +kernel,chain_undirected (r := 7) (fun i => [1,5,4,12,3,14,2,1].getD i 0) (fun i => [(1,2),(2,9),(4,9),(5,9),(5,6),(1,6),(1,7)].getD i (0,0)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),fun a h t x => ?_,pierced₄⟩
  exact (theorem_5_17_normal _ _).mpr ⟨h,t,x.trans (c.trans (by decide))⟩
abbrev FourthBoundaryListFromCounts := exercise_5_14_4

end Kinsey.TopologyOfSurfaces.Chapter05
