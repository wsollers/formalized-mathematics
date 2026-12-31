import Kinsey.TopologyOfSurfaces.Chapter05.Triangulations
import Kinsey.TopologyOfSurfaces.Chapter05.Moves
import Kinsey.TopologyOfSurfaces.Chapter04.Chords
import Kinsey.TopologyOfSurfaces.Chapter04.RadialMeshes

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Finset

def tetra : Mesh 4 4 := tetraFaces

def cyclicSeven : Mesh 14 7 :=
  ![{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,0},{5,6,1},{6,0,2},
    {0,2,3},{1,3,4},{2,4,5},{3,5,6},{4,6,0},{5,0,1},{6,1,2}]

def twistedEight : Mesh 16 8 :=
  ![{1,0,3},{1,2,3},{2,3,4},{2,0,4},{0,3,5},{3,5,6},{3,4,6},{4,6,7},
    {4,0,7},{0,7,5},{5,6,1},{6,1,0},{6,7,2},{6,0,2},{7,5,2},{5,2,1}]

variable {m n : ℕ}

private def links (L : Mesh m n) : List (Fin m) → Bool
  | [] | [_] => true
  | i :: j :: t => decide ((L i ∩ L j).card = 2) && links L (j :: t)

private lemma links_ok (L : Mesh m n) (l : List (Fin m)) (h : links L l = true) :
    l.IsChain (adjacent L) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    cases l with
    | nil => exact .singleton _
    | cons j t =>
      rw [links,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

private lemma checkMesh (L : Mesh m n) (a : Fin n → Fin m) (rest : Fin n → List (Fin m))
    (h : ∀ i, (L i).card = 3) (hi : ∀ i j, L i = L j → i = j)
    (he : ∀ x y, x ≠ y → edgeCount L x y = 0 ∨ edgeCount L x y = 2)
    (hv : ∀ v, (a v :: rest v).Nodup ∧ (∀ j, j ∈ a v :: rest v ↔ v ∈ L j) ∧
      links L (a v :: (rest v ++ [a v])) = true) : ClosedSurfaceIncidence L := by
  refine ⟨h,fun {i j} => hi i j,?_,fun v _ =>
    ⟨a v,rest v,(hv v).1,(hv v).2.1,links_ok _ _ (hv v).2.2⟩⟩
  rintro e hn ⟨i,hi⟩
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hn
  have hmem (j) : j ∈ edgeStar L {x,y} ↔
      j ∈ univ.filter (fun t => x ∈ L t ∧ y ∈ L t) := by simp [mem_edgeStar_pair]
  have pos : 0 < edgeCount L x y := card_pos.mpr ⟨i,(hmem i).mp hi⟩
  obtain ⟨p,q,hpq,ht⟩ := card_eq_two.mp ((he x y hxy).resolve_left pos.ne')
  refine ⟨p,q,hpq,?_⟩
  ext j
  rw [hmem,ht]
  simp

theorem exercise_5_15_3_incidence :
    ClosedSurfaceIncidence tetra ∧ ClosedSurfaceIncidence mesh₃ ∧
    ClosedSurfaceIncidence cyclicSeven := by
  refine ⟨?_,exercise_4_12_3,?_⟩
  · apply checkMesh tetra ![0,0,0,1] ![[1,2],[1,3],[2,3],[2,3]] <;>
      decide
  · apply checkMesh cyclicSeven ![0,1,2,3,4,5,6]
      ![[7,6,11,4,12],[8,0,12,5,13],[9,1,13,6,7],[10,2,7,0,8],
        [11,3,8,1,9],[12,4,9,2,10],[13,5,10,3,11]] <;> decide
abbrev ClosedIncidenceAtTheThreeBounds := exercise_5_15_3_incidence

theorem exercise_5_16_incidence : ClosedSurfaceIncidence twistedEight := by
  apply checkMesh twistedEight ![0,0,1,0,2,4,5,7]
    ![[4,9,8,3,13,11],[1,15,10,11],[2,3,13,12,14,15],[1,2,6,5,4],
      [3,8,7,6],[9,14,15,10,5],[6,7,12,13,11,10],[8,9,14,12]] <;>
    decide
abbrev EightVertexClosedIncidence := exercise_5_16_incidence

def census (L : Mesh m n) : Census := ⟨(used L).card,(sides L).card,m⟩

theorem exercise_5_15_2_examples :
    census tetra = ⟨4,6,4⟩ ∧ census mesh₃ = ⟨6,15,10⟩ ∧
    census cyclicSeven = ⟨7,21,14⟩ ∧ census twistedEight = ⟨8,24,16⟩ := by decide
abbrev ThreeSharpVectorsAndEightVertexExample := exercise_5_15_2_examples

theorem exercise_5_14_counts :
    census punctured₁ = ⟨9,17,9⟩ ∧ census punctured₂ = ⟨10,20,10⟩ ∧
    census punctured₄ = ⟨10,26,15⟩ := by decide
abbrev BoundaryMeshCounts := exercise_5_14_counts

end Kinsey.TopologyOfSurfaces.Chapter05
