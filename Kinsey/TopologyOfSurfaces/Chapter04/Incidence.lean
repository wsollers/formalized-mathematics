import Kinsey.TopologyOfSurfaces.Chapter04.Triangles
import Mathlib.Data.Fin.VecNotation

namespace Kinsey.TopologyOfSurfaces.Chapter04

abbrev Mesh (m n : ℕ) := Fin m → Finset (Fin n)
variable {m n : ℕ}

def edgeCount (L : Mesh m n) (x y : Fin n) :=
  (Finset.univ.filter fun i => x ∈ L i ∧ y ∈ L i).card

lemma mem_edgeStar_pair (L : Mesh m n) (x y : Fin n) (j : Fin m) :
    j ∈ edgeStar L {x,y} ↔ x ∈ L j ∧ y ∈ L j := by
  change ({x,y} : Finset _) ⊆ L j ↔ _
  rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]

lemma degree_two {L : Mesh m n} (h : ClosedSurfaceIncidence L)
    {x y : Fin n} (hne : x ≠ y) {i : Fin m} (hx : x ∈ L i) (hy : y ∈ L i) :
    edgeCount L x y = 2 := by
  have hi := (mem_edgeStar_pair L x y i).mpr ⟨hx,hy⟩
  obtain ⟨a,b,hab,he⟩ := h.2.2.1 {x,y} (by simp [hne]) ⟨i,hi⟩
  apply Finset.card_eq_two.mpr
  refine ⟨a,b,hab,?_⟩
  ext j
  have := Set.ext_iff.mp he j
  simpa [mem_edgeStar_pair] using this

private def linkCheck (L : Mesh m n) : List (Fin m) → Bool
  | [] | [_] => true
  | a :: b :: t => decide ((L a ∩ L b).card = 2) && linkCheck L (b :: t)

private lemma link_ok (L : Mesh m n) (l : List (Fin m)) (h : linkCheck L l = true) :
    l.IsChain (adjacent L) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b t =>
      rw [linkCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

/-- A certificate supplies the entire cyclic fan at each vertex, not
just parity of the edge counts. Triangles in the lists start at zero. -/
private theorem certify (L : Mesh m n) (a : Fin n → Fin m) (rest : Fin n → List (Fin m))
    (three : ∀ i, (L i).card = 3)
    (uniq : ∀ i j, L i = L j → i = j)
    (edges : ∀ x y, x ≠ y → edgeCount L x y = 0 ∨ edgeCount L x y = 2)
    (fans : ∀ v, (a v :: rest v).Nodup ∧
      (∀ j, j ∈ a v :: rest v ↔ v ∈ L j) ∧
      linkCheck L (a v :: (rest v ++ [a v])) = true) :
    ClosedSurfaceIncidence L := by
  refine ⟨three,fun {i j} => uniq i j,?_,fun v _ =>
    ⟨a v,rest v,(fans v).1,(fans v).2.1,link_ok _ _ (fans v).2.2⟩⟩
  rintro e he ⟨i,hi⟩
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  let F := Finset.univ.filter fun j => x ∈ L j ∧ y ∈ L j
  have mem (j : Fin m) : j ∈ edgeStar L {x,y} ↔ j ∈ F := by simp [mem_edgeStar_pair,F]
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨i,(mem i).mp hi⟩
  have card : F.card = 2 := (edges x y hxy).resolve_left pos.ne'
  obtain ⟨p,q,hpq,hF⟩ := Finset.card_eq_two.mp card
  refine ⟨p,q,hpq,?_⟩
  ext j
  rw [mem,hF]
  simp

def mesh₁ : Mesh 6 5 :=
  ![{0,1,3},{1,2,3},{0,2,3},{0,1,4},{1,2,4},{0,2,4}]

theorem exercise_4_12_1 : ClosedSurfaceIncidence mesh₁ := by
  apply certify mesh₁ ![0,0,1,0,3] ![[2,5,3],[1,4,3],[2,5,4],[1,2],[4,5]] <;> decide
abbrev BipyramidPasses := exercise_4_12_1

def mesh₂ : Mesh 8 6 :=
  ![{0,1,4},{1,2,4},{2,3,4},{0,1,5},{1,2,5},{0,3,5},{0,4,5},{0,3,4}]

theorem exercise_4_12_2 : ¬ ClosedSurfaceIncidence mesh₂ := by
  intro h
  have e := degree_two h (x := 0) (y := 4) (i := 0) (by decide) (by decide) (by decide)
  exact (by decide : edgeCount mesh₂ 0 4 ≠ 2) e
abbrev TripleEdgeInSecondMesh := exercise_4_12_2

def mesh₃ : Mesh 10 6 :=
  ![{0,1,2},{1,2,3},{2,3,4},{0,3,4},{0,1,4},{2,4,5},{1,4,5},{1,3,5},{0,3,5},{0,2,5}]

theorem exercise_4_12_3 : ClosedSurfaceIncidence mesh₃ := by
  apply certify mesh₃ ![0,0,0,1,2,5]
    ![[4,3,8,9],[1,7,6,4],[1,2,5,9],[2,3,8,7],[3,4,6,5],[6,7,8,9]] <;> decide
abbrev SixVertexFansPass := exercise_4_12_3

def mesh₄ : Mesh 8 8 :=
  ![{0,1,3},{4,5,6},{1,2,3},{4,6,7},{0,1,2},{4,5,7},{0,2,3},{5,6,7}]

theorem exercise_4_12_4 : ClosedSurfaceIncidence mesh₄ ∧
    ∀ i j, adjacent mesh₄ i j → i.val % 2 = j.val % 2 := by
  constructor
  · apply certify mesh₄ ![0,0,2,0,1,1,1,3]
      ![[4,6],[2,4],[4,6],[2,6],[3,5],[5,7],[3,7],[5,7]] <;> decide
  · unfold adjacent; decide
abbrev TwoDisjointTetrahedralShellsPass := exercise_4_12_4

def mesh₅ : Mesh 18 9 :=
  ![{0,1,3},{1,3,4},{0,2,3},{2,3,5},{1,2,5},{1,4,5},{0,1,6},{1,6,7},
    {2,7,8},{0,2,8},{1,2,7},{0,6,8},{4,6,7},{4,5,7},{5,7,8},{3,5,8},{3,6,8},{3,4,6}]

theorem exercise_4_12_5 : ClosedSurfaceIncidence mesh₅ := by
  apply certify mesh₅ ![0,0,2,0,1,3,6,7,8]
    ![[2,9,11,6],[1,5,4,10,7,6],[3,4,10,8,9],[1,17,16,15,3,2],[5,13,12,17],
      [4,5,13,14,15],[7,12,17,16,11],[10,8,14,13,12],[9,11,16,15,14]] <;> decide
abbrev NineVertexFansPass := exercise_4_12_5

def mesh₆ : Mesh 20 11 :=
  ![{0,1,4},{0,4,5},{0,1,5},{1,2,6},{1,4,6},{2,3,6},{2,6,9},{4,6,7},
    {6,7,9},{7,9,10},{7,8,10},{3,8,10},{2,3,8},{0,3,9},{0,9,10},{0,3,10},
    {1,2,8},{1,5,8},{5,7,8},{4,5,7}]

theorem exercise_4_12_6 : ¬ ClosedSurfaceIncidence mesh₆ := by
  intro h
  have e := degree_two h (x := 2) (y := 6) (i := 3) (by decide) (by decide) (by decide)
  exact (by decide : edgeCount mesh₆ 2 6 ≠ 2) e
abbrev TripleEdgeInSixthMesh := exercise_4_12_6

end Kinsey.TopologyOfSurfaces.Chapter04
