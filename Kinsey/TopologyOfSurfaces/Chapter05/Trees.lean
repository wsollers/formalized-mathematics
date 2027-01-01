import Kinsey.TopologyOfSurfaces.Chapter05.Graphs
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Drawing Finset

lemma tree_by_size {G : Drawing} {s : Finset (Fin G.strokes)}
    (h : Spans (ports G) s) (eq : s.card + 1 = G.vertices) : SpanningTree G s := by
  refine ⟨h,fun e he hr => ?_⟩
  have a := (spans_count _ (redundant_erase _ h hr)).1
  rw [Fintype.card_fin] at a
  have b := card_erase_add_one he
  omega

lemma whole_tree {G : Drawing} (h : Graph G) (eq : G.strokes + 1 = G.vertices) : Tree G :=
  ⟨h,(tree_by_size ((p097_l24_connected G).mp h) (by simpa using eq)).2⟩

/-- Entry `i` names the earlier vertex receiving the new leaf `i+1`. -/
def GoodParents (l : List ℕ) := ∀ i : Fin l.length, l[i.val] ≤ i.val

def rooted (l : List ℕ) (h : GoodParents l) : Drawing :=
  ofPairs (v := l.length + 1) (fun i : Fin l.length =>
    (⟨l[i.val],Nat.lt_succ_of_le ((h i).trans i.isLt.le)⟩,i.succ))

theorem p098_l22 (l : List ℕ) (h : GoodParents l) : Tree (rooted l h) := by
  refine whole_tree ?_ rfl
  apply (p097_l24_connected _).mpr
  refine ⟨⟨(0 : Fin (l.length+1))⟩,fun x y p hp => ?_⟩
  have go (a : ℕ) (ha : a < l.length+1) : p ⟨a,ha⟩ = p (0 : Fin (l.length+1)) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      cases a with
      | zero => rfl
      | succ n =>
        let i : Fin l.length := ⟨n,by omega⟩
        have lt : l[i.val] < n+1 := Nat.lt_succ_of_le (h i)
        exact (hp i (mem_univ _)).symm.trans (ih _ lt (lt_trans lt ha))
  exact (go x.val x.isLt).trans (go y.val y.isLt).symm
abbrev SuccessiveLeavesMakeTree := p098_l22

def catalogue : List (List (List ℕ)) :=
  [[[]],[[0]],[[0,1]],
   [[0,1,2],[0,0,0]],
   [[0,1,2,3],[0,0,0,0],[0,0,0,1]],
   [[0,1,2,3,4],[0,0,0,0,0],[0,0,0,0,1],[0,0,0,1,4],[0,0,0,1,2],[0,0,0,1,1]],
   [[0,1,2,3,4,5],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,5],[0,0,0,0,1,2],
    [0,0,0,0,1,1],[0,0,0,1,4,5],[0,0,0,1,4,2],[0,0,0,1,2,3],[0,0,0,1,4,4],[0,0,0,1,1,2]],
   [[0,1,2,3,4,5,6],[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],
    [0,0,0,0,0,1,6],[0,0,0,0,0,1,2],[0,0,0,0,0,1,1],
    [0,0,0,0,1,5,6],[0,0,0,0,1,5,2],[0,0,0,0,1,2,3],
    [0,0,0,0,1,5,5],[0,0,0,0,1,1,5],[0,0,0,0,1,1,2],[0,0,0,0,1,1,1],
    [0,0,0,1,4,5,6],[0,0,0,1,4,5,2],[0,0,0,1,4,2,6],[0,0,0,1,4,2,3],
    [0,0,0,1,4,5,5],[0,0,0,1,4,4,2],[0,0,0,1,1,2,6],[0,0,0,1,1,2,3],
    [0,0,0,1,1,2,4],[0,0,0,1,1,2,2]]]

theorem exercise_5_2_drawings :
    catalogue.map List.length = [1,1,1,2,3,6,11,23] ∧
    ∀ i : Fin catalogue.length, ∀ l ∈ catalogue[i.val],
      ∃ h : GoodParents l, (rooted l h).vertices = i.val + 1 ∧ Tree (rooted l h) := by
  have ok : ∀ i : Fin catalogue.length, ∀ l ∈ catalogue[i.val],
      (∀ j : Fin l.length, l[j.val] ≤ j.val) ∧ l.length = i.val := by decide
  exact ⟨by decide,fun i l hl => ⟨(ok i l hl).1,congrArg Nat.succ (ok i l hl).2,
    p098_l22 _ _⟩⟩
abbrev TreesThroughEightVertices := exercise_5_2_drawings

-- v = 9 and e = 8: changed because of Errata Kinsey-034.
theorem figure_5_2_a :
    ∃ G : Drawing, Tree G ∧ G.vertices = 9 ∧ G.strokes = 8 ∧
      ∃ v, G.degree v = 8 := by
  let l := [0,0,0,0,0,0,0,0]
  let h : GoodParents l := by unfold GoodParents; decide
  exact ⟨rooted l h,p098_l22 _ _,rfl,rfl,(0 : Fin 9),by decide⟩
abbrev EightSpokeStar := figure_5_2_a

theorem figure_5_2_d :
    ∃ G : Drawing, Tree G ∧ G.vertices = 12 ∧ G.strokes = 11 ∧
      G.count 4 = 2 ∧ G.count 3 = 2 ∧ G.count 1 = 8 := by
  let l := [0,0,0,0,1,1,1,2,2,3,3]
  let h : GoodParents l := by unfold GoodParents; decide
  exact ⟨rooted l h,p098_l22 _ _,rfl,rfl,by decide⟩
abbrev TwelveVertexTree := figure_5_2_d

theorem p100_l06 :
    ∃ G H : Drawing, Tree G ∧ Tree H ∧ GraphEuler G = GraphEuler H ∧
      ¬ Nonempty (G.Point ≃ₜ H.Point) := by
  have a := p098_l22 [0,1,2] (by unfold GoodParents; decide)
  have b := p098_l22 [0,0,0] (by unfold GoodParents; decide)
  refine ⟨_,_,a,b,(theorem_5_5 _ a).trans (theorem_5_5 _ b).symm,?_⟩
  rintro ⟨e⟩
  exact (by decide : (rooted [0,1,2] (by unfold GoodParents; decide)).profile ≠
    (rooted [0,0,0] (by unfold GoodParents; decide)).profile) (profile_eq e)
abbrev EqualEulerDifferentTrees := p100_l06

abbrev definition_5_8 (n : ℕ) : SimpleGraph (Fin n) := ⊤
abbrev CompleteGraph := definition_5_8

theorem exercise_5_4_2 (n : ℕ) : (CompleteGraph n).edgeFinset.card = n * (n-1) / 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,Nat.choose_two_right]
abbrev CompleteGraphEdgeCount := exercise_5_4_2

def completeSegments (n : ℕ) := (univ : Finset (Fin n)).powersetCard 2

theorem exercise_5_4_1 :
    (completeSegments 2).card = 1 ∧ (completeSegments 5).card = 10 ∧
    (completeSegments 6).card = 15 ∧
    ∀ n (x y : Fin n), ({x,y} : Finset _) ∈ completeSegments n ↔ x ≠ y := by
  refine ⟨by decide,by decide,by decide,fun n x y => ?_⟩
  by_cases h : x = y <;> simp [completeSegments,h]
abbrev CompleteChordDrawings := exercise_5_4_1

theorem figure_5_12 : completeSegments 3 = {{0,1},{1,2},{0,2}} := by decide
abbrev TriangleIsComplete := figure_5_12

theorem figure_5_13 :
    completeSegments 4 = {{0,1},{1,2},{2,3},{3,0},{0,2},{1,3}} := by decide
abbrev SquareWithBothDiagonals := figure_5_13

theorem figure_5_10 :
    GraphEuler Outline.arc.graph = 1 ∧ GraphEuler (rooted [0,1] (by
      unfold GoodParents; decide)) = 1 := by decide
abbrev ArcBeforeAndAfterBisection := figure_5_10

end Kinsey.TopologyOfSurfaces.Chapter05
