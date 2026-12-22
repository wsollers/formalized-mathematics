import Kinsey.TopologyOfSurfaces.Chapter05.Trees
import Kinsey.TopologyOfSurfaces.Chapter05.Valence
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Drawing Finset
open scoped symmDiff

private lemma connect (G : Drawing) (s : Finset (Fin G.strokes)) (v : Fin G.vertices)
    (h : ∀ p : Fin G.vertices → Prop, ConstantOnEdges (ports G) s p → ∀ w, p w = p v) :
    Spans (ports G) s :=
  ⟨⟨v⟩,fun x y p hp => (h p hp x).trans (h p hp y).symm⟩

def diamond : Drawing :=
  ofPairs (v := 7) ![(0,1),(0,3),(1,2),(0,4),(2,5),(2,6),(2,3)]

def chain : Drawing :=
  ofPairs (v := 7) ![(0,1),(0,2),(0,3),(0,4),(0,4),(0,4),(4,5),(4,5),(5,6),(6,6)]

private lemma from_tree {G : Drawing} {s : Finset (Fin G.strokes)}
    (h : SpanningTree G s) : Graph G :=
  (p097_l24_connected G).mpr ⟨h.1.1,fun x y =>
    reach_mono _ (subset_univ _) (h.1.2 x y)⟩

theorem figure_5_6 :
    SpanningTree chain ({0,1,2,4,6,8} : Finset (Fin 10)) ∧
    SpanningTree chain ({0,1,2,3,7,8} : Finset (Fin 10)) ∧
    ({0,1,2,4,6,8} : Finset (Fin 10)) ≠ {0,1,2,3,7,8} := by
  have constantAlongChain (p : Fin 7 → Prop) (edge01 : p 0 = p 1) (edge02 : p 0 = p 2)
      (edge03 : p 0 = p 3) (edge04 : p 0 = p 4) (edge45 : p 4 = p 5) (edge56 : p 5 = p 6)
      (vertex : Fin 7) : p vertex = p 0 := by
    fin_cases vertex
    · rfl
    · exact edge01.symm
    · exact edge02.symm
    · exact edge03.symm
    · exact edge04.symm
    · exact (edge04.trans edge45).symm
    · exact ((edge04.trans edge45).trans edge56).symm
  refine ⟨?_,?_,by decide⟩ <;> refine tree_by_size ?_ (by decide) <;>
    refine connect chain _ (0 : Fin 7) ?_ <;> intro p onEdge vertex <;>
    refine constantAlongChain p (onEdge (0 : Fin 10) (by decide)) (onEdge (1 : Fin 10) (by decide))
      (onEdge (2 : Fin 10) (by decide)) ?_ ?_ (onEdge (8 : Fin 10) (by decide)) vertex
  · exact onEdge (4 : Fin 10) (by decide)
  · exact onEdge (6 : Fin 10) (by decide)
  · exact onEdge (3 : Fin 10) (by decide)
  · exact onEdge (7 : Fin 10) (by decide)
abbrev TwoDistinctSpanningTrees := figure_5_6

theorem figure_5_2_c :
    Graph chain ∧ chain.vertices = 7 ∧ chain.strokes = 10 ∧
    GraphEuler chain = -3 ∧ IndependentCycleCount chain 4 ∧ ¬ Tree chain := by
  have h := from_tree figure_5_6.1
  exact ⟨h,rfl,rfl,by decide,(theorem_5_6 chain h _).mpr (by decide),
    fun ht => (by decide : GraphEuler chain ≠ 1) (theorem_5_5 _ ht)⟩
abbrev FourIndependentCycles := figure_5_2_c

theorem figure_5_2_b :
    Graph diamond ∧ diamond.vertices = 7 ∧ diamond.strokes = 7 ∧
    GraphEuler diamond = 0 ∧ IndependentCycleCount diamond 1 ∧ ¬ Tree diamond := by
  have ht : SpanningTree diamond ({0,1,2,3,4,5} : Finset (Fin 7)) := by
    refine tree_by_size ?_ (by decide)
    refine connect diamond _ (0 : Fin 7) ?_
    intro p onEdge vertex
    have edge01 := onEdge (0 : Fin 7) (by decide)
    have path02 := edge01.trans (onEdge (2 : Fin 7) (by decide))
    change Fin 7 at vertex
    fin_cases vertex
    · rfl
    · exact edge01.symm
    · exact path02.symm
    · exact (onEdge (1 : Fin 7) (by decide)).symm
    · exact (onEdge (3 : Fin 7) (by decide)).symm
    · exact (path02.trans (onEdge (4 : Fin 7) (by decide))).symm
    · exact (path02.trans (onEdge (5 : Fin 7) (by decide))).symm
  have h := from_tree ht
  exact ⟨h,rfl,rfl,by decide,(theorem_5_6 diamond h _).mpr (by decide),
    fun t => (by decide : GraphEuler diamond ≠ 1) (theorem_5_5 _ t)⟩
abbrev DiamondWithThreeLeaves := figure_5_2_b

theorem figure_5_5 :
    ({3,4} ∆ {4,5} : Finset (Fin 10)) = {3,5} ∧
    (∀ i : Fin 10, i ∈ ({3,4,5} : Finset _) →
      ports chain i false = (0 : Fin 7) ∧ ports chain i true = (4 : Fin 7)) ∧
    ports chain (9 : Fin 10) false = ports chain (9 : Fin 10) true := by decide
abbrev DependentPairCycleAndLoop := figure_5_5

def forkLoop := ofPairs (v := 5) ![(0,1),(0,2),(0,3),(0,4),(4,4)]

theorem figure_5_7 : Graph forkLoop ∧ forkLoop.count 1 = 3 ∧
    forkLoop.count 4 = 1 ∧ forkLoop.count 3 = 1 := by
  refine ⟨(p097_l24_connected _).mpr ?_,by decide⟩
  refine connect forkLoop _ (0 : Fin 5) ?_
  intro p hp w
  have a := hp (0 : Fin 5) (mem_univ _)
  have b := hp (1 : Fin 5) (mem_univ _)
  have c := hp (2 : Fin 5) (mem_univ _)
  have d := hp (3 : Fin 5) (mem_univ _)
  change Fin 5 at w
  fin_cases w <;> simp [ports,forkLoop,ofPairs] at a b c d ⊢ <;> grind
abbrev ThreeEndpointsAndTwoBranches := figure_5_7

theorem figure_5_9 :
    let left : Finset (Fin 5 × Fin 3) := {(0,0),(1,0),(4,0)}
    let right : Finset (Fin 5 × Fin 3) := {(3,0),(4,1),(4,2)}
    let all := left ∪ right
    left ⊆ all ∧ right ⊆ all ∧ left.card = 3 ∧ right.card = 3 ∧
      all.card = 6 ∧
      ((forkLoop.vertices + all.card : ℕ) : ℤ) - (forkLoop.strokes + all.card : ℕ) =
        GraphEuler forkLoop := by decide
abbrev CommonMarksOnForkAndLoop := figure_5_9

private lemma two {G : Drawing} (hn : G.vertices = 2) (e : Fin G.strokes)
    (h : ports G e false ≠ ports G e true) : Graph G := by
  apply (p097_l24_connected G).mpr
  apply connect _ _ (ports G e true)
  intro p hp w
  have alt : w = ports G e false ∨ w = ports G e true := by omega
  rcases alt with hw | hw
  · rw [hw]; exact hp _ (mem_univ _)
  rw [hw]

theorem exercise_5_3_1 : ∃ G, Graph G ∧ G.count 1 = 1 :=
  ⟨Outline.loopTail.graph,two rfl (1 : Fin 2) (by decide),by decide⟩
abbrev ExactlyOneEndpoint := exercise_5_3_1

theorem exercise_5_3_2 : ∃ G, Graph G ∧ G.count 1 = 0 :=
  ⟨Outline.theta.graph,two rfl (0 : Fin 3) (by decide),by decide⟩
abbrev NoEndpoints := exercise_5_3_2

theorem exercise_5_3_3 : ∃ G, Graph G ∧ ∀ v, Endpoint (G := G) v :=
  ⟨Outline.arc.graph,two rfl (0 : Fin 1) (by decide),by unfold Endpoint p101_l20; decide⟩
abbrev EveryVertexAnEndpoint := exercise_5_3_3

theorem exercise_5_3_4 : ∃ G, Graph G ∧ ∀ v, ¬ BranchVertex (G := G) v :=
  ⟨Outline.arc.graph,two rfl (0 : Fin 1) (by decide),by unfold BranchVertex p101_l21; decide⟩
abbrev NoBranchVertices := exercise_5_3_4

theorem exercise_5_3_5 : ∃ G, Graph G ∧ ∀ v, BranchVertex (G := G) v :=
  ⟨Outline.theta.graph,two rfl (0 : Fin 3) (by decide),by unfold BranchVertex p101_l21; decide⟩
abbrev AllBranchVertices := exercise_5_3_5

end Kinsey.TopologyOfSurfaces.Chapter05
