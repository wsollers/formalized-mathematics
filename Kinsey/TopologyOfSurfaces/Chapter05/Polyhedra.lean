import Kinsey.TopologyOfSurfaces.Chapter05.Cells
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Forget the cyclic order but retain its simple, two-regular
adjacency. This excludes monogons and parallel-sided digons. -/
def HasPolygonOrder {A : Type} (s : Finset A) :=
  s.Nonempty ∧ ∃ G : SimpleGraph ↥s, ∃ d : DecidableRel G.Adj,
    letI := d
    G.IsRegularOfDegree 2

private lemma min_polygon {A : Type} {s : Finset A} (h : HasPolygonOrder s) :
    3 ≤ s.card := by
  obtain ⟨⟨v,hv⟩,G,d,hg⟩ := h
  letI := d
  have lt := G.degree_lt_card_verts ⟨v,hv⟩
  rw [hg.degree_eq,Fintype.card_coe] at lt
  exact lt

structure Shell (V E F : Type) [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype F] where
  corners : F → Finset V
  sides : F → Finset E
  paired : ∀ e, (univ.filter fun f => e ∈ sides f).card = 2
  same : ∀ f, (corners f).card = (sides f).card
  polygon : ∀ f, HasPolygonOrder (corners f)
  link : ∀ v, HasPolygonOrder (univ.filter fun f => v ∈ corners f)

def definition_5_11 (P : Shell V E F) (n m : ℕ) :=
  (∀ f, (P.sides f).card = n) ∧ (∀ v, (univ.filter fun f => v ∈ P.corners f).card = m)
abbrev RegularPolyhedron := @definition_5_11

variable {P : Shell V E F} {n m : ℕ}

theorem exercise_5_6 [Nonempty V] [Nonempty F] (h : RegularPolyhedron P n m) :
    3 ≤ n ∧ 3 ≤ m := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨f⟩ := ‹Nonempty F›
  rw [← h.1 f,← P.same f,← h.2 v]
  exact ⟨min_polygon (P.polygon f),min_polygon (P.link v)⟩
abbrev PolygonAndLinkMinima := @exercise_5_6

theorem p108_l12 (h : RegularPolyhedron P n m) :
    Fintype.card F * n = Fintype.card E * 2 ∧
    Fintype.card F * n = Fintype.card V * m := by
  constructor
  · have he := card_mul_eq_card_mul (s := univ) (t := univ)
      (fun f e => e ∈ P.sides f) (m := n) (n := 2)
      (fun f _ => by simp [bipartiteAbove,h.1]) (fun e _ => P.paired e)
    simpa using he
  · have hv := card_mul_eq_card_mul (s := univ) (t := univ)
      (fun f v => v ∈ P.corners f) (m := n) (n := m)
      (fun f _ => by simp [bipartiteAbove,P.same,h.1]) (fun v _ => h.2 v)
    simpa using hv
abbrev RegularDoubleCounts := @p108_l12

private lemma triangle {A : Type} [DecidableEq A] {s : Finset A} (h : s.card = 3) :
    HasPolygonOrder s := by
  refine ⟨card_pos.mp (by omega),SimpleGraph.completeGraph ↥s,inferInstance,?_⟩
  intro v
  rw [SimpleGraph.complete_graph_degree,Fintype.card_coe,h]

private def tetraSides : Fin 4 → Finset (Fin 6) :=
  ![{0,1,2},{0,3,4},{1,3,5},{2,4,5}]

private def tetraCorners : Fin 4 → Finset (Fin 4) := fun i => univ.erase i

def tetraShell : Shell (Fin 4) (Fin 6) (Fin 4) where
  corners := tetraCorners
  sides := tetraSides
  paired := by decide
  same := by decide
  polygon := fun i => triangle ((by decide : ∀ f, (tetraCorners f).card = 3) i)
  link := fun v => triangle ((by decide : ∀ w : Fin 4,
    (univ.filter fun i => w ∈ tetraCorners i).card = 3) v)

theorem figure_5_24 : RegularPolyhedron tetraShell 3 3 ∧
    4 * 3 = 12 ∧ 12 = 6 * 2 ∧ 12 = 4 * 3 ∧ euler 4 6 4 = 2 := by
  unfold RegularPolyhedron definition_5_11
  decide
abbrev TetrahedralAssembly := figure_5_24

theorem p108_l18 {v e f n m : ℚ} (a : f*n = e*2) (b : v*m = e*2)
    (h : v-e+f = 2) (he : e ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0) :
    1 / e = 1 / m - 1 / 2 + 1 / n := by
  have hv : 1 / m = v / (2*e) := (div_eq_div_iff hm (mul_ne_zero (by norm_num) he)).mpr
    (by linarith)
  have hf : 1 / n = f / (2*e) := (div_eq_div_iff hn (mul_ne_zero (by norm_num) he)).mpr
    (by linarith)
  rw [hv,hf]
  field_simp
  linarith
abbrev ReciprocalEdgeEquation := @p108_l18

def solidData : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(3,3,4,6,4),(4,3,8,12,6),(3,4,6,12,8),(3,5,12,30,20),(5,3,20,30,12)}

theorem figure_5_23 : solidData.card = 5 ∧
    ∀ p ∈ solidData,
      let (n,m,v,e,f) := p
      3 ≤ n ∧ 3 ≤ m ∧ f*n = 2*e ∧ v*m = 2*e ∧ euler v e f = 2 := by
  refine ⟨by decide,?_⟩
  simp [solidData,forall_mem_insert,euler] <;> norm_num
abbrev FiveFeasiblePlatonicCountVectors := figure_5_23

theorem p109_l03 {v e f n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (a : f*n = e*2) (b : v*m = e*2) (h : euler v e f = 2) :
    (n,m,v,e,f) ∈ solidData := by
  have A : 3*f ≤ 2*e := by nlinarith
  have B : 3*v ≤ 2*e := by nlinarith
  unfold euler at h
  have nn : n ≤ 5 := by
    by_contra! bad
    have : 6*f ≤ 2*e := by nlinarith
    omega
  have mm : m ≤ 5 := by
    by_contra! bad
    have : 6*v ≤ 2*e := by nlinarith
    omega
  interval_cases n <;> interval_cases m <;> simp [solidData] <;> omega
abbrev OnlyFiveRegularCountVectors := @p109_l03

theorem theorem_5_12_counts [Nonempty V] [Nonempty F] (h : RegularPolyhedron P n m)
    (he : euler (Fintype.card V) (Fintype.card E) (Fintype.card F) = 2) :
    (n,m,Fintype.card V,Fintype.card E,Fintype.card F) ∈ solidData := by
  obtain ⟨hn,hm⟩ := exercise_5_6 h
  obtain ⟨a,b⟩ := p108_l12 h
  exact p109_l03 hn hm a (b.symm.trans a) he
abbrev RegularShellWithEulerTwo := @theorem_5_12_counts

end Kinsey.TopologyOfSurfaces.Chapter05
