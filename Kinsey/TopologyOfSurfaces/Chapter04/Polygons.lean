import Kinsey.TopologyOfSurfaces.Chapter04.Zipper
import Mathlib.Data.Fin.VecNotation

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set

/-- A boundary traversal records arrow agreement relative to its direction. -/
structure Mark where
  label : ℕ
  along : Bool
  deriving DecidableEq

def handle (i : ℕ) : List Mark :=
  [⟨2*i,true⟩,⟨2*i+1,true⟩,⟨2*i,false⟩,⟨2*i+1,false⟩]

def figure_4_28 (n : ℕ) := (List.range n).flatMap handle
abbrev HandleWord := figure_4_28

def figure_4_31 (n : ℕ) : List Mark :=
  (List.range n).flatMap fun i => [⟨i,true⟩,⟨i,true⟩]
abbrev CrosscapWord := figure_4_31

theorem p076_l05 (n : ℕ) :
    (HandleWord n).length = 4 * n ∧ (CrosscapWord n).length = 2 * n := by
  induction n with
  | zero => simp [HandleWord,figure_4_28,CrosscapWord,figure_4_31]
  | succ n ih =>
    simp only [HandleWord,figure_4_28,CrosscapWord,figure_4_31] at *
    simp [List.range_succ,handle] at *
    <;> omega
abbrev SidesInStandardWords := p076_l05

def p087_l09 (p q : Mark) : Prop := p.label = q.label ∧ p.along = q.along
abbrev Twisted := p087_l09

def p087_l10 (p q : Mark) : Prop := p.label = q.label ∧ p.along ≠ q.along
abbrev Opposing := p087_l10

theorem p087_l09_cases (p q : Mark) (h : p.label = q.label) :
    (Twisted p q ∨ Opposing p q) ∧ ¬ (Twisted p q ∧ Opposing p q) := by
  simp [Twisted,Opposing,p087_l09,p087_l10,h]
  exact Classical.em _
abbrev PairTypesExhaustive := p087_l09_cases

/-- Two corners name the same vertex precisely when every assignment
constant across paired endpoints gives the two corners equal values.
The quotient projection itself is one such assignment. -/
abbrev Pairs (n : ℕ) := List (Fin n × Fin n)
variable {n : ℕ} {A : Type}

def fits (c : Fin n → A) : Pairs n → Prop
  | [] => True
  | (i,j) :: l => c i = c j ∧ fits c l

def identified (p : Pairs n) (i j : Fin n) :=
  ∀ (B : Type) (c : Fin n → B), fits c p → c i = c j

theorem p088_l03 (p : Pairs n) (i j : Fin n) :
    identified p i j ↔ Relation.EqvGen (fun x y => (x,y) ∈ p) i j := by
  have compat {B : Type} (c : Fin n → B) (l : Pairs n) :
      fits c l ↔ ∀ x y, (x,y) ∈ l → c x = c y := by
    induction l with
    | nil => simp [fits]
    | cons a l ih =>
      obtain ⟨x,y⟩ := a
      simp only [fits,ih,List.mem_cons,Prod.mk.injEq]
      grind
  constructor
  · intro h
    let s := Relation.EqvGen.setoid (fun x y => (x,y) ∈ p)
    have e := h _ (Quotient.mk s) ((compat _ _).mpr fun x y hxy =>
      Quotient.sound (Relation.EqvGen.rel x y hxy))
    exact Quotient.exact e
  · intro h B c hc
    have step := (compat c p).mp hc
    induction h with
    | rel x y h => exact step x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
abbrev CornerEquivalenceClosure := @p088_l03

def threeVertices : Pairs 6 := [(0,3),(1,4),(1,4),(2,5),(2,5),(3,0)]

theorem figure_4_51 (i j : Fin 6) :
    identified threeVertices i j ↔ i.val % 3 = j.val % 3 := by
  refine ⟨fun h => h ℕ (fun k => k.val % 3) (by simp [fits,threeVertices]),?_⟩
  intro h B c hc
  simp only [threeVertices,fits] at hc
  fin_cases i <;> fin_cases j <;> norm_num at h <;> grind
abbrev ThreeHexagonClasses := figure_4_51

theorem figure_4_52 (i j : Fin 6) :
    identified [(0,1),(1,2),(2,5),(3,4),(3,0),(4,5)] i j := by
  intro B c hc
  simp only [fits] at hc
  fin_cases i <;> fin_cases j <;> grind
abbrev OneHexagonClass := figure_4_52

theorem p090_l03 {p : Pairs n} {i j : Fin n} (h : identified p i j)
    (cut : Fin n → Bool) (hi : cut i = true) (hj : cut j = false) :
    ∃ x y, (x,y) ∈ p ∧ cut x ≠ cut y := by
  by_contra! hn
  have hc (l : Pairs n) (sub : ∀ x ∈ l, x ∈ p) : fits cut l := by
    induction l with
    | nil => trivial
    | cons a l ih =>
      obtain ⟨x,y⟩ := a
      exact ⟨hn x y (sub _ List.mem_cons_self),ih (fun x hx => sub _ (List.mem_cons_of_mem _ hx))⟩
  have e := h _ cut (hc p fun _ hx => hx)
  rw [hi,hj] at e
  contradiction
abbrev OneVertexForcesCrossing := @p090_l03

theorem figure_4_56 :
    ¬ identified (n := 8) [(0,6),(1,5),(1,2),(2,3),(3,4),(4,5),(6,7),(7,0)] 0 1 := by
  intro h
  have := h Bool ![false,true,true,true,true,true,false,false] (by simp [fits])
  simp at this
abbrev IsolatedOpposingPairSplitsVertices := figure_4_56

end Kinsey.TopologyOfSurfaces.Chapter04
