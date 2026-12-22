import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Schroder.OrderedSets.Chapter05.Constraints
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace Schroder.OrderedSets.Chapter06

open Set Chapter05
variable {V W : Type*}

def definition_6_1 (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)
abbrev SimplicialGraphMap := @definition_6_1

theorem p169_l09 (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    ∃ f : V → V, definition_6_1 G G f ∧ ∀ x, f x ≠ x := by
  classical
  let f : V → V := fun x => if x = a then b else a
  refine ⟨f, ?_, ?_⟩
  · intro x y _
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [f, hx, hy, h, h.symm]
  · intro x
    by_cases hx : x = a
    · subst x
      simpa [f] using h.ne.symm
    · simp [f, hx, Ne.symm hx]
abbrev EdgeAllowsFixedFreeCollapse := @p169_l09

def definition_6_4 (G : SimpleGraph V) (_finite : ∀ K, G.IsClique K → K.Finite) : Prop :=
  ∀ f, definition_6_1 G G f → ∃ K, definition_5_24 G K ∧ f '' K = K
abbrev FixedCliqueProperty := @definition_6_4

def p171_l23 (G : SimpleGraph V) : Prop :=
  ∀ f, definition_6_1 G G f → ∃ K, definition_5_24 G K ∧ f '' K ⊆ K
abbrev InvariantCliqueProperty := @p171_l23

def definition_6_6 (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
abbrev ComparabilityGraph := @definition_6_6

abbrev definition_6_10 (G : SimpleGraph V) (H : SimpleGraph W) := G →g H
abbrev GraphHomomorphism := @definition_6_10

abbrev definition_6_12 (G : SimpleGraph V) (H : SimpleGraph W) := Nonempty (G →g H)
abbrev HomomorphicTo := @definition_6_12

abbrev definition_6_14 (G : SimpleGraph V) (S : Set V) := G.induce S
abbrev InducedGraph := @definition_6_14

def definition_6_17 (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ e : G ≃g G, e x = y
abbrev VertexTransitive := @definition_6_17

def definition_6_22 (G : SimpleGraph V) : Prop := ∀ f : G →g G, ∃ x : V, f x = x
abbrev FixedVertexProperty := @definition_6_22

abbrev definition_6_23 {G : SimpleGraph V} (r : G →g G) := (∀ x, r (r x) = r x)
abbrev GraphRetraction := @definition_6_23

theorem proposition_6_24 {G : SimpleGraph V} (h : definition_6_22 G) (r : G →g G)
    (hr : definition_6_23 r) : definition_6_22 (G.induce (range r)) := by
  intro f
  let q : V → range r := fun x => ⟨r x, x, rfl⟩
  let g : G →g G := {
    toFun := fun x => (f (q x) : V)
    map_rel' := by
      intro x y e
      have he : (G.induce (range r)).Adj (q x) (q y) := r.map_adj e
      exact f.map_adj he }
  obtain ⟨x, hx⟩ := h g
  change (f (q x) : V) = x at hx
  have eq (a : range r) : q a = a := by
    obtain ⟨z, y, rfl⟩ := a
    exact Subtype.ext (hr y)
  exact ⟨q x, (eq (f (q x))).symm.trans (congrArg q hx)⟩
abbrev FixedVertexPassesToRetract := @proposition_6_24

theorem exercise_6_21 {G : SimpleGraph V} (h : definition_6_22 G) (r : G →g G)
    (hr : definition_6_23 r) : definition_6_22 (G.induce (range r)) := proposition_6_24 h r hr
abbrev InducedFixedVertex := @exercise_6_21

def definition_6_25 (G : SimpleGraph V) : Prop := ∀ f : G →g G, Function.Bijective f
abbrev GraphCore := @definition_6_25

abbrev definition_6_27 (V : Type*) := Set (V × V)
abbrev DirectedArcsWithLoops := definition_6_27

noncomputable abbrev definition_6_13_1 [Finite V] (G : SimpleGraph V) := G.cliqueNum
noncomputable abbrev CliqueNumber := @definition_6_13_1

noncomputable abbrev definition_6_13_2 [Finite V] (G : SimpleGraph V) := G.indepNum
noncomputable abbrev IndependenceNumber := @definition_6_13_2

noncomputable abbrev definition_6_13_3 (G : SimpleGraph V) := G.chromaticNumber
noncomputable abbrev ChromaticNumber := @definition_6_13_3

def definition_6_26 (G : SimpleGraph V) (U : Set V) : Prop :=
  definition_6_25 (G.induce U) ∧ definition_6_12 G (G.induce U)
abbrev CoreOfGraph := @definition_6_26

def definition_6_2 (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Fin n → V, Function.Injective c ∧
    ∀ i j : Fin n, (i.val + 1) % n = j.val → G.Adj (c i) (c j)
abbrev ContainsCycle := @definition_6_2

end Schroder.OrderedSets.Chapter06
