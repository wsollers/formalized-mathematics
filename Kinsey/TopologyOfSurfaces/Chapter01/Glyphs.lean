import Kinsey.TopologyOfSurfaces.Chapter01.Strokes
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fin.VecNotation

namespace Kinsey.TopologyOfSurfaces.Chapter01

namespace Drawing
open Point

def degree (G : Drawing) (v : Fin G.vertices) := Fintype.card (G.Ends v)
def count (G : Drawing) (n : ℕ) := Fintype.card {v // G.degree v = n}
def profile (G : Drawing) := (G.count 1, G.count 3, G.count 4)

variable {G H : Drawing}

private lemma count_le (e : G.Point ≃ₜ H.Point) {n : ℕ} (hn : n ≠ 2) :
    G.count n ≤ H.count n := by
  have h (v : {v // G.degree v = n}) :
      ∃ w : {w // H.degree w = n}, e (node v.val) = node w.val := by
    cases he : e (node v.val) with
    | node w =>
      have hc := branch_card e he (at_node v.val) (at_node w)
      exact ⟨⟨w, hc.symm.trans v.property⟩, rfl⟩
    | edge k t =>
      have hc := branch_card e he (at_node v.val) (at_edge k t)
      exact (hn (v.property.symm.trans (hc.trans Fintype.card_bool))).elim
  choose f hf using h
  apply Fintype.card_le_of_injective f
  intro v w h'
  exact Subtype.ext (Point.node.inj (e.injective (by rw [hf v, hf w, h'])))

lemma profile_eq (e : G.Point ≃ₜ H.Point) : G.profile = H.profile := by
  have hc (n : ℕ) (hn : n ≠ 2) : G.count n = H.count n :=
    le_antisymm (count_le e hn) (count_le e.symm hn)
  unfold profile
  rw [hc 1 (by decide), hc 3 (by decide), hc 4 (by decide)]

def ofPairs {v k : ℕ} (ends : Fin k → Fin v × Fin v) : Drawing :=
  ⟨v, k, fun i => if i.2 then (ends i.1).2 else (ends i.1).1⟩

end Drawing

inductive Outline
  | arc | oval | fork | cross | twinFork | loopTail | loopCross | twoTails | theta | eight
  deriving DecidableEq

open Drawing in
def Outline.graph : Outline → Drawing
  | .arc => ofPairs (v := 2) ![(0, 1)]
  | .oval => ofPairs (v := 1) ![(0, 0)]
  | .fork => ofPairs (v := 4) ![(0, 1), (0, 2), (0, 3)]
  | .cross => ofPairs (v := 5) ![(0, 1), (0, 2), (0, 3), (0, 4)]
  | .twinFork => ofPairs (v := 6) ![(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
  | .loopTail => ofPairs (v := 2) ![(0, 0), (0, 1)]
  | .loopCross => ofPairs (v := 3) ![(0, 0), (0, 1), (0, 2)]
  | .twoTails => ofPairs (v := 4) ![(0, 1), (0, 1), (0, 2), (1, 3)]
  | .theta => ofPairs (v := 2) ![(0, 1), (0, 1), (0, 1)]
  | .eight => ofPairs (v := 1) ![(0, 0), (0, 0)]

private def signature : Outline → ℕ × ℕ × ℕ
  | .arc => (2, 0, 0)
  | .oval => (0, 0, 0)
  | .fork => (3, 1, 0)
  | .cross => (4, 0, 1)
  | .twinFork => (4, 2, 0)
  | .loopTail => (1, 1, 0)
  | .loopCross => (2, 0, 1)
  | .twoTails => (2, 2, 0)
  | .theta => (0, 2, 0)
  | .eight => (0, 0, 1)

private theorem graph_profile (a : Outline) : a.graph.profile = signature a := by
  cases a <;> decide

theorem outline_iff (a b : Outline) :
    Nonempty (a.graph.Point ≃ₜ b.graph.Point) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    have h := Drawing.profile_eq e
    rw [graph_profile, graph_profile] at h
    cases a <;> cases b <;> simp_all [signature]
  · rintro rfl
    exact ⟨Homeomorph.refl _⟩

inductive Glyph
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  | zero | one | two | three | four | five | six | seven | eight | nine

/-- Trace maximal strokes between endpoints and junctions, ignoring ordinary bends. -/
def Glyph.outline : Glyph → Outline
  | .C | .G | .I | .J | .L | .M | .N | .S | .U | .V | .W | .Z
  | .two | .five | .seven => .arc
  | .D | .O | .zero => .oval
  | .E | .F | .T | .Y | .one | .three => .fork
  | .K | .X => .cross
  | .H => .twinFork
  | .P | .six | .nine => .loopTail
  | .Q | .four => .loopCross
  | .A | .R => .twoTails
  | .B => .theta
  | .eight => .eight

abbrev Glyph.space (g : Glyph) := g.outline.graph.Point

theorem exercise_1_1 (g h : Glyph) :
    Nonempty (g.space ≃ₜ h.space) ↔ g.outline = h.outline :=
  outline_iff g.outline h.outline

abbrev GlyphClassification := exercise_1_1

end Kinsey.TopologyOfSurfaces.Chapter01
