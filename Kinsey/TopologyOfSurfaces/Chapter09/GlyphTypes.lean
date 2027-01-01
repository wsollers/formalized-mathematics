import Kinsey.TopologyOfSurfaces.Chapter09.Glyphs
import Kinsey.TopologyOfSurfaces.Chapter09.Roses

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter01 GraphMaps
open scoped ContinuousMap
noncomputable section

/-- How many strokes lie outside a spanning tree. -/
def spare : Outline → ℕ
  | .theta | .eight => 2
  | .oval | .loopTail | .loopCross | .twoTails => 1
  | _ => 0

/-- A spanning tree given by tables. -/
private def plan {v k n : ℕ} (ends : Fin k → Fin v × Fin v) (root : Fin v)
    (up : Fin v → Fin k × Bool) (index : Fin k → Option (Fin n)) (loops : Fin n → Fin k)
    (a : ∀ w, w ≠ root → (if (up w).2 then (ends (up w).1).2 else (ends (up w).1).1) = w)
    (b : ∀ w, w ≠ root → (if (!(up w).2) then (ends (up w).1).2 else (ends (up w).1).1) < w)
    (c : ∀ j, index (loops j) = some j) (d : ∀ i j, index i = some j → loops j = i)
    (e : ∀ i, index i = none → ∃ w, w ≠ root ∧ (up w).1 = i)
    (f : ∀ w, w ≠ root → index (up w).1 = none) : Tree (Drawing.ofPairs ends) n :=
  ⟨root,up,a,b,index,loops,c,d,e,f⟩

private def climbs : ∀ a : Outline, Tree a.graph (spare a)
  | .arc => plan (v := 2) (k := 1) (n := 0) ![(0, 1)]
      0 ![(0, true), (0, true)]
      ![none] ![]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .oval => plan (v := 1) (k := 1) (n := 1) ![(0, 0)]
      0 ![(0, true)]
      ![some 0] ![0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .fork => plan (v := 4) (k := 3) (n := 0) ![(0, 1), (0, 2), (0, 3)]
      0 ![(0, true), (0, true), (1, true), (2, true)]
      ![none, none, none] ![]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .cross => plan (v := 5) (k := 4) (n := 0) ![(0, 1), (0, 2), (0, 3), (0, 4)]
      0 ![(0, true), (0, true), (1, true), (2, true), (3, true)]
      ![none, none, none, none] ![]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .twinFork => plan (v := 6) (k := 5) (n := 0) ![(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
      0 ![(0, true), (0, true), (1, true), (2, true), (3, true), (4, true)]
      ![none, none, none, none, none] ![]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .loopTail => plan (v := 2) (k := 2) (n := 1) ![(0, 0), (0, 1)]
      0 ![(0, true), (1, true)]
      ![some 0, none] ![0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .loopCross => plan (v := 3) (k := 3) (n := 1) ![(0, 0), (0, 1), (0, 2)]
      0 ![(0, true), (1, true), (2, true)]
      ![some 0, none, none] ![0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .twoTails => plan (v := 4) (k := 4) (n := 1) ![(0, 1), (0, 1), (0, 2), (1, 3)]
      0 ![(0, true), (0, true), (2, true), (3, true)]
      ![none, some 0, none, none] ![1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .theta => plan (v := 2) (k := 3) (n := 2) ![(0, 1), (0, 1), (0, 1)]
      0 ![(0, true), (0, true)]
      ![none, some 0, some 1] ![1, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | .eight => plan (v := 1) (k := 2) (n := 2) ![(0, 0), (0, 0)]
      0 ![(0, true)]
      ![some 0, some 1] ![0, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every letter and digit shrinks to a bouquet of zero, one or two loops. -/
def glyphRose (g : Glyph) : g.space ≃ₕ (rose (circuits g)).Point :=
  have h : spare g.outline = circuits g := by cases g <;> rfl
  h ▸ (climbs g.outline).equiv

/-- Two of the 36 letters and digits have the same homotopy type exactly when they have the same
number of independent circuits: two for B and 8, one for A, D, O, P, Q, R, 0, 4, 6 and 9, and none
for the others. -/
theorem exercise_9_2 (g h : Glyph) : Nonempty (g.space ≃ₕ h.space) ↔ circuits g = circuits h := by
  constructor
  · rintro ⟨e⟩
    exact rose_loops (((glyphRose g).symm.trans e).trans (glyphRose h))
  · intro e
    have b := (glyphRose h).symm
    rw [← e] at b
    exact ⟨(glyphRose g).trans b⟩
abbrev LettersUpToHomotopyType := exercise_9_2

end
end Kinsey.TopologyOfSurfaces.Chapter09
