import Kinsey.TopologyOfSurfaces.Chapter05.MapColors
import Kinsey.TopologyOfSurfaces.Chapter05.Solids

/-! Maps in which every two countries are neighbors, and the least number of colors for the torus, the
projective plane, the band and the sphere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter03 Chapter04 Chapter04.Words Finset

/-- Page 109: vertices are placed where three or more countries meet. Every corner has three different
countries around it, or lies on a side used once, at the edge of the surface. -/
def Meeting (W : List Word) : Prop := ∀ f : Slice W,
  (∃ g h : Slice W, f.1 ≠ g.1 ∧ g.1 ≠ h.1 ∧ f.1 ≠ h.1 ∧ nook W g = nook W f ∧ nook W h = nook W f) ∨
    ∃ g : Slice W, (∀ h, (letter W h).label = (letter W g).label → h = g) ∧
      ∃ b, place W (g,b) = nook W f

/-- The corner of the next country around a vertex, across a side. -/
def across (W : List Word) (f g : Slice W) : Slice W :=
  if (letter W f).along ^^ (letter W g).along then follow W g else g

lemma across_nook {W : List Word} {f g : Slice W} (h : (letter W f).label = (letter W g).label) :
    nook W (across W f g) = nook W f := by
  have a := place_iff.mpr (Quot.sound (Beside.glue (f := f) (g := g) false h))
  unfold across
  split_ifs with c
  · rw [Bool.false_xor,c] at a
    exact (place_iff.mpr (Quot.sound (Beside.turn g))).symm.trans a.symm
  · rw [Bool.false_xor,Bool.eq_false_iff.mpr c] at a
    exact a.symm

/-- The corner of the next country around the far end of a side. -/
def beyond (W : List Word) (f g : Slice W) : Slice W :=
  if (letter W f).along ^^ (letter W g).along then g else follow W g

lemma beyond_nook {W : List Word} {f g : Slice W} (h : (letter W f).label = (letter W g).label) :
    nook W (beyond W f g) = nook W (follow W f) := by
  have a := place_iff.mpr (Quot.sound (Beside.glue (f := f) (g := g) true h))
  have t (l) : place W (l,true) = nook W (follow W l) := place_iff.mpr (Quot.sound (Beside.turn l))
  unfold beyond
  split_ifs with c
  · rw [Bool.true_xor,c] at a
    exact a.symm.trans (t f)
  · rw [Bool.true_xor,Bool.eq_false_iff.mpr c] at a
    exact (t g).symm.trans (a.symm.trans (t f))

/-- A finite check of the condition at the vertices. -/
def CornerCheck (W : List Word) : Prop := ∀ f : Slice W, ∃ g, (letter W f).label = (letter W g).label ∧
  ((f.1 ≠ (across W f g).1 ∧ ∃ p, follow W p = f ∧ ∃ h, (letter W p).label = (letter W h).label ∧
      (across W f g).1 ≠ (beyond W p h).1 ∧ f.1 ≠ (beyond W p h).1) ∨
    ∃ l : Slice W, (∀ h, (letter W h).label = (letter W l).label → h = l) ∧
      (f = l ∨ f = follow W l ∨ across W f g = l ∨ across W f g = follow W l))

instance (W : List Word) : Decidable (CornerCheck W) := by unfold CornerCheck; infer_instance

lemma CornerCheck.meeting {W : List Word} (h : CornerCheck W) : Meeting W := fun f => by
  obtain ⟨g,e,⟨a,p,q,u,i,b,c⟩ | ⟨l,hl,i⟩⟩ := h f
  · exact .inl ⟨_,_,a,b,c,across_nook e,(beyond_nook i).trans (congrArg (nook W) q)⟩
  · refine .inr ⟨l,hl,?_⟩
    have t : place W (l,true) = nook W (follow W l) := place_iff.mpr (Quot.sound (Beside.turn l))
    rcases i with rfl | rfl | i | i
    · exact ⟨false,rfl⟩
    · exact ⟨true,t⟩
    · exact ⟨false,(congrArg (nook W) i).symm.trans (across_nook e)⟩
    · exact ⟨true,(t.trans (congrArg (nook W) i).symm).trans (across_nook e)⟩

/-- A finite check that every two countries share a border. -/
def AllMeet (W : List Word) : Prop := ∀ i j : Fin W.length, i ≠ j →
  ∃ (k : Fin (W.get i).length) (l : Fin (W.get j).length), ((W.get i).get k).label = ((W.get j).get l).label

instance (W : List Word) : Decidable (AllMeet W) := by unfold AllMeet; infer_instance

/-- A map in which every two of `n` countries are neighbors needs `n` colors. So if `n` colors are always
enough, `n` is the least number, also when only maps with three countries at each vertex are allowed. -/
theorem least_palette {X : Type} [TopologicalSpace X] {n : ℕ} (up : ∀ M : DrawnMap X, M.neighbors.Colorable n)
    (N : DrawnMap X) (size : N.countries.length = n) (all : AllMeet N.countries)
    (three : CornerCheck N.countries) (k : ℕ) :
    ((∀ M : DrawnMap X, M.neighbors.Colorable k) ↔ n ≤ k) ∧
      ((∀ M : DrawnMap X, Meeting M.countries → M.neighbors.Colorable k) ↔ n ≤ k) := by
  have need (h : N.neighbors.Colorable k) : n ≤ k := by
    obtain ⟨c⟩ := h
    have := Fintype.card_le_of_injective c fun i j e => by
      by_contra ne
      obtain ⟨a,b,t⟩ := all i j ne
      exact c.valid (show N.neighbors.Adj i j from ⟨ne,⟨i,a⟩,⟨j,b⟩,rfl,rfl,t⟩) e
    rwa [Fintype.card_fin,Fintype.card_fin,size] at this
  exact ⟨⟨fun h => need (h N),fun h M => (up M).mono h⟩,
    ⟨fun h => need (h N three.meeting),fun h M _ => (up M).mono h⟩⟩

/-- Figure 5.30 as a list of polygons: seven hexagons, each with a side in common with every other. -/
def hexagons : List Word := [
  [⟨0,true⟩,⟨16,false⟩,⟨14,true⟩,⟨18,false⟩,⟨1,true⟩,⟨2,false⟩],
  [⟨3,true⟩,⟨19,false⟩,⟨17,true⟩,⟨0,false⟩,⟨4,true⟩,⟨5,false⟩],
  [⟨6,true⟩,⟨1,false⟩,⟨20,true⟩,⟨3,false⟩,⟨7,true⟩,⟨8,false⟩],
  [⟨9,true⟩,⟨4,false⟩,⟨2,true⟩,⟨6,false⟩,⟨10,true⟩,⟨11,false⟩],
  [⟨12,true⟩,⟨7,false⟩,⟨5,true⟩,⟨9,false⟩,⟨13,true⟩,⟨14,false⟩],
  [⟨15,true⟩,⟨10,false⟩,⟨8,true⟩,⟨12,false⟩,⟨16,true⟩,⟨17,false⟩],
  [⟨18,true⟩,⟨13,false⟩,⟨11,true⟩,⟨15,false⟩,⟨19,true⟩,⟨20,false⟩]]

theorem hexagons_torus : Nonempty (Pasted hexagons ≃ₜ Torus) := by
  obtain ⟨e⟩ := run_same (W := hexagons) (V := [[⟨5,true⟩,⟨19,true⟩,⟨5,false⟩,⟨19,false⟩]]) [.roll 3, .pick 4, .pick
    1, .join 14, .roll 2, .pick 2, .roll 2, .pick 1, .join 1, .roll 10, .pick 4, .pick 1, .join 20, .roll 14, .flip
    18, .zip 18, .roll 1, .zip 13, .roll 1, .pick 2, .pick 1, .join 11, .roll 14, .flip 9, .zip 9, .roll 14, .pick
    2, .roll 4, .pick 1, .join 12, .roll 16, .flip 16, .zip 16, .pick 1, .roll 4, .pick 1, .join 0, .roll 1, .zip
    17, .assemble 5 19 4 5 6, .roll 6, .zip 3, .roll 6, .zip 4, .roll 13, .flip 7, .zip 7, .roll 4, .flip 2, .zip 2,
    .roll 11, .zip 8, .roll 2, .zip 6, .roll 1, .flip 10, .zip 10, .roll 1, .zip 15] (by decide +kernel)
  obtain ⟨g⟩ := torus_word (a := 5) (b := 19) (by decide)
  exact ⟨e.trans g⟩

/-- Six pentagons, each with a side in common with every other. -/
def pentagons : List Word := [
  [⟨1,true⟩,⟨4,false⟩,⟨2,false⟩,⟨3,true⟩,⟨0,false⟩],
  [⟨5,true⟩,⟨6,true⟩,⟨8,false⟩,⟨7,false⟩,⟨0,false⟩],
  [⟨5,true⟩,⟨9,true⟩,⟨10,true⟩,⟨11,true⟩,⟨1,false⟩],
  [⟨9,true⟩,⟨12,true⟩,⟨2,true⟩,⟨13,false⟩,⟨6,false⟩],
  [⟨12,true⟩,⟨3,true⟩,⟨7,true⟩,⟨14,false⟩,⟨10,false⟩],
  [⟨14,true⟩,⟨8,true⟩,⟨13,true⟩,⟨4,true⟩,⟨11,false⟩]]

theorem pentagons_plane : Nonempty (Pasted pentagons ≃ₜ ProjectivePlane) := by
  obtain ⟨e⟩ := run_same (W := pentagons) (V := [[⟨5,true⟩,⟨5,true⟩]]) [.roll 1, .pick 2, .pick 1, .join 1, .pick 4,
    .pick 1, .join 11, .roll 1, .zip 4, .pick 2, .roll 4, .pick 1, .join 13, .roll 1, .zip 2, .roll 5, .pick 2,
    .pick 1, .join 10, .roll 1, .flip 14, .zip 14, .pick 1, .roll 4, .pick 1, .join 7, .roll 1, .flip 8, .zip 8,
    .roll 1, .zip 6, .gather 5 4, .roll 5, .flip 9, .zip 9, .roll 1, .flip 12, .zip 12, .roll 1, .flip 3, .zip 3,
    .roll 1, .zip 0] (by decide +kernel)
  obtain ⟨g⟩ := plane_word 5
  exact ⟨e.trans g⟩

/-- The six pentagons with a hole opened at one corner: the first two countries get a side of their own there.
-/
def opened : List Word := [
  [⟨1,true⟩,⟨4,false⟩,⟨2,false⟩,⟨3,true⟩,⟨0,false⟩,⟨15,true⟩],
  [⟨5,true⟩,⟨6,true⟩,⟨8,false⟩,⟨7,false⟩,⟨0,false⟩,⟨16,true⟩],
  [⟨5,true⟩,⟨9,true⟩,⟨10,true⟩,⟨11,true⟩,⟨1,false⟩],
  [⟨9,true⟩,⟨12,true⟩,⟨2,true⟩,⟨13,false⟩,⟨6,false⟩],
  [⟨12,true⟩,⟨3,true⟩,⟨7,true⟩,⟨14,false⟩,⟨10,false⟩],
  [⟨14,true⟩,⟨8,true⟩,⟨13,true⟩,⟨4,true⟩,⟨11,false⟩]]

theorem opened_band : Nonempty (Pasted opened ≃ₜ MobiusBand) := by
  obtain ⟨e⟩ := run_same (W := opened) (V := [[⟨15,false⟩,⟨16,true⟩,⟨5,true⟩,⟨5,true⟩]]) [.roll 1, .pick 2, .pick 1,
    .join 1, .pick 4, .pick 1, .join 11, .roll 1, .zip 4, .roll 7, .pick 3, .pick 1, .join 10, .roll 1, .flip 14,
    .zip 14, .roll 3, .flip 2, .pick 2, .roll 3, .pick 1, .join 2, .roll 11, .zip 13, .pick 1, .roll 3, .pick 1,
    .join 8, .roll 12, .zip 7, .roll 5, .zip 6, .gather 5 5, .roll 6, .flip 9, .zip 9, .roll 1, .flip 12, .zip 12,
    .roll 1, .flip 3, .zip 3, .roll 1, .zip 0, .roll 3] (by decide +kernel)
  obtain ⟨f⟩ := run_same (W := [[Mark.mk 1 true,Mark.mk 0 true,Mark.mk 2 true,Mark.mk 0 true]])
    (V := [[⟨15,false⟩,⟨16,true⟩,⟨5,true⟩,⟨5,true⟩]]) [.name 1 15, .name 0 5, .name 2 16, .gather 5 1]
    (by decide +kernel)
  obtain ⟨g⟩ := band_word
  exact ⟨(e.trans f.symm).trans g⟩

/-- Theorem 5.22. Seven is the least number of colors for all maps on the torus. -/
theorem theorem_5_22 (k : ℕ) :
    ((∀ M : DrawnMap Torus, M.neighbors.Colorable k) ↔ 7 ≤ k) ∧
      ((∀ M : DrawnMap Torus, Meeting M.countries → M.neighbors.Colorable k) ↔ 7 ≤ k) := by
  obtain ⟨e⟩ := hexagons_torus
  exact least_palette p118_l05_torus ⟨hexagons,by decide +kernel,by decide +kernel,e⟩ rfl
    (show AllMeet hexagons by decide +kernel) (show CornerCheck hexagons by decide +kernel) k
abbrev TorusNeedsSevenColors := theorem_5_22

/-- Theorem 5.23. Six is the least number of colors for all maps on the projective plane. -/
theorem theorem_5_23 (k : ℕ) :
    ((∀ M : DrawnMap ProjectivePlane, M.neighbors.Colorable k) ↔ 6 ≤ k) ∧
      ((∀ M : DrawnMap ProjectivePlane, Meeting M.countries → M.neighbors.Colorable k) ↔ 6 ≤ k) := by
  obtain ⟨e⟩ := pentagons_plane
  exact least_palette plane_six ⟨pentagons,by decide +kernel,by decide +kernel,e⟩ rfl
    (show AllMeet pentagons by decide +kernel) (show CornerCheck pentagons by decide +kernel) k
abbrev ProjectivePlaneNeedsSixColors := theorem_5_23

/-- Exercise 5.20. Six is the least number of colors for all maps on the band. -/
theorem exercise_5_20 (k : ℕ) :
    ((∀ M : DrawnMap MobiusBand, M.neighbors.Colorable k) ↔ 6 ≤ k) ∧
      ((∀ M : DrawnMap MobiusBand, Meeting M.countries → M.neighbors.Colorable k) ↔ 6 ≤ k) := by
  obtain ⟨e⟩ := opened_band
  exact least_palette band_six ⟨opened,by decide +kernel,by decide +kernel,e⟩ rfl
    (show AllMeet opened by decide +kernel) (show CornerCheck opened by decide +kernel) k
abbrev MobiusBandNeedsSixColors := exercise_5_20

end Kinsey.TopologyOfSurfaces.Chapter05
