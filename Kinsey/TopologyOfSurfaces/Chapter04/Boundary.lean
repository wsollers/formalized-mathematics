import Kinsey.TopologyOfSurfaces.Chapter04.Subdivision

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (L : I → Finset V)

def p092_l35 (e : Finset V) :=
  e.card = 2 ∧ ∃ i, edgeStar L e = {i}
abbrev BoundaryEdge := @p092_l35

def rimVertex (v : V) := ∃ e, BoundaryEdge L e ∧ v ∈ e

def rimEnd (v : V) (i : I) (e : Finset V) :=
  BoundaryEdge L e ∧ v ∈ e ∧ e ⊆ L i

/-- The two exposed ends are distinct even for a fan consisting of a
single triangle. In that case both ends belong to the same triangle. -/
def openStar (v : V) :=
  ∃ (l : List I) (i j : I) (a b : Finset V), l.Nodup ∧
    (∀ k, k ∈ l ↔ v ∈ L k) ∧ l.IsChain (adjacent L) ∧
    l.head? = some i ∧ l.getLast? = some j ∧
    rimEnd L v i a ∧ rimEnd L v j b ∧ a ≠ b

def noChord :=
  ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    (∀ v ∈ e, rimVertex L v) → BoundaryEdge L e

def definition_4_16 (T : Triangulation I V X) :=
  (∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
    BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j}) ∧
  (∀ v, (incident T.labels v).Nonempty →
    cyclicStar T.labels v ∨ openStar T.labels v) ∧
  noChord T.labels
abbrev TriangulatedSurfaceWithBoundary := @definition_4_16

theorem figure_4_59 (T : Triangulation I V X) {e : Finset V} (he : e.card = 2)
    (h : (edgeStar T.labels e).Nonempty) (h₁ : ¬ BoundaryEdge T.labels e)
    (h₂ : ∀ v ∈ e, rimVertex T.labels v) : ¬ TriangulatedSurfaceWithBoundary T :=
  fun ht => h₁ (ht.2.2 e he h h₂)
abbrev InteriorBoundaryChordForbidden := @figure_4_59

theorem p093_l12 (T : Triangulation I V X) (h : TriangulatedSurfaceWithBoundary T)
    {a b : V} (ha : rimVertex T.labels a) (hb : rimVertex T.labels b) (hne : a ≠ b)
    (he : (edgeStar T.labels {a,b}).Nonempty) : BoundaryEdge T.labels {a,b} := by
  apply h.2.2 _ (by simp [hne]) he
  simp [ha,hb]
abbrev ExistingEdgeBetweenRimVerticesIsExposed := @p093_l12

/-- In the face-poset subdivision the new vertices lying on an old
boundary edge are its endpoints and its barycenter. -/
def rimFlagVertex (s : Finset V) := ∃ e, BoundaryEdge L e ∧ s ⊆ e

theorem p093_l17_chords {s t : Finset V} (h : s ⊆ t ∨ t ⊆ s)
    (hs : rimFlagVertex L s) (ht : rimFlagVertex L t) :
    ∃ e, BoundaryEdge L e ∧ s ⊆ e ∧ t ⊆ e := by
  obtain ⟨e,he,hse⟩ := hs
  obtain ⟨f,hf,htf⟩ := ht
  rcases h with a | a
  · exact ⟨f,hf,Finset.Subset.trans a htf,htf⟩
  · exact ⟨e,he,hse,Finset.Subset.trans a hse⟩
abbrev ComparableBoundaryFacesShareRimEdge := @p093_l17_chords

end Kinsey.TopologyOfSurfaces.Chapter04
