import Kinsey.TopologyOfSurfaces.Chapter04.Ordering
import Kinsey.TopologyOfSurfaces.Chapter04.Boundary
import Kinsey.TopologyOfSurfaces.Chapter04.Hemispheres
import Kinsey.TopologyOfSurfaces.Chapter04.Doubled

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set
noncomputable section

/-- A sum witness records the actual disc choices and gluing, not
just a genus computed from a list of triangles. -/
inductive IteratedSum (A : Type) [TopologicalSpace A] :
    ℕ → (X : Type) → [TopologicalSpace X] → Prop
  | one {X : Type} [TopologicalSpace X] (e : X ≃ₜ A) : IteratedSum A 1 X
  | add {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (prev : IteratedSum A n X) (h : Surface X) (ha : Surface A)
      (p : Patch X) (q : Patch A) (φ : Circle ≃ₜ Circle)
      (e : Y ≃ₜ ConnectedSum h ha p q φ) : IteratedSum A (n+1) Y

def Standard (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Chapter01.Globe) ∨
    (∃ n : ℕ, 0 < n ∧ IteratedSum Torus n X) ∨
    (∃ n : ℕ, 0 < n ∧ IteratedSum ProjectivePlane n X)

def Perforated (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (t : TopologicalSpace Y), letI := t;
    ∃ (n : ℕ) (p : Fin n → Patch Y),
      Surface Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ Standard Y ∧
      Pairwise (fun i j => Disjoint (range (p i).map) (range (p j).map)) ∧
      Nonempty (X ≃ₜ ↥((⋃ i, (p i).core)ᶜ))

/-- Literal targets. Neither existence of a triangulation nor
correctness of a word reduction is an input to these propositions.
Page 65 excludes non-Hausdorff spaces from the rest of the book, so
Theorem 4.17 is read with that standing assumption. -/
def closedClassificationGoal :=
  ∀ (X : Type) [TopologicalSpace X], Surface X → CompactSpace X →
    PreconnectedSpace X → Standard X

def boundaryClassificationGoal :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → LocalManifoldWithBoundary 1 X →
    CompactSpace X → PreconnectedSpace X → Perforated X

lemma sum_nonempty {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {n : ℕ} (a : A) (h : IteratedSum A n X) : Nonempty X := by
  cases h with
  | one e => exact ⟨e.symm a⟩
  | add _ _ _ p _ _ e => exact ⟨e.symm (Quotient.mk _ (.inl (p.edge 1)))⟩

/-- The separation-of-opens convention in Chapter 3 includes the empty
space. This obstruction does not concern nonempty surfaces. -/
theorem theorem_4_14_counterexample : ¬ closedClassificationGoal := by
  intro h
  letI : TopologicalSpace Empty := ⊥
  have hs : Surface Empty := ⟨inferInstance,fun x => nomatch x⟩
  have hn : Nonempty Empty := by
    rcases h Empty hs inferInstance inferInstance with globe | torus | plane
    · obtain ⟨e⟩ := globe
      exact ⟨e.symm (Chapter01.equator 1)⟩
    · obtain ⟨_,_,sum⟩ := torus
      exact sum_nonempty (1,1) sum
    · obtain ⟨_,_,sum⟩ := plane
      exact sum_nonempty (project (Chapter01.rim 1)) sum
  exact hn.elim fun x => nomatch x
abbrev EmptySpaceObstructsLiteralClosedClassification := theorem_4_14_counterexample

/-- The standing Hausdorff assumption cannot be dropped: a nonempty
compact example with full charts at every point need not embed into any
standard model. This is not an exception to Theorem 4.17. -/
theorem theorem_4_17_local :
    ¬ ∀ (X : Type) [TopologicalSpace X], LocalManifoldWithBoundary 1 X →
      CompactSpace X → PreconnectedSpace X → Perforated X := by
  intro h
  obtain ⟨Y,t,n,p,hs,_,_,_,_,⟨e⟩⟩ :=
    h Doubled (fun x => Or.inl (p070_l21.1 x)) Doubled.compact Doubled.connected
  letI := t
  letI : T2Space Y := hs.1
  exact p070_l21.2 e.symm.t2Space
abbrev SeparationNeededForBoundaryClassification := theorem_4_17_local

theorem p085_l22 {X I V : Type*} [TopologicalSpace X] [DecidableEq V]
    (hx : Surface X) (hc : CompactSpace X) (h : PreconnectedSpace X)
    (T : Triangulation I V X) (hs : TriangulatedSurface T) :
    Finite I ∧ OrderedByEdges T.labels := by
  letI : T2Space X := hx.1
  letI : Finite I := (theorem_4_12 T).mp hc
  exact ⟨inferInstance,(theorem_4_13_corrected T hs).mp h⟩
abbrev FiniteGrowthFromCompactConnectedSurface := @p085_l22

end
end Kinsey.TopologyOfSurfaces.Chapter04
