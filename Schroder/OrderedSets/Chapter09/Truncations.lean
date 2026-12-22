import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs
import Schroder.OrderedSets.Chapter06.Graphs
import Mathlib.Topology.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Schroder.OrderedSets.Chapter08.Lattices

namespace Schroder.OrderedSets.Chapter09

open Set Chapter08 Chapter06
variable {V W P : Type*}

def definition_9_1 (P : Type*) [PartialOrder P] : Prop :=
  (∀ x y : P, BddAbove {x,y} → ∃ s, IsLUB {x,y} s) ∧
  (∀ x y : P, BddBelow {x,y} → ∃ i, IsGLB {x,y} i)
abbrev TruncatedLattice := @definition_9_1

theorem example_9_5_1 (L : Type*) [Lattice L] : definition_9_1 L :=
  ⟨fun a b _ => ⟨a ⊔ b, isLUB_pair⟩, fun a b _ => ⟨a ⊓ b, isGLB_pair⟩⟩
abbrev LatticesAreTruncated := example_9_5_1

theorem example_9_5_2 (L : Type*) [CompleteLattice L] : definition_8_16 L :=
  fun A _ _ => ⟨sSup A, isLUB_sSup A⟩
abbrev CompleteImpliesConditional := example_9_5_2

def definition_9_11 (S : Set (Set V)) : Prop :=
  (∀ A ∈ S, A.Nonempty) ∧ (∀ v, {v} ∈ S) ∧ ∀ A ∈ S, ∀ B ⊆ A, B.Nonempty → B ∈ S
abbrev FaceFamily := @definition_9_11

def definition_9_12 (S : Set (Set V)) (A : Set V) (q : ℕ) : Prop :=
  A ∈ S ∧ Nat.card A = q + 1
abbrev SimplexOfDimension := @definition_9_12

theorem exercise_9_13 {S : Set (Set V)} (h : definition_9_11 S) : definition_9_1 S := by
  constructor
  · rintro x y ⟨z, hz⟩
    have xz : x.val ⊆ z.val := hz (show x ∈ ({x,y} : Set S) by simp)
    have yz : y.val ⊆ z.val := hz (show y ∈ ({x,y} : Set S) by simp)
    let u : S := ⟨x.val ∪ y.val, h.2.2 z z.property _ (union_subset xz yz)
      ((h.1 x x.property).mono subset_union_left)⟩
    refine ⟨u, ?_, ?_⟩
    · intro a ha
      rcases show a = x ∨ a = y from ha with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    · intro v hv
      exact union_subset (show x.val ⊆ v.val from hv (by simp)) (show y.val ⊆ v.val from hv (by simp))
  · rintro x y ⟨z, hz⟩
    have zx : z.val ⊆ x.val := hz (show x ∈ ({x,y} : Set S) by simp)
    have zy : z.val ⊆ y.val := hz (show y ∈ ({x,y} : Set S) by simp)
    let l : S := ⟨x.val ∩ y.val, h.2.2 x x.property _ inter_subset_left
      ((h.1 z z.property).mono (subset_inter zx zy))⟩
    refine ⟨l, ?_, ?_⟩
    · intro a ha
      rcases show a = x ∨ a = y from ha with rfl | rfl
      · exact inter_subset_left
      · exact inter_subset_right
    · intro v hv
      exact subset_inter (show v.val ⊆ x.val from hv (by simp)) (show v.val ⊆ y.val from hv (by simp))
abbrev FaceLatticeIsTruncated := @exercise_9_13

def definition_9_16 (S : Set (Set V)) (T : Set (Set W)) (f : V → W) : Prop :=
  ∀ A ∈ S, f '' A ∈ T
abbrev SimplicialMap := @definition_9_16

def definition_9_17 (S : Set (Set V)) : Prop :=
  ∀ f : V → V, definition_9_16 S S f → ∃ A ∈ S, f '' A = A
abbrev FixedSimplexProperty := @definition_9_17

def p245_l33 (S : Set (Set V)) : Prop :=
  ∀ f : V → V, definition_9_16 S S f → ∃ A ∈ S, f '' A ⊆ A
abbrev InvariantSimplexProperty := @p245_l33

def definition_9_31 (S : Set (Set V)) (A : Set V) := {B ∈ S | A ∪ B ∈ S ∧ A ∩ B = ∅}
abbrev LinkFaces := @definition_9_31

def definition_9_33 (S : Set (Set V)) (U : Set V) := {A ∈ S | A ⊆ U}
abbrev FullSubcomplex := @definition_9_33

abbrev definition_9_41 {L : Type*} [Lattice L] [BoundedOrder L] (x y : L) := IsCompl x y
abbrev LatticeComplements := @definition_9_41

theorem lemma_9_6_1 [PartialOrder P] {A : Set P} {s x : P} (h : IsLUB A s) (ne : s ≠ x)
    (ha : x ∉ A) : IsLUB {a : {y : P // y ≠ x} | a.val ∈ A} ⟨s, ne⟩ := by
  refine ⟨fun _ e => h.1 e, ?_⟩
  intro v hv
  apply h.2
  intro a ea
  have na : a ≠ x := fun eq => ha (eq ▸ ea)
  exact hv (show (⟨a, na⟩ : {y : P // y ≠ x}) ∈ {z | z.val ∈ A} from ea)
abbrev JoinSurvivesOtherDeletion := @lemma_9_6_1

def definition_9_24 (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ∑ i, (x i)^2 = 1}
abbrev UnitSphere := definition_9_24

theorem exercise_9_25 [TopologicalSpace V]
    (h : ∀ f : V → V, Continuous f → ∃ x, f x = x)
    (r : V → V) (hr : Continuous r) (hi : ∀ x, r (r x) = r x)
    (f : range r → range r) (hf : Continuous f) : ∃ x, f x = x := by
  let q : V → range r := fun x => ⟨r x, x, rfl⟩
  have hq : Continuous q := hr.subtype_mk (fun x => ⟨x, rfl⟩)
  have eq : ∀ a : range r, q a = a := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (hi y)
  obtain ⟨x, hx⟩ := h (fun x => (f (q x) : V)) (hf.comp hq).subtype_val
  exact ⟨q x, (eq (f (q x))).symm.trans (congrArg q hx)⟩
abbrev ContinuousRetractsInheritFixedPoints := @exercise_9_25

theorem p245_l35 {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    definition_6_1 (definition_6_6 P) (definition_6_6 P) f := by
  intro x y edge
  by_cases eq : f x = f y
  · exact .inl eq
  · exact .inr ⟨eq, edge.2.imp (fun e => hf e) (fun e => hf e)⟩
abbrev MonotoneMapsAreSimplicial := @p245_l35

theorem example_9_13 (G : SimpleGraph V) :
    definition_9_11 {A : Set V | Chapter05.definition_5_24 G A} := by
  refine ⟨fun _ h => h.1, fun v => ⟨⟨v, rfl⟩, SimpleGraph.isClique_singleton v⟩, ?_⟩
  exact fun _ ha _ sub ne => ⟨ne, SimpleGraph.IsClique.subset sub ha.2⟩
abbrev CliqueComplex := @example_9_13

def definition_9_14 (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, (∀ x ∈ C, IsMin x) → (∀ x ∈ C, ∀ y ∈ C, ∃ u, IsLUB {x, y} u) → ∃ v, IsLUB C v
abbrev CliqueCondition := @definition_9_14

def definition_9_18 {Q : Set (Set V)} (f : Q → Q) : Prop :=
  ∀ A : Set Q, ∀ h : (⋃ a ∈ A, a.val) ∈ Q,
    (f ⟨⋃ a ∈ A, a.val, h⟩).val = ⋃ a ∈ A, (f a).val
abbrev PreservesExistingUnions := @definition_9_18

def definition_9_23 [Fintype V] (S : Set (Set V)) : Set (EuclideanSpace ℝ V) :=
  {a | (∀ v, a v ∈ Icc (0 : ℝ) 1) ∧ {v | a v ≠ 0} ∈ S ∧ ∑ v, a v = 1}
abbrev GeometricRealization := @definition_9_23

def definition_9_26 [Fintype V] (S : Set (Set V)) (n : ℕ) : Prop :=
  Nonempty ((definition_9_23 S) ≃ₜ (definition_9_24 n))
abbrev TriangulatesSphere := @definition_9_26

theorem example_9_13_chains [PartialOrder P] (A : Set P) :
    Chapter05.definition_5_24 (definition_6_6 P) A ↔ A.Nonempty ∧ IsChain (· ≤ ·) A := by
  constructor
  · exact fun h => ⟨h.1, fun _ hx _ hy ne => (h.2 hx hy ne).2⟩
  · exact fun h => ⟨h.1, fun _ hx _ hy ne => ⟨ne, h.2 hx hy ne⟩⟩
abbrev ComparabilityCliquesAreChains := @example_9_13_chains

theorem lemma_9_19_1 {S : Set (Set V)} (hs : definition_9_11 S) {f : V → V}
    (hf : definition_9_16 S S f) :
    let g : S → S := fun a => ⟨f '' a.val, hf _ a.property⟩
    Monotone g ∧ definition_9_18 g ∧ ∀ a, IsMin a → IsMin (g a) := by
  intro g
  refine ⟨fun _ _ sub => image_mono sub, ?_, ?_⟩
  · intro A h
    change f '' (⋃ a ∈ A, a.val) = ⋃ a ∈ A, f '' a.val
    simp only [image_iUnion]
  · intro a ma b ba
    obtain ⟨y, hy⟩ := hs.1 b b.property
    obtain ⟨x, hx, rfl⟩ := (show b.val ⊆ f '' a.val from ba) hy
    have sub : a.val ⊆ {x} := ma (show (⟨{x}, hs.2.1 x⟩ : S) ≤ a from singleton_subset_iff.mpr hx)
    change f '' a.val ⊆ b.val
    rintro _ ⟨z, hz, rfl⟩
    have eq : z = x := sub hz
    exact eq.symm ▸ hy
abbrev SimplicialMapInducesUnionMap := @lemma_9_19_1

end Schroder.OrderedSets.Chapter09
