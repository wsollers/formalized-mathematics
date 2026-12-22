import Mathlib.GroupTheory.Finiteness
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.GroupTheory.Perm.Sign

namespace Schroder.OrderedSets.AppendixA

open CategoryTheory

abbrev definition_A_2 := ChainComplex AddCommGrpCat.{0} ℤ
abbrev IntegralChainComplex := definition_A_2

def definition_A_3 {q : ℕ} {V : Type*} (a b : Fin (q + 1) ≃ V) : Prop :=
  Equiv.Perm.sign (a.trans b.symm) = 1
abbrev SameOrientation := @definition_A_3

abbrev definition_A_5 (C D : definition_A_2) := C ⟶ D
abbrev IntegralChainMap := definition_A_5

theorem p368_l79 {C D : definition_A_2} (f : C ⟶ D) (q : ℤ) :
    f.f q ≫ D.d q (q - 1) = C.d q (q - 1) ≫ f.f (q - 1) := f.comm _ _
abbrev BoundaryNaturality := @p368_l79

-- The family of traces is the input here; the trace construction is separate.
def definition_A_7_sum (tr : ℕ → ℤ) (support : Finset ℕ)
    (_h : ∀ q, tr q ≠ 0 → q ∈ support) : ℤ := ∑ q ∈ support, (-1 : ℤ) ^ q * tr q
abbrev AlternatingTraceSum := definition_A_7_sum

theorem p370_l13 (tr : ℕ → ℤ) (s : Finset ℕ) (hs : ∀ q, tr q ≠ 0 → q ∈ s)
    (h : definition_A_7_sum tr s hs ≠ 0) : ∃ q ∈ s, tr q ≠ 0 := by
  by_contra n
  apply h
  apply Finset.sum_eq_zero
  intro q hq
  have eq : tr q = 0 := by
    by_contra ne
    exact n ⟨q, hq, ne⟩
  rw [eq, mul_zero]
abbrev NonzeroTraceComponent := @p370_l13

noncomputable abbrev definition_A_9 (C : definition_A_2) (q : ℤ) := C.homology q
noncomputable abbrev IntegralHomology := definition_A_9

theorem lemma_A_10_boundary (C : definition_A_2) (q : ℤ) :
    C.toCycles (q + 1) q ≫ C.homologyπ q = 0 := C.toCycles_comp_homologyπ _ _
abbrev BoundariesHaveZeroClass := lemma_A_10_boundary

theorem lemma_A_11_naturality {C D : definition_A_2} (f : C ⟶ D) (q : ℤ) :
    C.homologyπ q ≫ HomologicalComplex.homologyMap f q =
    HomologicalComplex.cyclesMap f q ≫ D.homologyπ q :=
  HomologicalComplex.homologyπ_naturality f q
abbrev InducedMapOnClasses := @lemma_A_11_naturality

def definition_A_15 (C : definition_A_2) : Prop :=
  Nonempty (C.homology 0 ≅ AddCommGrpCat.of ℤ) ∧ ∀ q : ℤ, q ≠ 0 → Limits.IsZero (C.homology q)
abbrev UnreducedAcyclic := definition_A_15

theorem lemma_A_20_neighbor {V : Type*} (G : SimpleGraph V) {v w : V} (ne : w ≠ v)
    (dom : ∀ x, x = v ∨ G.Adj v x → x = w ∨ G.Adj w x) :
    G.Adj v w ∧ ∀ x, G.Adj v x → x ≠ w → G.Adj w x := by
  have e := (dom v (.inl rfl)).resolve_left ne.symm
  exact ⟨e.symm, fun x hx nx => (dom x (.inr hx)).resolve_left nx⟩
abbrev DominatorConesOffNeighborhood := @lemma_A_20_neighbor

def p366_l16 (C : definition_A_2) : Prop :=
  {q : ℤ | ¬Limits.IsZero (C.X q)}.Finite ∧ ∀ q : ℤ, AddGroup.FG (C.X q)
abbrev FiniteChainComplex := p366_l16

noncomputable abbrev definition_A_9_cycles (C : definition_A_2) (q : ℤ) := C.cycles q
noncomputable abbrev IntegralCycles := definition_A_9_cycles

noncomputable abbrev definition_A_9_boundaries (C : definition_A_2) (q : ℤ) :=
  Limits.image (C.d (q + 1) q)
noncomputable abbrev IntegralBoundaries := definition_A_9_boundaries

def definition_A_13 {V : Type*} (S : Set (Set V)) {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, {p i.castSucc, p i.succ} ∈ S
abbrev SimplexPath := @definition_A_13

def definition_A_13_component {V : Type*} (S : Set (Set V)) (U : Set V) : Prop :=
  Maximal (fun A : Set V => A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A,
    ∃ (n : ℕ) (p : Fin (n + 1) → V), definition_A_13 S p ∧
      Set.range p ⊆ A ∧ p 0 = x ∧ p (Fin.last n) = y) U
abbrev FullConnectedComponent := @definition_A_13_component

def definition_A_13_connected {V : Type*} (S : Set (Set V)) : Prop :=
  ∃! U, definition_A_13_component S U
abbrev OneComponent := @definition_A_13_connected

end Schroder.OrderedSets.AppendixA
