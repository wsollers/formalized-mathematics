import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.EReal.Operations

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter
variable {X : Type*} {C : Set (Set X)} {A B : Set X} {φ : Set X → EReal}

open scoped Function

theorem notation_11_sets (A B : Set X) :
    (∀ x, x ∈ A \ B ↔ x ∈ A ∧ x ∉ B) ∧ (Disjoint A B ↔ A ∩ B = ∅) :=
  ⟨fun _ => Iff.rfl,disjoint_iff_inter_eq_empty⟩
noncomputable abbrev SetDifferenceConvention := @notation_11_sets

def definition_11_1 (C : Set (Set X)) :=
  ∀ ⦃A B⦄, A ∈ C → B ∈ C → A ∪ B ∈ C ∧ A \ B ∈ C
noncomputable abbrev RingOfSets := @definition_11_1
local notation "R" => definition_11_1

theorem helper_ring (h : R C) (m : C.Nonempty) : IsSetRing C := by
  obtain ⟨A,a⟩ := m
  exact ⟨by simpa using (h a a).2,fun _ _ u v => (h u v).1,fun _ _ u v => (h u v).2⟩
noncomputable abbrev NonemptyRingBridge := @helper_ring

theorem definition_11_1_inter (h : R C) (a : A ∈ C) (b : B ∈ C) :
    A ∩ B = A \ (A \ B) ∧ A ∩ B ∈ C :=
  ⟨by ext; simp,(helper_ring h ⟨A,a⟩).inter_mem a b⟩
noncomputable abbrev RingIntersection := @definition_11_1_inter

def definition_11_1_sigma (C : Set (Set X)) :=
  R C ∧ ∀ s : ℕ → Set X, (∀ n, s n ∈ C) → (⋃ n, s n) ∈ C
noncomputable abbrev SigmaRingOfSets := @definition_11_1_sigma

theorem definition_11_1_iInter (h : definition_11_1_sigma C) {s : ℕ → Set X}
    (a : ∀ n, s n ∈ C) :
    (⋂ n, s n) = s 0 \ (⋃ n, s 0 \ s n) ∧ (⋂ n, s n) ∈ C := by
  have e : (⋂ n, s n) = s 0 \ (⋃ n, s 0 \ s n) := by
    ext x; simp only [mem_iInter,Set.mem_sdiff,mem_iUnion]
    exact ⟨fun u => ⟨u 0,fun ⟨n,_,p⟩ => p (u n)⟩,fun ⟨b,l⟩ n => Classical.byContradiction fun r => l ⟨n,b,r⟩⟩
  exact ⟨e,e.symm ▸ (h.1 (a 0) (h.2 _ fun n => (h.1 (a 0) (a n)).2)).2⟩
noncomputable abbrev SigmaRingIntersection := @definition_11_1_iInter

def definition_11_2 (C : Set (Set X)) (φ : Set X → EReal) :=
  (∃ A ∈ C, ∃ x : ℝ, φ A = x) ∧
  ((∀ A ∈ C, φ A ≠ ⊥) ∨ (∀ A ∈ C, φ A ≠ ⊤))
noncomputable abbrev SetFunction := @definition_11_2

def definition_11_2_add (C : Set (Set X)) (φ : Set X → EReal) :=
  ∀ ⦃A B⦄, A ∈ C → B ∈ C → Disjoint A B → φ (A ∪ B) = φ A + φ B
noncomputable abbrev AdditiveOnRing := @definition_11_2_add

def definition_11_2_countable (C : Set (Set X)) (φ : Set X → EReal) :=
  ∀ s : ℕ → Set X, (∀ n, s n ∈ C) → Pairwise (Disjoint on s) → (⋃ n, s n) ∈ C →
    Tendsto (fun n => ∑ i ∈ Finset.range n, φ (s i)) atTop (𝓝 (φ (⋃ n, s n)))
noncomputable abbrev CountablyAdditiveOnRing := @definition_11_2_countable

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
