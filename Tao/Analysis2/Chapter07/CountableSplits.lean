import Tao.Analysis2.Chapter07.FiniteSplits
import Mathlib.Algebra.Order.Disjointed

/-! Lemmas 7.4.8–9, PDFs 172–174. Use the supremum over finite
partial unions. For countable families this is the same as using
the successive initial segments of a numbering. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ} {J : Type} [Countable J] {E : J → Set (Coordinates n)}

theorem p173_l14 (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E))
    (A : Set (Coordinates n)) :
    outer (A ∩ ⋃ j, E j) ≤ ⨆ S : Finset J, outer (A ∩ ⋃ j ∈ S, E j) := by
  rw [inter_iUnion]
  refine (lemma_7_2_5_x _).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun S => le_iSup_of_le S (finiteSplit A hm hd S).symm.le

abbrev FiniteSplitSupremum := @p173_l14

theorem p173_l38 (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E)) :
    Lebesgue (⋃ j, E j) := by
  apply lebesgueCriterion
  intro A
  refine (add_le_add (p173_l14 hm hd A) le_rfl).trans ?_
  rw [ENNReal.iSup_add]
  apply iSup_le
  intro S
  have hs : (⋃ j ∈ S, E j) ⊆ ⋃ j, E j :=
    iUnion_subset fun j => iUnion_subset fun _ => subset_iUnion E j
  have h := lemma_7_2_5_vii (sdiff_subset_sdiff (Subset.rfl (s := A)) hs)
  exact (add_le_add le_rfl h).trans_eq ((measurableFinite E hm S).1 A).symm

abbrev MeasurableDisjointUnion := @p173_l38

omit [Countable J] in
theorem p174_l19 (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E)) :
    (∑' j, outer (E j)) ≤ outer (⋃ j, E j) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hs : (⋃ j ∈ S, E j) ⊆ ⋃ j, E j :=
    iUnion_subset fun j => iUnion_subset fun _ => subset_iUnion E j
  have he : outer (⋃ j ∈ S, E j) = ∑ j ∈ S, outer (E j) := by
    simpa using finiteSplit univ hm hd S
  exact he.symm.trans_le (lemma_7_2_5_vii hs)

abbrev LowerBoundByFiniteSums := @p174_l19

theorem lemma_7_4_8 (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E)) :
    Lebesgue (⋃ j, E j) ∧ outer (⋃ j, E j) = ∑' j, outer (E j) :=
  ⟨p173_l38 hm hd,le_antisymm (lemma_7_2_5_x E) (p174_l19 hm hd)⟩

abbrev CountableMeasurableAdditivity := @lemma_7_4_8

theorem p176_l13 (hm : ∀ j, Lebesgue (E j)) : Lebesgue (⋃ j, E j) := by
  classical
  obtain ⟨r,hr⟩ := exists_injective_nat J
  let F (N : ℕ) := ⋃ i : {i // r i < N}, E i
  have hF (N) : Lebesgue (F N) := by
    let f : {i // r i < N} → Fin N := fun i => ⟨r i.val,i.property⟩
    letI : Finite {i // r i < N} :=
      Finite.of_injective f fun _ _ he => Subtype.ext (hr (congrArg Fin.val he))
    exact (lemma_7_4_4_d (fun i : {i // r i < N} => E i) fun i => hm i).1
  have mono : Monotone F := by
    intro a b hab x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val,i.property.trans_le hab⟩,hi⟩
  have hd (N) : Lebesgue (disjointed F N) := by
    cases N with
    | zero => simpa only [disjointed_zero] using hF 0
    | succ k =>
      rw [mono.disjointed_add_one]
      exact measurableDifference (hF _) (hF _)
  have he : (⋃ N, F N) = ⋃ i, E i := by
    refine Subset.antisymm (iUnion_subset fun N => iUnion_subset fun i => subset_iUnion E i) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨r i + 1,mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_self _⟩,hi⟩⟩
  have h := (lemma_7_4_8 hd (disjoint_disjointed F)).1
  rwa [iUnion_disjointed,he] at h

abbrev MeasurableBySuccessiveDifferences := @p176_l13

theorem lemma_7_4_9 (hm : ∀ j, Lebesgue (E j)) :
    Lebesgue (⋃ j, E j) ∧ Lebesgue (⋂ j, E j) := by
  refine ⟨p176_l13 hm,?_⟩
  simpa [compl_iUnion] using lemma_7_4_4_a
    (p176_l13 (E := fun j => (E j)ᶜ) fun j => lemma_7_4_4_a (hm j))

abbrev MeasurableCountableOperations := @lemma_7_4_9
abbrev exercise_7_4_8 := @lemma_7_4_9
abbrev VerifySigmaAlgebra := @exercise_7_4_8

end

end Tao.Analysis2.Chapter07
