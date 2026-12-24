import Tao.Analysis2.Chapter07.MeasurableOperations

/-! Lemma 7.4.5 and Corollary 7.4.7, PDF 172.
Apply the splitting identity to the first piece of the union. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ} {J : Type}

theorem finiteSplit (A : Set (Coordinates n)) {E : J → Set (Coordinates n)}
    (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E)) (F : Finset J) :
    outer (A ∩ ⋃ j ∈ F, E j) = ∑ j ∈ F, outer (A ∩ E j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [lemma_7_2_5_v]
  | @insert i F hi ih =>
    let S := ⋃ j ∈ F, E j
    have h : Disjoint (E i) S := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => hd ?_
      exact fun he => hi (he.symm ▸ hj)
    have hi' : (A ∩ (E i ∪ S)) ∩ E i = A ∩ E i := by tauto_set
    have hs : (A ∩ (E i ∪ S)) \ E i = A ∩ S := by
      apply Subset.antisymm
      · exact fun _ hx => ⟨hx.1.1,hx.1.2.resolve_left hx.2⟩
      · exact fun _ hx => ⟨⟨hx.1,.inr hx.2⟩,fun he => disjoint_left.mp h he hx.2⟩
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi,← ih,hm i _,hi',hs]

theorem lemma_7_4_5 [Fintype J] {E : J → Set (Coordinates n)}
    (hm : ∀ j, Lebesgue (E j)) (hd : Pairwise (Disjoint on E)) :
    (∀ A, outer (A ∩ ⋃ j, E j) = ∑ j, outer (A ∩ E j)) ∧
    outer (⋃ j, E j) = ∑ j, outer (E j) := by
  have h (A) : outer (A ∩ ⋃ j, E j) = ∑ j, outer (A ∩ E j) := by
    simpa using finiteSplit A hm hd Finset.univ
  exact ⟨h,by simpa using h univ⟩

abbrev FiniteMeasurableSplits := @lemma_7_4_5
abbrev exercise_7_4_6 := @lemma_7_4_5
abbrev VerifyFiniteAdditivity := @exercise_7_4_6

theorem corollary_7_4_7 {A B : Set (Coordinates n)} (ha : Lebesgue A)
    (hb : Lebesgue B) (hs : A ⊆ B) :
    Lebesgue (B \ A) ∧ outer (B \ A) + outer A = outer B := by
  have h := measurableDifference hb ha
  let E (b : Bool) := cond b (B \ A) A
  have hm : ∀ b, Lebesgue (E b) := fun b => Bool.casesOn b ha h
  have hd : Pairwise (Disjoint on E) := pairwise_on_bool.mpr disjoint_sdiff_self_right.symm
  have he := (lemma_7_4_5 hm hd).2
  rw [Fintype.sum_bool] at he
  have hu : (⋃ b, E b) = B := by
    change (⋃ b : Bool, cond b (B \ A) A) = B
    rw [← union_eq_iUnion,union_comm,union_sdiff_cancel hs]
  rw [hu] at he
  exact ⟨h,he.symm⟩

abbrev MeasurableDifferenceSum := @corollary_7_4_7
abbrev exercise_7_4_7 := @corollary_7_4_7
abbrev VerifyDifferenceSum := @exercise_7_4_7

end

end Tao.Analysis2.Chapter07
