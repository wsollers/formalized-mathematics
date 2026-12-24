import Tao.Analysis2.Chapter07.Caratheodory
import Mathlib.Tactic.TautoSet

/-! Lemma 7.4.4(a)–(d),(f), PDF 172. For intersections and unions
use the four pieces prescribed in Exercise 7.4.4, PDF 176. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n : ℕ} {E F : Set (Coordinates n)}

theorem lemma_7_4_4_a (h : Lebesgue E) : Lebesgue Eᶜ := by
  intro A
  rw [← sdiff_eq,sdiff_compl,add_comm]
  exact h A

abbrev MeasurableComplement := @lemma_7_4_4_a

theorem translatedPoint {x y : Coordinates n} :
    y ∈ translate x E ↔ -x + y ∈ E := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa using ht
  · intro h
    exact ⟨-x+y,h,by simp⟩

theorem lemma_7_4_4_b (x : Coordinates n) (h : Lebesgue E) :
    Lebesgue (translate x E) ∧ outer (translate x E) = outer E := by
  refine ⟨?_,lemma_7_2_5_xiii x E⟩
  intro A
  have hi : translate (-x) (A ∩ translate x E) = translate (-x) A ∩ E := by
    ext
    simp only [translatedPoint,mem_inter_iff,neg_neg,neg_add_cancel_left]
  have hd : translate (-x) (A \ translate x E) = translate (-x) A \ E := by
    ext
    simp only [translatedPoint,mem_sdiff,neg_neg,neg_add_cancel_left]
  have he := h (translate (-x) A)
  rwa [← hi,← hd,lemma_7_2_5_xiii,lemma_7_2_5_xiii,lemma_7_2_5_xiii] at he

abbrev MeasurableTranslation := @lemma_7_4_4_b

theorem p176_l05 (h : Lebesgue E) (k : Lebesgue F) (A : Set (Coordinates n)) :
    outer A = outer (A ∩ E ∩ F) + outer (((A ∩ E) \ F)) +
      outer (((A ∩ F) \ E)) + outer (A \ (E ∪ F)) := by
  have h₁ : (A \ E) ∩ F = ((A ∩ F) \ E) := by tauto_set
  have h₂ : (A \ E) \ F = A \ (E ∪ F) := by tauto_set
  rw [h A,k (A ∩ E),k (A \ E),h₁,h₂,← add_assoc]

abbrev FourPieceIdentity := @p176_l05

theorem threeUnionBound (X Y Z : Set (Coordinates n)) :
    outer (X ∪ Y ∪ Z) ≤ outer X + outer Y + outer Z :=
  (outer_union _ _).trans (add_le_add_left (outer_union _ _) _)

theorem lemma_7_4_4_c (h : Lebesgue E) (k : Lebesgue F) :
    Lebesgue (E ∩ F) ∧ Lebesgue (E ∪ F) := by
  constructor
  · apply lebesgueCriterion
    intro A
    have he : A \ (E ∩ F) = ((A ∩ E) \ F) ∪ (((A ∩ F) \ E)) ∪ (A \ (E ∪ F)) := by tauto_set
    rw [p176_l05 h k A,he,← inter_assoc]
    exact (add_le_add le_rfl (threeUnionBound _ _ _)).trans_eq (by simp [add_assoc])
  · apply lebesgueCriterion
    intro A
    have he : A ∩ (E ∪ F) = A ∩ E ∩ F ∪ (((A ∩ E) \ F)) ∪ (((A ∩ F) \ E)) := by tauto_set
    rw [p176_l05 h k A,he]
    exact add_le_add (threeUnionBound _ _ _) le_rfl

abbrev MeasurablePairOperations := @lemma_7_4_4_c

theorem measurableDifference (h : Lebesgue E) (k : Lebesgue F) : Lebesgue (E \ F) := by
  rw [sdiff_eq]
  exact (lemma_7_4_4_c h (lemma_7_4_4_a k)).1

theorem measurableFinite {J : Type} (A : J → Set (Coordinates n)) (h : ∀ j, Lebesgue (A j))
    (S : Finset J) : Lebesgue (⋃ i ∈ S, A i) ∧ Lebesgue (⋂ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (p171_l33 (n := n))
  | @insert i S _ ih =>
    rw [Finset.set_biUnion_insert,Finset.set_biInter_insert]
    exact ⟨(lemma_7_4_4_c (h i) ih.1).2,(lemma_7_4_4_c (h i) ih.2).1⟩

theorem lemma_7_4_4_d {J : Type} [Finite J] (A : J → Set (Coordinates n))
    (h : ∀ j, Lebesgue (A j)) : Lebesgue (⋃ j, A j) ∧ Lebesgue (⋂ j, A j) := by
  letI := Fintype.ofFinite J
  simpa using measurableFinite A h Finset.univ

abbrev MeasurableFiniteOperations := @lemma_7_4_4_d

theorem lemma_7_4_4_f (h : outer E = 0) : Lebesgue E := by
  apply lebesgueCriterion
  intro A
  refine (add_le_add (lemma_7_2_5_vii inter_subset_right)
    (lemma_7_2_5_vii sdiff_subset)).trans ?_
  rw [h,zero_add]

abbrev OuterNullMeasurable := @lemma_7_4_4_f

end

end Tao.Analysis2.Chapter07
