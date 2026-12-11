import Halmos.NaiveSetTheory.Section18.Similarity

namespace Halmos.NaiveSetTheory.Section18
universe u v
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
variable [WellFoundedLT α] [WellFoundedLT β]

open scoped Classical in
noncomputable def definition_P081L020 [Nonempty β] : SequenceFunction α β :=
  fun a t => if h : {b | ∀ c : Set.Iio a, t c < b}.Nonempty then
    wellFounded_lt.min _ h
  else wellFounded_lt.min Set.univ Set.univ_nonempty
noncomputable abbrev ComparisonSequenceRule := @definition_P081L020

theorem ComparisonRuleAtSimilarity [Nonempty β] (e : α ≃o β) (a : α) :
    ComparisonSequenceRule a (PredecessorRestrictionNotation e a) = e a := by
  have h : {b | ∀ c : Set.Iio a, e c < b}.Nonempty :=
    ⟨e a, fun c => e.strictMono c.property⟩
  unfold ComparisonSequenceRule definition_P081L020
  dsimp only [PredecessorRestrictionNotation, notation_P078L017, Set.restrict]
  rw [dif_pos h]
  apply le_antisymm
  · exact le_of_not_gt (wellFounded_lt.not_lt_min {b | ∀ c : Set.Iio a, e c < b} (show e a ∈ {b | ∀ c : Set.Iio a, e c < b} from fun c => e.strictMono c.property))
  · by_contra hn
    have ht : wellFounded_lt.min {b | ∀ c : Set.Iio a, e c < b} h < e a := lt_of_not_ge hn
    have hm := wellFounded_lt.min_mem _ h
    have hc : e.symm (wellFounded_lt.min {b | ∀ c : Set.Iio a, e c < b} h) < a :=
      by simpa only [e.symm_apply_apply] using e.symm.strictMono ht
    have hh := hm ⟨_,hc⟩
    simpa using hh

theorem SimilarityOfNoPrincipal
    (hα : ∀ b : β, ¬ Nonempty (α ≃o Set.Iio b))
    (hβ : ∀ a : α, ¬ Nonempty (β ≃o Set.Iio a)) : Nonempty (α ≃o β) := by
  rcases InitialSeg.total ((· < ·) : α → α → Prop) ((· < ·) : β → β → Prop) with f | f
  · rcases f.principalSumRelIso with p | e
    · exact False.elim (hα p.top ⟨p.orderIsoIio⟩)
    · exact ⟨OrderIso.ofRelIsoLT e⟩
  · rcases f.principalSumRelIso with p | e
    · exact False.elim (hβ p.top ⟨p.orderIsoIio⟩)
    · exact ⟨(OrderIso.ofRelIsoLT e).symm⟩

theorem ComparisonSolutionIsSimilarity [Nonempty β]
    (hα : ∀ b : β, ¬ Nonempty (α ≃o Set.Iio b))
    (hβ : ∀ a : α, ¬ Nonempty (β ≃o Set.Iio a)) :
    ∃ e : α ≃o β, RecursionSolution (ComparisonSequenceRule (α := α) (β := β)) = e := by
  obtain ⟨e⟩ := SimilarityOfNoPrincipal hα hβ
  exact ⟨e, TransfiniteRecursionUnique _ _ _ (RecursionSolutionEquation _)
    (fun a => (ComparisonRuleAtSimilarity e a).symm)⟩

def SimilarityOnSegments (e : α ≃o β) (a : α) : Set.Iio a ≃o Set.Iio (e a) where
  toFun b := ⟨e b,e.strictMono b.property⟩
  invFun b := ⟨e.symm b, by simpa using e.symm.strictMono b.property⟩
  left_inv b := by apply Subtype.ext; exact e.symm_apply_apply b
  right_inv b := by apply Subtype.ext; exact e.apply_symm_apply b
  map_rel_iff' := e.le_iff_le

theorem theorem_P081L025 [Nonempty α] [Nonempty β]
    (hα : ∀ b : β, ¬ Nonempty (α ≃o Set.Iio b))
    (hβ : ∀ a : α, ¬ Nonempty (β ≃o Set.Iio a)) (a : α) :
    ∃ e : Set.Iio a ≃o Set.Iio (RecursionSolution (ComparisonSequenceRule (α := α) (β := β)) a),
      ∀ b, (e b).val = RecursionSolution (ComparisonSequenceRule (α := α) (β := β)) b := by
  obtain ⟨e,he⟩ := ComparisonSolutionIsSimilarity hα hβ
  rw [he]
  exact ⟨SimilarityOnSegments e a, fun _ => rfl⟩
abbrev ComparisonRecursionMatchesSegments := @theorem_P081L025

theorem prose_candidate_P081L026 [Nonempty α] [Nonempty β]
    (hα : ∀ b : β, ¬ Nonempty (α ≃o Set.Iio b))
    (hβ : ∀ a : α, ¬ Nonempty (β ≃o Set.Iio a)) :
    ∃ e : α ≃o β, ∀ a, e a = RecursionSolution (ComparisonSequenceRule (α := α) (β := β)) a := by
  obtain ⟨e,he⟩ := ComparisonSolutionIsSimilarity hα hβ
  exact ⟨e, fun a => congrFun he.symm a⟩
abbrev ComparisonRecursionOnto := @prose_candidate_P081L026

theorem theorem_P081L014 : Nonempty (α ≃o β) ∨
    (∃ b : β, Nonempty (α ≃o Set.Iio b)) ∨ (∃ a : α, Nonempty (β ≃o Set.Iio a)) := by
  classical
  by_cases hα : ∃ b : β, Nonempty (α ≃o Set.Iio b)
  · exact Or.inr (Or.inl hα)
  by_cases hβ : ∃ a : α, Nonempty (β ≃o Set.Iio a)
  · exact Or.inr (Or.inr hβ)
  exact Or.inl (SimilarityOfNoPrincipal (fun b hb => hα ⟨b,hb⟩) (fun a ha => hβ ⟨a,ha⟩))
abbrev WellOrderComparability := @theorem_P081L014

end Halmos.NaiveSetTheory.Section18
