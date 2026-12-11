import Kaplansky.SetTheoryAndMetricSpaces.Section2_1.Exercises
import Mathlib.Order.Hom.WithTopBot
import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Examples

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_1
universe u
variable {α : Type u}

theorem exercise_7 [LinearOrder α] [Countable α] [DenselyOrdered α] [Nontrivial α] :
    (Nonempty (α ≃o ℚ) ∨ Nonempty (α ≃o WithTop ℚ) ∨
      Nonempty (α ≃o WithBot ℚ) ∨ Nonempty (α ≃o WithBot (WithTop ℚ))) ∧
    ¬ Nonempty (ℚ ≃o WithTop ℚ) ∧ ¬ Nonempty (ℚ ≃o WithBot ℚ) ∧
    ¬ Nonempty (ℚ ≃o WithBot (WithTop ℚ)) ∧
    ¬ Nonempty (WithTop ℚ ≃o WithBot ℚ) ∧
    ¬ Nonempty (WithTop ℚ ≃o WithBot (WithTop ℚ)) ∧
    ¬ Nonempty (WithBot ℚ ≃o WithBot (WithTop ℚ)) := by
  classical
  have classify (A : Type u) [LinearOrder A] [Countable A] [DenselyOrdered A]
      [NoMinOrder A] [Nonempty A] : Nonempty (A ≃o ℚ) ∨ Nonempty (A ≃o WithTop ℚ) := by
    by_cases ht : ∃ t : A, IsTop t
    · obtain ⟨t, ht⟩ := ht
      letI : Top A := ⟨t⟩
      letI : OrderTop A := ⟨ht⟩
      let B := {a : A // a ≠ ⊤}
      letI : Nonempty B := by
        obtain ⟨a, ha⟩ := exists_lt (⊤ : A)
        exact ⟨⟨a, ha.ne⟩⟩
      letI : DenselyOrdered B := ⟨by
        intro a b hab
        obtain ⟨c, hac, hcb⟩ := exists_between (show a.val < b.val from hab)
        exact ⟨⟨c, (lt_of_lt_of_le hcb le_top).ne⟩, hac, hcb⟩⟩
      letI : NoMinOrder B := ⟨by
        intro a
        obtain ⟨c, hca⟩ := exists_lt a.val
        exact ⟨⟨c, (lt_of_lt_of_le hca le_top).ne⟩, hca⟩⟩
      letI : NoMaxOrder B := ⟨by
        intro a
        obtain ⟨c, hac, hct⟩ := exists_between (lt_top_iff_ne_top.mpr a.property)
        exact ⟨⟨c, hct.ne⟩, hac⟩⟩
      obtain ⟨e⟩ := Order.iso_of_countable_dense B ℚ
      exact Or.inr ⟨WithTop.subtypeOrderIso.symm.trans e.withTopCongr⟩
    · letI : NoMaxOrder A := ⟨by
        intro a
        by_contra h
        push Not at h
        exact ht ⟨a, fun b => h b⟩⟩
      exact Or.inl (Order.iso_of_countable_dense A ℚ)
  have hc : Nonempty (α ≃o ℚ) ∨ Nonempty (α ≃o WithTop ℚ) ∨
      Nonempty (α ≃o WithBot ℚ) ∨ Nonempty (α ≃o WithBot (WithTop ℚ)) := by
    by_cases hb : ∃ b : α, IsBot b
    · obtain ⟨b, hb⟩ := hb
      letI : Bot α := ⟨b⟩
      letI : OrderBot α := ⟨hb⟩
      let B := {a : α // a ≠ ⊥}
      letI : Nonempty B := by
        obtain ⟨a, ha⟩ := exists_ne (⊥ : α)
        exact ⟨⟨a, ha⟩⟩
      letI : DenselyOrdered B := ⟨by
        intro a c hac
        obtain ⟨d, had, hdc⟩ := exists_between (show a.val < c.val from hac)
        exact ⟨⟨d, (lt_of_le_of_lt bot_le had).ne.symm⟩, had, hdc⟩⟩
      letI : NoMinOrder B := ⟨by
        intro a
        obtain ⟨c, hbc, hca⟩ := exists_between (bot_lt_iff_ne_bot.mpr a.property)
        exact ⟨⟨c, hbc.ne.symm⟩, hca⟩⟩
      rcases classify B with h | h
      · obtain ⟨e⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨WithBot.subtypeOrderIso.symm.trans e.withBotCongr⟩))
      · obtain ⟨e⟩ := h
        exact Or.inr (Or.inr (Or.inr ⟨WithBot.subtypeOrderIso.symm.trans e.withBotCongr⟩))
    · letI : NoMinOrder α := ⟨by
        intro a
        by_contra h
        push Not at h
        exact hb ⟨a, fun b => h b⟩⟩
      rcases classify α with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have noBot (A B : Type) [LinearOrder A] [NoMinOrder A] [LinearOrder B] [OrderBot B] :
      ¬ Nonempty (A ≃o B) := by
    rintro ⟨e⟩
    obtain ⟨a, ha⟩ := exists_lt (e.symm ⊥)
    have h := e.strictMono ha
    simp at h
  have noTop (A B : Type) [LinearOrder A] [NoMaxOrder A] [LinearOrder B] [OrderTop B] :
      ¬ Nonempty (A ≃o B) := by
    rintro ⟨e⟩
    obtain ⟨a, ha⟩ := exists_gt (e.symm ⊤)
    have h := e.strictMono ha
    simp at h
  exact ⟨hc, noTop _ _, noBot _ _, noBot _ _, noBot _ _, noBot _ _, noTop _ _⟩
abbrev FourCountableDenseOrderTypes := @exercise_7

theorem exercise_8 [LinearOrder α] [Countable α] : Nonempty (α ↪o ℚ) :=
  Order.embedding_from_countable_to_dense α ℚ
abbrev CountableOrderEmbedsInRationals := @exercise_8

theorem exercise_9 [LinearOrder α] [DenselyOrdered α] [Nontrivial α]
    (hcomplete : ∀ S : Set α, S.Countable → S.Nonempty → BddAbove S → ∃ a, IsLUB S a) :
    ¬ Countable α := by
  intro hc
  letI := hc
  obtain ⟨a, b, hab⟩ := exists_pair_lt α
  letI : Nonempty (Set.Ioo a b) := Set.nonempty_Ioo_subtype hab
  obtain ⟨e⟩ := Order.iso_of_countable_dense ℚ (Set.Ioo a b)
  let S : Set ℚ := {r | 0 ≤ r ∧ r ≤ 2 ∧ r ^ 2 < 2}
  let f : ℚ → α := fun r => (e r).val
  have hzero : (0 : ℚ) ∈ S := by norm_num [S]
  have hnon : (f '' S).Nonempty := ⟨f 0, ⟨0, hzero, rfl⟩⟩
  have hbound : f 2 ∈ upperBounds (f '' S) := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.monotone hq.2.1
  obtain ⟨z, hz⟩ := hcomplete (f '' S) ((Set.to_countable S).image f) hnon ⟨f 2, hbound⟩
  have hzmem : z ∈ Set.Ioo a b :=
    ⟨lt_of_lt_of_le (e 0).property.1 (hz.1 ⟨0, hzero, rfl⟩),
      lt_of_le_of_lt (hz.2 hbound) (e 2).property.2⟩
  apply Section1_3.boundedRationalIntervalNotComplete.2.2
  refine ⟨e.symm ⟨z, hzmem⟩, ?_, ?_⟩
  · intro q hq
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact hz.1 ⟨q, hq, rfl⟩
  · intro q hq
    apply e.le_iff_le.mp
    have hqbound : f q ∈ upperBounds (f '' S) := by
      rintro _ ⟨r, hr, rfl⟩
      exact e.monotone (hq hr)
    rw [e.apply_symm_apply]
    exact hz.2 hqbound
abbrev ConditionallyCompleteDenseOrderUncountable := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section2_1
