import Bruckner.ElementaryRealAnalysis.Chapter04.Cousin
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Mathlib.Tactic.ByContra

/-! §5.8. The local estimates are relative to the domain, including at the
endpoints. Closed intervals in the Cousin cover are nondegenerate. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

variable {I : Set ℝ} {a b c x : ℝ} {f : ℝ → ℝ}

def p351_l04 (f : ℝ → ℝ) (a b c : ℝ) : Set (Set ℝ) :=
  {J | (∃ u v : ℝ, u < v ∧ J = Icc u v) ∧ J ⊆ Icc a b ∧
    ((∀ t ∈ J, c < f t) ∨ (∀ t ∈ J, f t < c))}

abbrev IntervalsOnOneSideOfLevel := p351_l04

theorem p351_l06 (hf : ContinuousOn f I) (hx : x ∈ I) (hne : f x ≠ c) :
    ∃ δ > 0, (∀ t ∈ I, |t - x| < δ → |f t - f x| < |f x - c|) ∧
      (c < f x → ∀ t ∈ Icc (x - δ / 2) (x + δ / 2) ∩ I, c < f t) ∧
      (f x < c → ∀ t ∈ Icc (x - δ / 2) (x + δ / 2) ∩ I, f t < c) := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.mp hf x hx |f x - c|
    (abs_pos.mpr (sub_ne_zero.mpr hne))
  simp only [Real.dist_eq] at h
  have hsmall (t : ℝ) (ht : t ∈ Icc (x - δ / 2) (x + δ / 2) ∩ I) :
      |f t - f x| < |f x - c| :=
    h t ht.2 (abs_lt.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩)
  refine ⟨δ, hδ, h, ?_, ?_⟩
  · intro hgt t ht
    have hl := (abs_lt.mp (hsmall t ht)).1
    rw [abs_of_pos (sub_pos.mpr hgt)] at hl
    linarith
  · intro hlt t ht
    have hu := (abs_lt.mp (hsmall t ht)).2
    rw [abs_of_neg (sub_neg.mpr hlt)] at hu
    linarith

abbrev HalfRadiusPreservesStrictSide := @p351_l06

theorem note_5_8_4 (hf : ContinuousOn f I) (hx : x ∈ I) (hne : f x ≠ c) :
    ∃ r > 0, (∀ t ∈ Ioo (x - r) (x + r) ∩ I, c < f t) ∨
      (∀ t ∈ Ioo (x - r) (x + r) ∩ I, f t < c) := by
  obtain ⟨δ, hδ, _, hgt, hlt⟩ := p351_l06 hf hx hne
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inr fun t ht => hlt h t ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  · exact .inl fun t ht => hgt h t ⟨Ioo_subset_Icc_self ht.1, ht.2⟩

abbrev CenteredOpenIntervalAvoidsCrossing := @note_5_8_4

theorem p351_l05 (hf : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    Chapter04.CousinCover (IntervalsOnOneSideOfLevel f a b c) a b := by
  refine ⟨fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  intro x hx
  obtain ⟨r, hr, hside⟩ := note_5_8_4 hf hx (hne x hx)
  refine ⟨r, hr, ?_⟩
  intro u v huv hsub hx' hlen
  have hs : Icc u v ⊆ Ioo (x - r) (x + r) ∩ Icc a b := by
    intro t ht
    exact ⟨⟨by linarith [hx'.2, ht.1], by linarith [hx'.1, ht.2]⟩, hsub ht⟩
  refine ⟨⟨u, v, huv, rfl⟩, hsub, ?_⟩
  exact hside.imp (fun h t ht => h t (hs ht)) (fun h t ht => h t (hs ht))

abbrev OneSidedIntervalsFormCousinCover := @p351_l05

theorem p351_l08 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    Chapter04.ContainsIntervalPartition (IntervalsOnOneSideOfLevel f a b c) a b :=
  Chapter04.lemma_4_26 hab (p351_l05 hf hne)

abbrev PartitionIntoPiecesAvoidingLevel := @p351_l08

theorem p351_l10
    (hp : Chapter04.ContainsIntervalPartition (IntervalsOnOneSideOfLevel f a b c) a b) :
    (∀ t ∈ Icc a b, c < f t) ∨ (∀ t ∈ Icc a b, f t < c) := by
  obtain ⟨n, u, hpart, hpieces⟩ := hp
  have hl (i : ℕ) (hi : i < n) : u i ∈ Icc (u i) (u (i + 1)) :=
    left_mem_Icc.mpr (hpart.2.2.2 i hi).le
  have propagate (P : ℝ → Prop) (h₀ : P (u 0))
      (step : ∀ i < n, P (u i) → ∀ t ∈ Icc (u i) (u (i + 1)), P t) :
      ∀ t ∈ Icc a b, P t := by
    have hu : ∀ i ≤ n, P (u i) := by
      intro i hi
      induction i with
      | zero => exact h₀
      | succ i ih =>
        exact step i hi (ih (Nat.le_of_succ_le hi)) _
          (right_mem_Icc.mpr (hpart.2.2.2 i hi).le)
    rw [(Chapter04.p268_l06 hpart).1]
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp ht
    exact step i hi (hu i hi.le) t hti
  rcases (hpieces 0 hpart.1).2.2 with h | h
  · refine .inl (propagate (fun t => c < f t) (h _ (hl 0 hpart.1)) ?_)
    intro i hi htop
    exact (hpieces i hi).2.2.resolve_right fun hlow => (hlow _ (hl i hi)).not_ge htop.le
  · refine .inr (propagate (fun t => f t < c) (h _ (hl 0 hpart.1)) ?_)
    intro i hi hlow
    exact (hpieces i hi).2.2.resolve_left fun htop => (htop _ (hl i hi)).not_ge hlow.le

abbrev PropagateStrictSideAcrossPartition := @p351_l10

theorem theorem_5_53 (hf : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Icc a b, f x ≠ c) :
    (∀ x ∈ Icc a b, c < f x) ∨ (∀ x ∈ Icc a b, f x < c) := by
  rcases lt_trichotomy a b with hab | he | hba
  · exact p351_l10 (p351_l08 hab hf hne)
  · subst b
    simpa [Icc_self] using (lt_or_gt_of_ne (hne a ⟨le_rfl, le_rfl⟩).symm)
  · exact .inl fun _ hx => (hba.not_ge (hx.1.trans hx.2)).elim

abbrev ContinuousIntervalAvoidingLevelLiesOnOneSide := @theorem_5_53

theorem note_5_8_8_a :
    IntermediateValueOn f I ↔
      ∀ a ∈ I, ∀ b ∈ I, f a ≠ f b →
        ∀ d ∈ uIoo (f a) (f b), ∃ x ∈ uIoo a b, f x = d := by
  constructor
  · intro h a ha b hb hne d hd
    rcases lt_or_gt_of_ne (ne_of_apply_ne f hne) with hab | hba
    · rw [uIoo_of_lt hab]
      exact h a ha b hb hab d hd
    · rw [uIoo_of_gt hba]
      rw [uIoo_comm] at hd
      exact h b hb a ha hba d hd
  · intro h a ha b hb hab d hd
    have hne : f a ≠ f b := nonempty_uIoo.mp ⟨d, hd⟩
    simpa only [uIoo_of_lt hab] using h a ha b hb hne d hd

abbrev UnorderedIntermediateValuesIffDefinition := @note_5_8_8_a

theorem p350_l22 (hI : I.OrdConnected) :
    IntermediateValueOn f I ↔
      ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ d : ℝ, (∀ x ∈ Icc a b, f x ≠ d) →
        (∀ x ∈ Icc a b, d < f x) ∨ (∀ x ∈ Icc a b, f x < d) := by
  constructor
  · intro h a ha b hb _ d hne
    have hs := hI.out ha hb
    by_cases hgt : ∀ x ∈ Icc a b, d < f x
    · exact .inl hgt
    push Not at hgt
    obtain ⟨u, hu, hle⟩ := hgt
    have hlu := hle.lt_of_ne (hne u hu)
    right
    intro v hv
    by_contra! hge
    have hgv := hge.lt_of_ne (hne v hv).symm
    obtain ⟨t, ht, he⟩ := note_5_8_8_a.mp h u (hs hu) v (hs hv)
      (hlu.trans hgv).ne d (mem_uIoo_of_lt hlu hgv)
    exact hne t (Ioo_subset_Icc_self (uIoo_subset_Ioo hu hv ht)) he
  · intro h a ha b hb hab d hd
    by_contra hnone
    have hne : ∀ x ∈ Icc a b, f x ≠ d := by
      intro x hx he
      rcases hx.1.eq_or_lt with rfl | hax
      · subst d
        exact left_notMem_uIoo hd
      rcases hx.2.eq_or_lt with rfl | hxb
      · subst d
        exact right_notMem_uIoo hd
      exact hnone ⟨x, ⟨hax, hxb⟩, he⟩
    rw [uIoo_eq_union] at hd
    have ha' := left_mem_Icc.mpr hab.le
    have hb' := right_mem_Icc.mpr hab.le
    rcases h a ha b hb hab d hne with hgt | hlt
    · rcases hd with h | h
      · exact h.1.not_ge (hgt a ha').le
      · exact h.1.not_ge (hgt b hb').le
    · rcases hd with h | h
      · exact h.2.not_ge (hlt b hb').le
      · exact h.2.not_ge (hlt a ha').le

abbrev IntermediateValuesIffNoCrossingWithoutEquality := @p350_l22

theorem p350_l20 (hf : ContinuousOn f (Icc a b)) : IntermediateValueOn f (Icc a b) := by
  apply (p350_l22 ordConnected_Icc).mpr
  intro u hu v hv _ _ hne
  exact theorem_5_53 (hf.mono (Icc_subset_Icc hu.1 hv.2)) hne

abbrev ContinuousClosedIntervalHasDarbouxProperty := @p350_l20

end Bruckner.ElementaryRealAnalysis.Chapter05
