import Abbott.UnderstandingAnalysis.Chapter01.Exercises13C

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_3_9_a (A B : Set ℝ) (_ha : A.Nonempty) (hb : B.Nonempty)
    (hba : BddAbove A) (hbb : BddAbove B) (hlt : sSup A < sSup B) :
    ∃ b ∈ B, b ∈ upperBounds A := by
  obtain ⟨b, hb', hlt'⟩ := (lt_isLUB_iff (isLUB_csSup hb hbb)).1 hlt
  exact ⟨b, hb', fun a ha' => (le_csSup hba ha').trans hlt'.le⟩
abbrev StrictSupremumOrderGivesUpperBoundInLargerSet := exercise_1_3_9_a

theorem exercise_1_3_9_b :
    sSup (Set.Ioo (0 : ℝ) 2) ≤ sSup (Set.Ioo (0 : ℝ) 2) ∧
    ¬ ∃ b ∈ Set.Ioo (0 : ℝ) 2, b ∈ upperBounds (Set.Ioo (0 : ℝ) 2) := by
  refine ⟨le_rfl, ?_⟩
  rintro ⟨b, hb, hu⟩
  exact example_P029L048 ⟨b, hb, hu⟩
abbrev EqualSupremaNeedNotGiveAnAttainedUpperBound := exercise_1_3_9_b

def definition_1_3_10 (α : Type*) [LinearOrder α] : Prop :=
  ∀ A B : Set α, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = Set.univ →
    (∀ a ∈ A, ∀ b ∈ B, a < b) → ∃ c : α, c ∈ upperBounds A ∧ c ∈ lowerBounds B
abbrev CutProperty := definition_1_3_10

theorem exercise_1_3_10_a
    (complete : ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    CutProperty ℝ := by
  intro A B ha hb _ _ horder
  obtain ⟨b, hb⟩ := hb
  obtain ⟨s, hs⟩ := complete A ha ⟨b, fun a ha => (horder a ha b hb).le⟩
  exact ⟨s, hs.1, fun b hb => hs.2 (fun a ha => (horder a ha b hb).le)⟩
abbrev CompletenessImpliesCutProperty := exercise_1_3_10_a

theorem CutImpliesCompleteness {α : Type*} [LinearOrder α] [NoMinOrder α] [DenselyOrdered α]
    (cut : CutProperty α) (E : Set α) (hne : E.Nonempty) (hb : BddAbove E) :
    ∃ s, IsLUB E s := by
  let A : Set α := {x | ∃ e ∈ E, x < e}
  let B : Set α := upperBounds E
  have ha : A.Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨x, hx⟩ := exists_lt e
    exact ⟨x, e, he, hx⟩
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro x ⟨e, he, hx⟩ hxb
    exact (not_lt_of_ge (hxb he)) hx
  have hu : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ B
    · exact Or.inr h
    · left
      change ¬ ∀ e ∈ E, e ≤ x at h
      push Not at h
      exact h
  obtain ⟨c, hcA, hcB⟩ := cut A B ha hb hd hu (by
    rintro a ⟨e, he, hae⟩ b hb
    exact hae.trans_le (hb he))
  refine ⟨c, ?_, hcB⟩
  intro e he
  by_contra! hce
  obtain ⟨x, hcx, hxe⟩ := exists_between hce
  have hx : x ∈ A := ⟨e, he, hxe⟩
  exact (not_lt_of_ge (hcA hx)) hcx

theorem exercise_1_3_10_b (cut : CutProperty ℝ) (E : Set ℝ)
    (hne : E.Nonempty) (hb : BddAbove E) : ∃ s, IsLUB E s :=
  CutImpliesCompleteness cut E hne hb
abbrev CutPropertyImpliesCompleteness := exercise_1_3_10_b

theorem exercise_1_3_10_c : ¬ CutProperty ℚ := by
  intro h
  obtain ⟨A, ha, hb, hno⟩ := theorem_P029L058
  exact hno (CutImpliesCompleteness h A ha hb)
abbrev RationalsFailCutProperty := exercise_1_3_10_c

theorem exercise_P033L011 :
    let A : Set ℚ := {q | ∃ e ∈ RationalSquareCut, q < e}
    let B : Set ℚ := upperBounds RationalSquareCut
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    (∀ a ∈ A, ∀ b ∈ B, a < b) ∧ ¬ ∃ c : ℚ, c ∈ upperBounds A ∧ c ∈ lowerBounds B := by
  dsimp
  have hzero : (0 : ℚ) ∈ RationalSquareCut := by norm_num [RationalSquareCut, example_1_3_6]
  refine ⟨⟨-1, 0, hzero, by norm_num⟩, ⟨2, example_P030L008.1⟩, ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro q ⟨e, he, hqe⟩ hq
    exact (not_lt_of_ge (hq he)) hqe
  · apply Set.eq_univ_of_forall
    intro q
    by_cases h : q ∈ upperBounds RationalSquareCut
    · exact Or.inr h
    · left
      change ¬ ∀ e ∈ RationalSquareCut, e ≤ q at h
      push Not at h
      exact h
  · rintro a ⟨e, he, hae⟩ b hb
    exact hae.trans_le (hb he)
  · rintro ⟨c, hcA, hcB⟩
    apply example_P030L014
    refine ⟨c, ?_, hcB⟩
    intro e he
    by_contra! hce
    obtain ⟨q, hcq, hqe⟩ := exists_between hce
    exact (not_lt_of_ge (hcA ⟨e, he, hqe⟩)) hcq
abbrev ConcreteRationalCutWithoutSeparator := exercise_P033L011

theorem exercise_1_3_11_a (A B : Set ℝ) (hne : A.Nonempty) (hb : BddAbove B)
    (hab : A ⊆ B) : sSup A ≤ sSup B := csSup_le hne (fun _ ha => le_csSup hb (hab ha))
abbrev SupremumMonotoneUnderInclusion := exercise_1_3_11_a

theorem exercise_1_3_11_b (A B : Set ℝ) (hba : BddAbove A) (hbb : BddBelow B)
    (h : sSup A < sInf B) : ∃ c : ℝ, (∀ a ∈ A, a < c) ∧ (∀ b ∈ B, c < b) := by
  refine ⟨(sSup A + sInf B) / 2, ?_, ?_⟩
  · intro a ha; have := le_csSup hba ha; linarith
  · intro b hb; have := csInf_le hbb hb; linarith
abbrev StrictBoundGapGivesSeparatingPoint := exercise_1_3_11_b

theorem exercise_1_3_11_c :
    (∀ a ∈ Set.Ioo (-1 : ℝ) 0, a < 0) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, 0 < b) ∧
    ¬ sSup (Set.Ioo (-1 : ℝ) 0) < sInf (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨fun _ h => h.2, fun _ h => h.1, ?_⟩
  rw [(isLUB_Ioo (by norm_num : (-1 : ℝ) < 0)).csSup_eq ⟨-1 / 2, by norm_num⟩,
    (isGLB_Ioo (by norm_num : (0 : ℝ) < 1)).csInf_eq ⟨1 / 2, by norm_num⟩]
  exact lt_irrefl _
abbrev SeparatingPointNeedNotGiveStrictBoundGap := exercise_1_3_11_c

end Abbott.UnderstandingAnalysis.Chapter01
