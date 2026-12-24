import Tao.Analysis2.Chapter07.Transversal

/-! Proposition 7.3.1, PDFs 169–170. A countably infinite sum of
one fixed extended nonnegative number is either zero or infinite.
The union of translates has outer length between one and three. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {s : RationalCosets → ℝ}

def shortTranslate (s : RationalCosets → ℝ) (q : ShortRational) :=
  shiftedSelection s q.val

theorem shortDisjoint (hs : selector s) : Pairwise (Disjoint on shortTranslate s) :=
  fun _ _ h => p169_l43 hs (Subtype.val_injective.ne h)

theorem lineTranslation (t : ℝ) (A : Set ℝ) :
    outerLine ((t + ·) '' A) = outerLine A := by
  have he : onLine ((t + ·) '' A) = translate (fun _ => t) (onLine A) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      refine ⟨fun _ => y,hy,?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      exact he
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y 0,hy,rfl⟩
  rw [outerLine,he,lemma_7_2_5_xiii]
  rfl

theorem p170_l03 (s : RationalCosets → ℝ) (q : ShortRational) :
    outerLine (shortTranslate s q) = outerLine (transversal s) :=
  lineTranslation _ _

abbrev EqualTranslateLengths := p170_l03

theorem p170_l10 : Countable ShortRational ∧ Infinite ShortRational :=
  ⟨inferInstance,Set.Icc.infinite (by norm_num : (-1 : ℚ) < 1)⟩

abbrev CountablyInfiniteRationalShifts := p170_l10

theorem p170_l11 (a : ℝ≥0∞) :
    (∑' _ : ShortRational, a) = 0 ∨ (∑' _ : ShortRational, a) = ∞ := by
  letI := p170_l10.2
  by_cases ha : a = 0
  · exact .inl (by simp [ha])
  · exact .inr (ENNReal.tsum_const_eq_top_of_ne_zero ha)

abbrev RepeatedLengthDichotomy := p170_l11

theorem p169_l47 (hs : selector s) :
    outerLine (⋃ q, shortTranslate s q) ≠ ∑' q, outerLine (shortTranslate s q) := by
  simp_rw [p170_l03]
  have h : 1 ≤ outerLine (⋃ q, shortTranslate s q) ∧
      outerLine (⋃ q, shortTranslate s q) ≤ 3 := p169_l53 hs
  rcases p170_l11 (outerLine (transversal s)) with h0|hi
  · rw [h0]
    exact ne_of_gt (zero_lt_one.trans_le h.1)
  · rw [hi]
    exact (h.2.trans_lt (by simp)).ne

abbrev CountableFailureForSelector := @p169_l47

theorem proposition_7_3_1 :
    ∃ (J : Type), Countable J ∧ ∃ A : J → Set ℝ, Pairwise (Disjoint on A) ∧
      outerLine (⋃ j, A j) ≠ ∑' j, outerLine (A j) := by
  obtain ⟨s,hs⟩ := p169_l29
  exact ⟨ShortRational,p170_l10.1,shortTranslate s,shortDisjoint hs,p169_l47 hs⟩

abbrev OuterCountableAdditivityFails := proposition_7_3_1

theorem remark_7_3_2_selector
    (h : ∀ A : ShortRational → Set ℝ, Pairwise (Disjoint on A) →
      outerLine (⋃ j, A j) = ∑' j, outerLine (A j)) : ¬ ∃ s, selector s := by
  rintro ⟨s,hs⟩
  exact p169_l47 hs (h _ (shortDisjoint hs))

abbrev CountableAdditivityExcludesSelector := remark_7_3_2_selector

end

end Tao.Analysis2.Chapter07
