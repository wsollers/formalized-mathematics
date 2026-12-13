import Bruckner.ElementaryRealAnalysis.Chapter01.AlgebraicStructure
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Order.Field.Subfield

/-! # §1.6 — Ordered fields and the least-upper-bound property -/

noncomputable section

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set

theorem p035_l26 (K : Type*) [Field K] [ConditionallyCompleteLinearOrder K]
    [IsStrictOrderedRing K] : ∃! _ : K ≃+*o ℝ, True := by
  exact ⟨ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K ℝ,
    trivial, fun _ _ => Subsingleton.elim _ _⟩

abbrev CompleteOrderedFieldCharacterization := p035_l26

namespace SupsInfs

/-- A missing real gives a cut with no least upper bound in the domain. -/
theorem missing_cut {K : Type*} [LinearOrder K] (f : K → ℝ) (hf : StrictMono f)
    (hq : ∀ q : ℚ, ∃ y, f y = (q : ℝ)) (x : ℝ) (hx : ∀ y, f y ≠ x) :
    let E := {y : K | f y < x}
    E.Nonempty ∧ BddAbove E ∧ ¬ ∃ m, IsLUB E m := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq'⟩ := exists_rat_lt x
    obtain ⟨y, hy⟩ := hq q
    exact ⟨y, hy.trans_lt hq'⟩
  · obtain ⟨q, hq'⟩ := exists_rat_gt x
    obtain ⟨y, hy⟩ := hq q
    refine ⟨y, fun z hz => hf.le_iff_le.mp ?_⟩
    exact (show f z < x from hz).le.trans (hq'.le.trans_eq hy.symm)
  · rintro ⟨m, hm⟩
    rcases lt_or_gt_of_ne (hx m) with h | h
    · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
      obtain ⟨y, hy⟩ := hq q
      exact (h₁.trans_eq hy.symm).not_ge (hf.monotone (hm.1 (show f y < x from hy.trans_lt h₂)))
    · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
      obtain ⟨y, hy⟩ := hq q
      have hu : y ∈ upperBounds {z : K | f z < x} := by
        intro z hz
        exact hf.le_iff_le.mp ((show f z < x from hz).le.trans (h₁.le.trans_eq hy.symm))
      exact (hy.trans_lt h₂).not_ge (hf.monotone (hm.2 hu))

end SupsInfs

theorem exercise_1_6_21 :
    let E := {q : ℚ | (q : ℝ) < Real.sqrt 2}
    IsStrictOrderedRing ℚ ∧ E.Nonempty ∧ BddAbove E ∧ ¬ ∃ m, IsLUB E m := by
  exact ⟨inferInstance, SupsInfs.missing_cut (fun q : ℚ => (q : ℝ)) Rat.cast_strictMono
    (fun q => ⟨q, rfl⟩) (Real.sqrt 2) (fun q => (irrational_sqrt_two.ne_rat q).symm)⟩

abbrev RationalCutWithoutSupremum := exercise_1_6_21

theorem p035_l21 :
    ¬ (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ E : Set K, E.Nonempty → BddAbove E → ∃ m, IsLUB E m) := by
  intro h
  obtain ⟨_, he, hb, hn⟩ := exercise_1_6_21
  exact hn (h ℚ _ he hb)

abbrev OrderedFieldLawsDoNotImplyCompleteness := p035_l21

theorem exercise_1_6_22 :
    ∃ F : Subfield ℝ,
      (∀ z : ℝ, z ∈ F ↔ ∃ x y : ℚ, (x : ℝ) + Real.sqrt 2 * (y : ℝ) = z) ∧
      IsStrictOrderedRing F ∧
      ∃ E : Set F, E.Nonempty ∧ BddAbove E ∧ ¬ ∃ m, IsLUB E m := by
  obtain ⟨F, hF⟩ := note_1_3_3
  refine ⟨F, ?_, inferInstance, ?_⟩
  · simpa only [mul_comm (Real.sqrt 2)] using hF
  let g : ℚ × ℚ → ℝ := fun p => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2
  obtain ⟨x, hx⟩ := not_forall.mp (not_surjective_countable_uncountable g)
  let f : F → ℝ := fun y => y.val
  have hf : StrictMono f := fun _ _ h => h
  have hq : ∀ q : ℚ, ∃ y, f y = (q : ℝ) := by
    intro q
    exact ⟨⟨q, SubfieldClass.ratCast_mem F q⟩, rfl⟩
  have hmiss : ∀ y, f y ≠ x := by
    intro y hy
    obtain ⟨a, b, he⟩ := (hF y.val).mp y.property
    exact hx ⟨(a, b), he.trans hy⟩
  exact ⟨{y : F | f y < x}, SupsInfs.missing_cut f hf hq x hmiss⟩

abbrev RationalSqrtTwoFieldIsIncomplete := exercise_1_6_22

end Bruckner.ElementaryRealAnalysis.Chapter01
