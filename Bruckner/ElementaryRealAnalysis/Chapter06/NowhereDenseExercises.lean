import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDense

/-! ## §6.3 — Operations on nowhere dense sets (PDF 377–378 and Note 149)

The image theorem also handles the two affine changes of coordinates. It
requires no surjectivity: the order on the interval `range f` suffices.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

theorem exercise_6_3_8 {f : ℝ → ℝ} (hm : StrictMono f) (hc : Continuous f)
    {E : Set ℝ} (hE : IsNowhereDense E) : IsNowhereDense (f '' E) := by
  have he := hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected
  exact he.isInducing.isNowhereDense_image hE

abbrev StrictlyIncreasingContinuousImagesPreserveNowhereDensity := @exercise_6_3_8

theorem exercise_6_3_2_a {A B : Set ℝ} (hA : IsNowhereDense A) (hB : B ⊆ A) :
    IsNowhereDense B :=
  IsNowhereDense.mono hB hA

abbrev SubsetsOfNowhereDenseSetsAreNowhereDense := @exercise_6_3_2_a

theorem exercise_6_3_2_b {A : Set ℝ} (hA : IsNowhereDense A) (c : ℝ) :
    IsNowhereDense ((fun t => t + c) '' A) :=
  exercise_6_3_8 (strictMono_id.add_const c) (continuous_id.add continuous_const) hA

abbrev TranslationsPreserveNowhereDensity := @exercise_6_3_2_b

theorem exercise_6_3_2_c {A : Set ℝ} (hA : IsNowhereDense A) (c : ℝ) (hc : 0 < c) :
    IsNowhereDense ((fun t => c * t) '' A) :=
  exercise_6_3_8 (strictMono_mul_left_of_pos hc) (continuous_const.mul continuous_id) hA

abbrev PositiveDilationsPreserveNowhereDensity := @exercise_6_3_2_c

theorem exercise_6_3_2_d {A : Set ℝ} (hA : IsNowhereDense A) :
    IsNowhereDense (derivedSet A) :=
  IsNowhereDense.mono (derivedSet_subset_closure A) hA.closure

abbrev DerivedSetsPreserveNowhereDensity := @exercise_6_3_2_d

theorem exercise_6_3_2_e {A : Set ℝ} (hA : IsNowhereDense A) : interior A = ∅ := by
  apply eq_empty_of_subset_empty
  calc
    interior A ⊆ interior (closure A) := interior_mono subset_closure
    _ = ∅ := hA

abbrev NowhereDenseSetsHaveEmptyInterior := @exercise_6_3_2_e

theorem exercise_6_3_2_f :
    ∃ A : Set ℝ, interior A = ∅ ∧ ¬ IsNowhereDense A := by
  refine ⟨RationalPoints, example_4_2_5.1, fun h => ?_⟩
  exact (p376_l15 _).mp h 0 1 zero_lt_one (fun x _ => Chapter01.theorem_1_15 x)

abbrev EmptyInteriorDoesNotImplyNowhereDensity := exercise_6_3_2_f

theorem exercise_6_3_2_g :
    ∃ A : Set ℝ, IsNowhereDense A ∧ ∃ x ∈ A, x ∈ derivedSet A := by
  have hd : derivedSet ReciprocalCountingPoints = {0} := exercise_4_2_1_a.2.1
  have hz : (0 : ℝ) ∈ derivedSet ReciprocalCountingPoints := hd.symm.subset (mem_singleton _)
  refine ⟨closure ReciprocalCountingPoints, example_6_4_3.closure, 0,
    derivedSet_subset_closure _ hz, ?_⟩
  rwa [derivedSet_closure]

abbrev ZeroIsNotIsolatedInTheClosedReciprocals := exercise_6_3_2_g

theorem exercise_6_3_2_h {A : Set ℝ} (h : ∀ x ∈ A, x ∉ derivedSet A) :
    IsNowhereDense A := by
  apply isNowhereDense_iff_disjoint.mpr
  apply disjoint_left.mpr
  intro x hx hi
  have hd := exercise_4_2_3.1 (closure A) hi
  rw [derivedSet_closure] at hd
  exact h x hx hd

abbrev SetsOfIsolatedPointsAreNowhereDense := @exercise_6_3_2_h

theorem note_149 :
    (∀ A : Set ℝ, IsNowhereDense A →
      (∀ B ⊆ A, IsNowhereDense B) ∧
      (∀ c : ℝ, IsNowhereDense ((fun t => t + c) '' A)) ∧
      (∀ c : ℝ, 0 < c → IsNowhereDense ((fun t => c * t) '' A)) ∧
      IsNowhereDense (derivedSet A) ∧ interior A = ∅) ∧
    (∃ A : Set ℝ, interior A = ∅ ∧ ¬ IsNowhereDense A) ∧
    (∃ A : Set ℝ, IsNowhereDense A ∧ ∃ x ∈ A, x ∈ derivedSet A) ∧
    (∀ A : Set ℝ, (∀ x ∈ A, x ∉ derivedSet A) → IsNowhereDense A) :=
  ⟨fun _ h => ⟨fun _ => exercise_6_3_2_a h, exercise_6_3_2_b h,
    exercise_6_3_2_c h, exercise_6_3_2_d h, exercise_6_3_2_e h⟩,
    exercise_6_3_2_f, exercise_6_3_2_g, fun _ => exercise_6_3_2_h⟩

abbrev NowhereDensityTrueStatementsAndTwoCounterexamples := note_149

theorem exercise_6_3_3 (A : Set ℝ) :
    (IsNowhereDense A ↔ Dense Aᶜ ∧ Dense (interior Aᶜ)) ∧
      (Dense A ↔ interior Aᶜ = ∅) := by
  constructor
  · rw [interior_compl, ← interior_eq_empty_iff_dense_compl,
      ← interior_eq_empty_iff_dense_compl]
    exact ⟨fun h => ⟨exercise_6_3_2_e h, h⟩, fun h => h.2⟩
  · exact ⟨Dense.interior_compl, fun h => by
      simpa only [compl_compl] using interior_eq_empty_iff_dense_compl.mp h⟩

abbrev ComplementsOfNowhereDenseAndDenseSets := exercise_6_3_3

/-- A dense complement need not be open; the complement of a dense set
can itself be dense, so it need not be nowhere dense. -/
theorem exercise_6_3_3_examples :
    (∃ A : Set ℝ, IsNowhereDense A ∧ ¬ IsOpen Aᶜ) ∧
    (∃ A : Set ℝ, Dense A ∧ Dense Aᶜ ∧ ¬ IsNowhereDense Aᶜ) := by
  constructor
  · exact ⟨ReciprocalCountingPoints, example_6_4_3,
      fun h => p271_l04.2.2.2 (isOpen_compl_iff.mp h)⟩
  · have hd : Dense RationalPointsᶜ := interior_eq_empty_iff_dense_compl.mp example_4_2_5.1
    refine ⟨RationalPoints, Chapter01.theorem_1_15, hd, fun h => ?_⟩
    exact (p376_l15 _).mp h 0 1 zero_lt_one (fun x _ => hd x)

abbrev ComplementConclusionsCannotBeStrengthened := exercise_6_3_3_examples

theorem exercise_6_3_7 {A : Set ℝ} (hd : Dense A) (ho : IsOpen A) :
    IsNowhereDense Aᶜ :=
  ho.isClosed_compl.isNowhereDense_iff.mpr hd.interior_compl

abbrev DenseOpenSetsHaveNowhereDenseComplements := @exercise_6_3_7

end Bruckner.ElementaryRealAnalysis.Chapter06
