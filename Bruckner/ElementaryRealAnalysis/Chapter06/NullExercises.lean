import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Choose
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! §6.8, Exercises 1–11 and 15 (PDF 413–414). As in Appendix A, intervals
have strictly ordered endpoints. Index `n` represents interval number `n + 1`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter MeasureTheory Chapter04
open scoped ENNReal Pointwise

theorem exercise_6_8_1 {E F : Set ℝ} (hEF : E ⊆ F) (hF : IsNullSet F) : IsNullSet E :=
  (definition_6_30_iff E).mpr (measure_mono_null hEF ((definition_6_30_iff F).mp hF))

abbrev SubsetsOfNullSetsAreNull := @exercise_6_8_1

theorem exercise_6_8_2 {E : Set ℝ} (hE : IsNullSet E) (α : ℝ) :
    IsNullSet ((fun x => x + α) '' E) := by
  rw [definition_6_30_iff, image_add_right, measure_preimage_add_right]
  exact (definition_6_30_iff E).mp hE

abbrev TranslationsPreserveNullSets := @exercise_6_8_2

theorem exercise_6_8_3 {E : Set ℝ} (hE : IsNullSet E) (c : ℝ) (hc : 0 < c) :
    IsNullSet ((fun x => c * x) '' E) := by
  rw [definition_6_30_iff]
  change volume (c • E) = 0
  rw [Measure.addHaar_smul_of_nonneg volume hc.le, (definition_6_30_iff E).mp hE, mul_zero]

abbrev PositiveDilationsPreserveNullSets := @exercise_6_8_3

theorem exercise_6_8_4 {E : Set ℝ} (hE : IsNullSet E) :
    IsNullSet ((fun x => -x) '' E) := by
  rw [definition_6_30_iff, image_neg_eq_neg, Measure.measure_neg]
  exact (definition_6_30_iff E).mp hE

abbrev ReflectionsPreserveNullSets := @exercise_6_8_4

/-- Interleave two half-budget covers directly, independently of Theorem 6.34. -/
theorem exercise_6_8_5 {E F : Set ℝ} (hE : IsNullSet E) (hF : IsNullSet F) :
    IsNullSet (E ∪ F) := by
  intro ε hε
  obtain ⟨a, b, hab, hA, s, hs, hsε⟩ := hE (ε / 2) (half_pos hε)
  obtain ⟨c, d, hcd, hC, t, ht, htε⟩ := hF (ε / 2) (half_pos hε)
  let l : ℕ ⊕ ℕ → ℝ := Sum.elim a c
  let r : ℕ ⊕ ℕ → ℝ := Sum.elim b d
  let e := Equiv.natSumNatEquivNat
  have hlr (i : ℕ ⊕ ℕ) : l i < r i := by
    cases i with
    | inl n => exact hab n
    | inr n => exact hcd n
  have hsum : HasSum (fun i => r i - l i) (s + t) :=
    HasSum.sum (f := fun i => r i - l i) hs ht
  refine ⟨l ∘ e.symm, r ∘ e.symm, fun n => hlr (e.symm n), ?_, s + t,
    (e.symm.hasSum_iff (f := fun i => r i - l i)).mpr hsum, (add_lt_add hsε htε).trans_eq (add_halves ε)⟩
  rintro x (hx | hx)
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (hA hx)
    refine mem_iUnion.mpr ⟨e (.inl n), ?_⟩
    simpa only [Function.comp_apply, e.symm_apply_apply] using! hn
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (hC hx)
    refine mem_iUnion.mpr ⟨e (.inr n), ?_⟩
    simpa only [Function.comp_apply, e.symm_apply_apply] using! hn

abbrev BinaryUnionsOfNullSetsAreNull := @exercise_6_8_5

theorem exercise_6_8_6 {E F : Set ℝ} (hEF : E ⊆ F) (hE : IsNullSet E) (hF : ¬ IsNullSet F) :
    ¬ IsNullSet (F \ E) := by
  intro h
  apply hF
  simpa only [sdiff_union_of_subset hEF] using exercise_6_8_5 h hE

abbrev RemovingANullSubsetPreservesNonNullity := @exercise_6_8_6

theorem exercise_6_8_7 {a b : ℝ} (hab : a < b) :
    ¬ IsNullSet (Ioo a b) ∧ ¬ IsNullSet (Icc a b) := by
  have h := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  rw [definition_6_30_iff, definition_6_30_iff, Real.volume_Ioo, Real.volume_Icc]
  exact ⟨h, h⟩

abbrev OpenAndClosedIntervalsAreNotNull := @exercise_6_8_7

private theorem rationalPointsNull : IsNullSet RationalPoints :=
  (definition_6_30_iff _).mpr ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)

private theorem realLineNotNull : ¬ IsNullSet (Set.univ : Set ℝ) := by
  rw [definition_6_30_iff, Real.volume_univ]
  exact ENNReal.top_ne_zero

theorem exercise_6_8_8 :
    ∃ E : Set ℝ, ¬ IsNullSet E ∧ ∀ a b : ℝ, a < b → ¬ Icc a b ⊆ E := by
  refine ⟨RationalPointsᶜ, ?_, ?_⟩
  · intro h
    apply realLineNotNull
    simpa only [union_compl_self] using exercise_6_8_5 rationalPointsNull h
  · intro a b hab h
    obtain ⟨q, hq, hrat⟩ := (example_4_2_5.2 a b hab).1
    exact h (Ioo_subset_Icc_self hq) hrat

abbrev NonNullSetContainingNoClosedInterval := exercise_6_8_8

theorem exercise_6_8_9 : ∃ E : Set ℝ, IsNullSet E ∧ ¬ IsNullSet (closure E) := by
  refine ⟨RationalPoints, rationalPointsNull, ?_⟩
  have hd : closure RationalPoints = univ := Chapter01.theorem_1_15.closure_eq
  rw [hd]
  exact realLineNotNull

abbrev ClosureOfANullSetNeedNotBeNull := exercise_6_8_9

theorem exercise_6_8_10 {E : Set ℝ} (hE : IsNullSet E) : interior E = ∅ :=
  Measure.interior_eq_empty_of_null ((definition_6_30_iff E).mp hE)

abbrev NullSetsHaveEmptyInterior := @exercise_6_8_10

theorem exercise_6_8_11 {E : Set ℝ}
    (h : ∀ a b : ℝ, a < b → IsNullSet (E ∩ Icc a b)) : IsNullSet E := by
  rw [definition_6_30_iff, ← inter_univ E, ← iUnion_Icc_intCast ℝ, inter_iUnion]
  exact measure_iUnion_null fun n =>
    (definition_6_30_iff _).mp (h (n : ℝ) ((n : ℝ) + 1) (lt_add_one _))

abbrev NullityOnCompactIntervalsImpliesNullity := @exercise_6_8_11

/-- Pair the cover number and interval number. Each row gives a hit whose
index is at least the row number, even if some of the intervals coincide. -/
theorem exercise_6_8_15 (E : Set ℝ) :
    IsNullSet E ↔ ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
      (∀ x ∈ E, ∃ᶠ n in atTop, x ∈ Ioo (a n) (b n)) ∧
      Summable (fun n => b n - a n) := by
  constructor
  · intro hE
    choose a b hab hcov s hs hbound using fun k : ℕ =>
      hE ((1 / 2 : ℝ) ^ k) (pow_pos (half_pos zero_lt_one) k)
    let len (p : ℕ × ℕ) := b p.1 p.2 - a p.1 p.2
    have hlen : 0 ≤ len := fun p => sub_nonneg.mpr (hab p.1 p.2).le
    have hprod : Summable len := by
      refine (summable_prod_of_nonneg hlen).mpr ⟨fun k => (hs k).summable, ?_⟩
      refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun j => hlen (k, j))
        (fun k => ?_) summable_geometric_two
      exact (hs k).tsum_eq.le.trans (hbound k).le
    refine ⟨fun n => a (Nat.unpair n).1 (Nat.unpair n).2,
      fun n => b (Nat.unpair n).1 (Nat.unpair n).2, fun n => hab _ _, ?_,
      (Nat.pairEquiv.symm.summable_iff (f := len)).mpr hprod⟩
    intro x hx
    refine frequently_atTop.mpr fun k => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov k hx)
    refine ⟨Nat.pair k j, Nat.left_le_pair k j, ?_⟩
    simpa only [Nat.unpair_pair] using hj
  · rintro ⟨a, b, hab, hfreq, hs⟩
    have hfin : (∑' n, volume (Ioo (a n) (b n))) ≠ ∞ := by
      simp only [Real.volume_Ioo]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sub_nonneg.mpr (hab n).le) hs]
      exact ENNReal.ofReal_ne_top
    apply (definition_6_30_iff E).mpr
    exact measure_mono_null (fun x hx => hfreq x hx)
      (measure_setOf_frequently_eq_zero (p := fun n x => x ∈ Ioo (a n) (b n)) hfin)

abbrev NullIffFrequentlyCoveredWithSummableLengths := exercise_6_8_15

end Bruckner.ElementaryRealAnalysis.Chapter06
