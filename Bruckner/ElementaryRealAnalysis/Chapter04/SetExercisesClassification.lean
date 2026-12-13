import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.Clopen

/-! ## §4.3 — Exercises 1–5 and Note 74

Inversion carries a hypothetical accumulation point among the positive
reciprocals to an accumulation point of the counting numbers. It is not
continuous at the missing limit zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology Real

noncomputable section

private theorem zeroOutsideReciprocals :
    (0 : ℝ) ∉ range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  rintro ⟨n, hn⟩
  exact (one_div_pos.mpr (show (0 : ℝ) < n + 1 from n.cast_add_one_pos)).ne' hn

theorem note_74 :
    let E := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    (∀ x ∈ E, x ∉ derivedSet E) ∧ ¬ IsClosed E := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hsub : (fun t : ℝ => t⁻¹) '' range u ⊆ CountingPoints := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp only [u, one_div, inv_inv]⟩
  constructor
  · intro x hx ha
    have hx0 : x ≠ 0 := fun h => zeroOutsideReciprocals (h ▸ hx)
    have hi : ContinuousAt (fun t : ℝ => t⁻¹) x := continuousAt_id.inv₀ hx0
    have hm := (mem_derivedSet.mp ha).map hi inv_injective
    rw [map_principal] at hm
    have hc := derivedSet_mono _ _ hsub (mem_derivedSet.mpr hm)
    rw [example_4_6_3] at hc
    exact notMem_empty _ hc
  · intro hc
    have hl : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact zeroOutsideReciprocals
      (hc.mem_of_tendsto hl (Eventually.of_forall fun n => mem_range_self n))

abbrev IsolatedReciprocalsOmitTheirLimit := note_74

theorem exercise_4_3_1 :
    ∃ E : Set ℝ, E \ derivedSet E = E ∧ ¬ IsClosed E := by
  refine ⟨range (fun n : ℕ => 1 / ((n : ℝ) + 1)), ?_, note_74.2⟩
  exact Subset.antisymm sdiff_subset fun x hx => ⟨hx, note_74.1 x hx⟩

abbrev AllPointsIsolatedNeedNotImplyClosed := exercise_4_3_1

private theorem rationalSetNeither : ¬ IsOpen RationalPoints ∧ ¬ IsClosed RationalPoints := by
  have hi := example_4_2_5.1
  have hn : RationalPoints.Nonempty := ⟨_, mem_range_self (0 : ℚ)⟩
  refine ⟨fun ho => hn.ne_empty (ho.interior_eq.symm.trans hi), ?_⟩
  intro hc
  have h : RationalPoints = univ := hc.closure_eq.symm.trans Chapter01.theorem_1_15.closure_eq
  rw [h, interior_univ] at hi
  exact univ_nonempty.ne_empty hi

theorem exercise_4_3_2 :
    ∃ E : Set ℝ, E \ derivedSet E = ∅ ∧ ¬ IsClosed E ∧ ¬ IsOpen E := by
  exact ⟨RationalPoints, example_4_4_5, rationalSetNeither.2, rationalSetNeither.1⟩

abbrev NoIsolatedPointsYetNeitherClosedNorOpen := exercise_4_3_2

theorem exercise_4_3_3 :
    ∃ E : Set ℝ, E ⊆ derivedSet E ∧ ¬ IsClosed E := by
  obtain ⟨E, hi, hc, _⟩ := exercise_4_3_2
  exact ⟨E, sdiff_eq_empty.mp hi, hc⟩

abbrev AccumulationAtEveryMemberDoesNotImplyClosed := exercise_4_3_3

theorem exercise_4_3_4 :
    (∀ E : Set ℝ, interior E ⊆ E) ∧
      ∃ E : Set ℝ, interior E ⊆ E ∧ ¬ IsOpen E := by
  exact ⟨fun _ => interior_subset, RationalPoints, interior_subset, rationalSetNeither.1⟩

abbrev InteriorInclusionDoesNotCharacterizeOpenness := exercise_4_3_4

private theorem classifyProperOpen {E : Set ℝ} {x y : ℝ}
    (ho : IsOpen E) (hx : x ∈ E) (hy : y ∉ E) : IsOpen E ∧ ¬ IsClosed E := by
  refine ⟨ho, fun hc => hy ?_⟩
  rw [(show IsClopen E from ⟨hc, ho⟩).eq_univ ⟨x, hx⟩]
  exact mem_univ _

theorem exercise_4_3_5_a :
    IsOpen (Iio (0 : ℝ) ∪ Ioi 0) ∧ ¬ IsClosed (Iio (0 : ℝ) ∪ Ioi 0) := by
  exact classifyProperOpen (x := 1) (y := 0) (isOpen_Iio.union isOpen_Ioi)
    (Or.inr (mem_Ioi.mpr zero_lt_one)) (by simp)

abbrev PuncturedLineOpenNotClosed := exercise_4_3_5_a

theorem exercise_4_3_5_b :
    let E := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    ¬ IsOpen E ∧ ¬ IsClosed E := by
  refine ⟨fun ho => ?_, note_74.2⟩
  have hs := preperfect_iff_subset_derivedSet.mp ho.preperfect
  exact note_74.1 _ (mem_range_self 0) (hs (mem_range_self 0))

abbrev ReciprocalSetNeitherOpenNorClosed := exercise_4_3_5_b

theorem exercise_4_3_5_c :
    let E := insert 0 (range (fun n : ℕ => 1 / ((n : ℝ) + 1)))
    IsClosed E ∧ ¬ IsOpen E := by
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hl.isCompact_insert_range.isClosed, fun ho => exercise_4_3_5_b.1 ?_⟩
  have h := ho.sdiff (isClosed_singleton (x := (0 : ℝ)))
  rwa [insert_sdiff_self_of_notMem zeroOutsideReciprocals] at h

abbrev ReciprocalsWithLimitClosedNotOpen := exercise_4_3_5_c

theorem exercise_4_3_5_d :
    let E := ⋃ n : ℕ, Ioo (n : ℝ) ((n : ℝ) + 1)
    IsOpen E ∧ ¬ IsClosed E := by
  refine classifyProperOpen (x := 1 / 2) (y := 0) (isOpen_iUnion fun _ => isOpen_Ioo)
    (mem_iUnion.mpr ⟨0, by norm_num⟩) ?_
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact (show (0 : ℝ) ≤ n from Nat.cast_nonneg n).not_gt hn.1

abbrev ConsecutiveUnitIntervalsOpenNotClosed := exercise_4_3_5_d

theorem exercise_4_3_5_e :
    let r := (1 / 2 : ℝ)
    let E := ⋃ n : ℕ, Ioo (r ^ (n + 1)) (r ^ n)
    IsOpen E ∧ ¬ IsClosed E := by
  refine classifyProperOpen (x := 3 / 4) (y := 0) (isOpen_iUnion fun _ => isOpen_Ioo)
    (mem_iUnion.mpr ⟨0, by norm_num⟩) ?_
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)).not_gt hn.1

abbrev ConsecutiveDyadicIntervalsOpenNotClosed := exercise_4_3_5_e

theorem exercise_4_3_5_f :
    let E := {x : ℝ | |x - π| < 1}
    IsOpen E ∧ ¬ IsClosed E := by
  refine classifyProperOpen (x := π) (y := π + 1) ?_ ?_ ?_
  · exact isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  · simp
  · simp

abbrev UnitNeighborhoodOfPiOpenNotClosed := exercise_4_3_5_f

theorem exercise_4_3_5_g :
    let E := {x : ℝ | x ^ 2 < 2}
    IsOpen E ∧ ¬ IsClosed E := by
  refine classifyProperOpen (x := 0) (y := 2) ?_ (by norm_num) (by norm_num)
  exact isOpen_lt (continuous_pow 2) continuous_const

abbrev SquareBelowTwoOpenNotClosed := exercise_4_3_5_g

theorem exercise_4_3_5_h : IsOpen CountingPointsᶜ ∧ ¬ IsClosed CountingPointsᶜ := by
  have hc : IsClosed CountingPoints := by
    rw [isClosed_iff_derivedSet_subset, example_4_6_3]
    exact empty_subset _
  refine ⟨hc.isOpen_compl, fun h => ?_⟩
  have ho := isClosed_compl_iff.mp h
  have hn : CountingPoints.Nonempty := ⟨_, mem_range_self 0⟩
  exact hn.ne_empty (ho.interior_eq.symm.trans example_4_2_3)

abbrev NoncountingRealsOpenNotClosed := exercise_4_3_5_h

theorem exercise_4_3_5_i : ¬ IsOpen RationalPointsᶜ ∧ ¬ IsClosed RationalPointsᶜ := by
  exact ⟨fun h => rationalSetNeither.2 (isOpen_compl_iff.mp h),
    fun h => rationalSetNeither.1 (isClosed_compl_iff.mp h)⟩

abbrev IrrationalsNeitherOpenNorClosed := exercise_4_3_5_i

end

end Bruckner.ElementaryRealAnalysis.Chapter04
