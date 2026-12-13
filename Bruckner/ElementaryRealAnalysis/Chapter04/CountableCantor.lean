import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Order.LeftRightNhds

/-!
# §4.6 · The size of the ternary Cantor set (PDF 278 and Note 85)

`cantorSet` is the intersection of the closed middle-third stages. In
`Real.ofDigits` index zero gives the first digit after the ternary point.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter Topology

theorem note_4_6_5 (x : ℝ) :
    x ∈ cantorSet ↔ ∃ d : ℕ → Fin 3, (∀ i, d i = 0 ∨ d i = 2) ∧ Real.ofDigits d = x := by
  have hd : ∀ a : Fin 3, a ≠ 1 ↔ a = 0 ∨ a = 2 := by decide
  rw [cantorSet_eq_zero_two_ofDigits, mem_setOf_eq]
  simp only [hd]

abbrev CantorMembershipByZeroTwoDigits := note_4_6_5

theorem exercise_4_6_5 : cantorSet.Infinite ∧ ¬ cantorSet.Countable := by
  have hu : ¬ cantorSet.Countable := by
    intro hc
    have hb := cantorSetEquivNatToBool.countable_iff.mp hc.to_subtype
    obtain ⟨f, hf⟩ := _root_.countable_iff_exists_surjective.mp hb
    obtain ⟨b, h⟩ := Function.exists_fixed_point_of_surjective f hf Bool.not
    cases b <;> cases h
  exact ⟨fun hf => hu hf.countable, hu⟩

abbrev TernaryCantorSetInfiniteAndUncountable := exercise_4_6_5

-- A gap has both endpoints in the closed set and no point of the set between them.
theorem note_4_6_5_endpoints :
    let D : Set ℝ := {x | ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, a < b ∧
      Disjoint (Ioo a b) cantorSet ∧ (x = a ∨ x = b)}
    D.Countable ∧ ¬ (cantorSet \ D).Countable := by
  intro D
  have hc : D.Countable := by
    refine ((countable_setOf_isolated_right_within (s := cantorSet)).union
      (countable_setOf_isolated_left_within (s := cantorSet))).mono ?_
    rintro x ⟨a, ha, b, hb, hab, hgap, hx⟩
    rcases hx with rfl | rfl
    · refine Or.inl ⟨ha, empty_mem_iff_bot.mp ?_⟩
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio b, Iio_mem_nhds hab, ?_⟩
      intro y hy
      exact (disjoint_left.mp hgap ⟨hy.2.2, hy.1⟩ hy.2.1).elim
    · refine Or.inr ⟨hb, empty_mem_iff_bot.mp ?_⟩
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioi a, Ioi_mem_nhds hab, ?_⟩
      intro y hy
      exact (disjoint_left.mp hgap ⟨hy.1, hy.2.2⟩ hy.2.1).elim
  exact ⟨hc, fun h => exercise_4_6_5.2 (h.of_sdiff hc)⟩

abbrev CantorGapEndpointsMissUncountablyManyPoints := note_4_6_5_endpoints

end Bruckner.ElementaryRealAnalysis.Chapter04
