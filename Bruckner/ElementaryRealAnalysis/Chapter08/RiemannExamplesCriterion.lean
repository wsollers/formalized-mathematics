import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannOne
import Mathlib.Data.ENNReal.BigOperators

/-! Exercise 8.6.1 and Note 232. Apply the first criterion directly:
each cell has oscillation one, so no partition can make the sum small. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set
open Chapter05 (RealCharacteristic)
open scoped ENNReal

theorem note_232 :
    (∀ z : ℝ, ¬ ContinuousAt (RealCharacteristic RationalPoints) z) ∧
    ∀ c d : ℝ, c < d →
      Chapter06.OscillationOn (RealCharacteristic RationalPoints) (Icc c d) = 1 := by
  constructor
  · intro z hc
    exact (Chapter05.p319_l06 z).1
      ⟨RealCharacteristic RationalPoints z, hc.continuousWithinAt (s := Ioi z)⟩
  intro c d hcd
  obtain ⟨⟨r, hr, hr'⟩, ⟨s, hs, hs'⟩⟩ := example_4_2_5.2 c d hcd
  have hr₁ := (Chapter05.p318_l33 r).1 hr'
  have hs₀ := (Chapter05.p318_l33 s).2 hs'
  apply le_antisymm
  · apply Metric.ediam_image_le_iff.mpr
    intro u _ v _
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hu, hu'⟩ := p534_l21 u
    obtain ⟨hv, hv'⟩ := p534_l21 v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h := Chapter06.OscillationBounds.pair_le (RealCharacteristic RationalPoints)
      (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hs)
    simpa only [hr₁, hs₀, edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one] using h

abbrev RationalCharacteristicDiscontinuousWithUnitCellOscillation := note_232

theorem p557_l20 {a b : ℝ} {n : ℕ} {x : ℕ → ℝ} (hp : IntervalPartition a b n x) :
    OscillationSum (RealCharacteristic RationalPoints) n x = ENNReal.ofReal (b - a) := by
  rw [OscillationSum, p537_l04, ← sumWidths hp, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [note_232.2 _ _ (hp.2.2.2 i (Finset.mem_range.mp hi)), mul_one]
  · intro i hi
    exact sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp hi)).le

abbrev RationalCharacteristicOscillationSumEqualsLength := @p557_l20

theorem exercise_8_6_1 {a b : ℝ} (hab : a < b) :
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) a b := by
  intro h
  obtain ⟨n, x, hp, ho⟩ := (theorem_8_16 hab).mp h (b - a) (sub_pos.mpr hab)
  exact ho.ne (p557_l20 hp)

abbrev RationalCharacteristicFailsRiemannsFirstCriterion := @exercise_8_6_1

end Bruckner.ElementaryRealAnalysis.Chapter08
