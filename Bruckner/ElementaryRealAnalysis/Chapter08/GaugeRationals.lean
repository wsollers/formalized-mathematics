import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiencyCover
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Exercise 8.9.3. Only cells with rational tags matter. Choose their
gauges so that even a cell tagged at an endpoint stays inside a short
open cover. Its interior is counted once, not once per cover member. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set MeasureTheory Chapter04
open Chapter05 (RealCharacteristic)

variable {a b : ℝ}

theorem exercise_8_9_3_ordinary (hab : a < b) :
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) a b := by
  rintro ⟨I, hI⟩
  obtain ⟨δ, hδ, h⟩ := hI.2 _ (half_pos (sub_pos.mpr hab))
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hab hδ
  have hd (i : ℕ) (hi : i < n) := example_4_2_5.2 _ _ (hp.2.2.2 i hi)
  obtain ⟨s, hs, hr⟩ := p533_l34 (n := n) (x := x) (fun _ z => z ∈ RationalPoints) (by
    intro i hi
    obtain ⟨z, hz, hq⟩ := (hd i hi).1
    exact ⟨z, Ioo_subset_Icc_self hz, hq⟩)
  obtain ⟨t, ht, hu⟩ := p533_l34 (n := n) (x := x) (fun _ z => Irrational z) (by
    intro i hi
    obtain ⟨z, hz, hq⟩ := (hd i hi).2
    exact ⟨z, Ioo_subset_Icc_self hz, hq⟩)
  have h₁ := h n x s hp hm hs
  have h₀ := h n x t hp hm ht
  obtain ⟨he, hw⟩ := p534_l23 hp hr
  rw [he, hw, abs_lt] at h₁
  rw [p535_l04 x hu, abs_lt] at h₀
  linarith

abbrev RationalTagsPrecludeAnOrdinaryIntegralDirectly := @exercise_8_9_3_ordinary

theorem exercise_8_9_3 (hab : a < b) :
    HasGaugeIntegral (RealCharacteristic RationalPoints) a b 0 := by
  classical
  refine ⟨hab, fun ε hε => ?_⟩
  have hq : volume RationalPoints = 0 := (countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  obtain ⟨U, hu, ho, hv⟩ := RationalPoints.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (hq.trans_lt (ENNReal.ofReal_pos.mpr hε))
  have hr (z : ℝ) : ∃ r > 0, z ∈ RationalPoints → Metric.ball z r ⊆ U := by
    by_cases hz : z ∈ RationalPoints
    · obtain ⟨r, hpos, hs⟩ := Metric.isOpen_iff.mp ho z (hu hz)
      exact ⟨r, hpos, fun _ => hs⟩
    exact ⟨1, zero_lt_one, fun h => (hz h).elim⟩
  choose δ hδ hball using hr
  refine ⟨δ, fun z _ => hδ z, ?_⟩
  intro n x t hp hw ht
  let S := (Finset.range n).filter fun i => t i ∈ RationalPoints
  have hs : S ⊆ Finset.range n := Finset.filter_subset _ _
  have hc (i : ℕ) (hi : i ∈ S) : Icc (x i) (x (i + 1)) ⊆ U := by
    have hi' := Finset.mem_range.mp (hs hi)
    intro y hy
    apply hball _ (Finset.mem_filter.mp hi).2
    exact Metric.mem_ball.mpr ((Real.dist_le_of_mem_Icc hy (ht i hi')).trans_lt (hw i hi'))
  have he : TaggedSum (RealCharacteristic RationalPoints) n x t =
      ∑ i ∈ S, (x (i + 1) - x i) := by
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i ∈ RationalPoints
    · rw [(Chapter05.p318_l33 _).1 h, if_pos h, mul_one]
    rw [(Chapter05.p318_l33 _).2 h, if_neg h, mul_zero]
  have hnonneg : 0 ≤ ∑ i ∈ S, (x (i + 1) - x i) :=
    Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp (hs hi))).le
  rw [he, sub_zero, abs_of_nonneg hnonneg]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((widthsInOpenCover hp hs hc).trans_lt hv)

abbrev RationalCharacteristicHasZeroGaugeIntegral := @exercise_8_9_3

theorem exercise_8_9_3_unit : HasGaugeIntegral (RealCharacteristic RationalPoints) 0 1 0 :=
  exercise_8_9_3 zero_lt_one

abbrev RationalCharacteristicGaugeValueOnUnitInterval := exercise_8_9_3_unit

end Bruckner.ElementaryRealAnalysis.Chapter08
