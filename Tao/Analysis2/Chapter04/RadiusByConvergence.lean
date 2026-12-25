import Tao.Analysis2.Chapter04.WeightedPowerRatios
import Tao.Analysis1.Chapter07.Boundary

/-! Example 4.1.7 (PDF 81). Recover the radius from convergence and
divergence, having established them independently by the ratio test. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

theorem example_4_1_7_inner (x : ℝ) (h : |x-1| < 1) :
    SeriesConverges (terms 1 (fun n => n) x) := by
  by_cases hx : x = 1
  · subst x
    exact ⟨_,(p079_l25 _ _).1⟩
  have he := ((EqualEnvelopes ..).mp (example_4_1_7_ratio hx)).1
  exact (drop_iff _ 1).mp (corollary_7_5_3_a 1 (indexTailNonzero hx)
    (he.trans_lt (EReal.coe_lt_coe_iff.mpr h))).2

abbrev WeightedPowersConvergeInside := example_4_1_7_inner

theorem example_4_1_7_outer (x : ℝ) (h : 1 < |x-1|) :
    SeriesDiverges (terms 1 (fun n => n) x) := by
  have hx : x ≠ 1 := by rintro rfl; norm_num at h
  have he := ((EqualEnvelopes ..).mp (example_4_1_7_ratio hx)).2
  exact fun hc => (corollary_7_5_3_b 1 (indexTailNonzero hx)
    ((EReal.coe_lt_coe_iff.mpr h).trans_eq he.symm)).1 ((drop_iff _ 1).mpr hc)

abbrev WeightedPowersDivergeOutside := example_4_1_7_outer

theorem example_4_1_7 : Radius (fun n => n) = 1 := by
  apply p081_l15 1
  · intro x hx
    apply example_4_1_7_inner
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hx)
  · intro x hx
    apply example_4_1_7_outer
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp (by simpa using hx :
      ENNReal.ofReal 1 < ENNReal.ofReal |x-1|)).1

abbrev WeightedPowersUnitRadius := example_4_1_7

end

end Tao.Analysis2.Chapter04
