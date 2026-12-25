import Tao.Analysis2.Chapter04.OrderedPowerSeries
import Tao.Analysis2.Chapter03.TermwiseDifferentiation

/-! Theorem 4.1.6(c), Exercise 4.1.1(c) (PDF 80–81).
Apply the Weierstrass M-test with the absolute series at a+r. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter02 Chapter03 Set
open scoped ENNReal

variable {a r : ℝ} {c : ℕ → ℝ}

/-- Index one of the series of functions corresponds to degree zero. -/
def indexedPowers (a : ℝ) (c : ℕ → ℝ) (n : ℕ) := PowerTerm a c (n-1)

theorem powerSeriesMTest (hr : 0 ≤ r)
    (endpoint : AbsolutelyConvergentNumericalSeries (terms a c (a+r))) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a c) (PowerSeriesSum a c) ∧
    ContinuousOn (PowerSeriesSum a c) (Icc (a-r) (a+r)) := by
  let I := Icc (a-r) (a+r)
  let F (n : ℕ) (x : I) := indexedPowers a c n x
  have continuous (n) : Continuous (indexedPowers a c n) := by
    unfold indexedPowers PowerTerm definition_4_1_1
    fun_prop
  have bounded (n) (_ : 0 < n) : BoundedRangeIn RealDistance (F n) :=
    compactSegmentBounded (continuous n).continuousOn
  have restricted (n) (_ : 0 < n) : ContinuousIn dist RealDistance (F n) :=
    continuousBridge.mpr ((continuous n).comp continuous_subtype_val)
  have majorant (i : ℕ) : |normTerms F i| ≤ |terms a c (a+r) i| := by
    rw [normTerms, abs_of_nonneg (p066_l11 (bounded (i+1) (Nat.succ_pos i)))]
    apply supNormLe (abs_nonneg _)
    intro x
    have distance : |x.val-a| ≤ r := abs_le.mpr
      ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    change |c i * (x.val-a)^i| ≤ |c i * (a+r-a)^i|
    rw [abs_mul, abs_mul, abs_pow, abs_pow, add_sub_cancel_left, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) distance _) (abs_nonneg _)
  have normSeries : NumericalSeriesConverges (normTerms F) :=
    orderedSeriesComparison majorant endpoint
  obtain ⟨u, uniform, continuousSum⟩ := theorem_3_5_7 (distLaws _) bounded restricted normSeries
  -- Pointwise uniqueness identifies the uniform limit with the chosen sum.
  have same : u = fun x : I => PowerSeriesSum a c x := by
    funext x
    exact (sumOfConvergentTerms (a := a) (c := c) (x := x)
      (remark_3_5_3.mp (p065_l59 uniform) x)).symm
  rw [same] at uniform continuousSum
  exact ⟨uniform, continuousOn_iff_continuous_restrict.mpr (continuousBridge.mp continuousSum)⟩

theorem theorem_4_1_6_c_uniform (a : ℝ) (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a c) (PowerSeriesSum a c) ∧
    ContinuousOn (PowerSeriesSum a c) (Icc (a-r) (a+r)) :=
  powerSeriesMTest hr.le (theorem_4_1_6_b (by rwa [add_sub_cancel_left, abs_of_pos hr]))

abbrev UniformOnSmallerIntervals := @theorem_4_1_6_c_uniform
abbrev exercise_4_1_1_c_uniform := @theorem_4_1_6_c_uniform
abbrev VerifyUniformPowerSeries := @exercise_4_1_1_c_uniform

/-- At every interior point choose a smaller interval containing a
neighborhood of that point. This also works when the radius is infinite. -/
theorem smallerRadius {x : ℝ} (hx : x ∈ convergenceInterval a c) :
    ∃ r > 0, ENNReal.ofReal r < Radius c ∧ x ∈ Ioo (a-r) (a+r) := by
  obtain ⟨r, _, distance, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  obtain ⟨inside, positive⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp distance
  obtain ⟨left, right⟩ := abs_lt.mp inside
  exact ⟨r, positive, below, by constructor <;> linarith⟩

theorem theorem_4_1_6_c (a : ℝ) (c : ℕ → ℝ) :
    ContinuousOn (PowerSeriesSum a c) (convergenceInterval a c) := by
  intro x inside
  obtain ⟨r, positive, below, left, right⟩ := smallerRadius inside
  have continuous := (theorem_4_1_6_c_uniform a positive below).2
  have atPoint := continuous x ⟨left.le, right.le⟩
  exact (atPoint.continuousAt (Icc_mem_nhds left right)).continuousWithinAt

abbrev ContinuousPowerSeriesSum := theorem_4_1_6_c
abbrev exercise_4_1_1_c := theorem_4_1_6_c
abbrev VerifyContinuousPowerSeries := exercise_4_1_1_c

end

end Tao.Analysis2.Chapter04
