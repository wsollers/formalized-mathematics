import Tao.Analysis2.Chapter04.RadiusTests
import Tao.Analysis2.Chapter03.DerivativeSeries

/-! Theorem 4.1.6(c). On a closed interval inside the radius, the series of
absolute values at the right endpoint gives a majorant (PDF 80–81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter02 Chapter03 Filter Topology Set Tao.Analysis1.Chapter07
open scoped ENNReal Classical

variable {a x r : ℝ} {c : ℕ → ℝ}

def convergenceInterval (a : ℝ) (c : ℕ → ℝ) := {x : ℝ | ENNReal.ofReal |x-a| < Radius c}

def p080_l47 (a : ℝ) (c : ℕ → ℝ) (x : ℝ) :=
  if h : SeriesConverges (terms a c x) then SeriesValue _ h else 0

abbrev PowerSeriesSum := p080_l47

theorem sumOfConvergentTerms {L : ℝ} (h : SumsTo (terms a c x) L) :
    PowerSeriesSum a c x = L := by
  have hc : SeriesConverges (terms a c x) := ⟨L,h⟩
  rw [PowerSeriesSum,p080_l47,dif_pos hc]
  exact remark_7_2_3 (valueSums hc) h

theorem p080_l49 (hx : x ∈ convergenceInterval a c) :
    SumsTo (terms a c x) (PowerSeriesSum a c x) := by
  have h := (proposition_7_2_9 (theorem_4_1_6_b hx)).choose
  rw [PowerSeriesSum,p080_l47,dif_pos h]
  exact valueSums h

abbrev OrderedSumInsideRadius := @p080_l49

theorem p080_l46 (a : ℝ) (c : ℕ → ℝ) :
    0 < Radius c ↔ ∃ x ≠ a, SeriesConverges (terms a c x) := by
  constructor
  · intro h
    obtain ⟨r,_,hr,hR⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    refine ⟨a+r,by linarith [ENNReal.ofReal_pos.mp hr],_,p080_l49 ?_⟩
    change ENNReal.ofReal |a+r-a| < Radius c
    rwa [add_sub_cancel_left,abs_of_pos (ENNReal.ofReal_pos.mp hr)]
  · rintro ⟨x,hx,h⟩
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hx)))
      (le_of_not_gt fun k => theorem_4_1_6_a k h)

abbrev PositiveRadiusCriterion := p080_l46

def indexedPowers (a : ℝ) (c : ℕ → ℝ) (n : ℕ) := PowerTerm a c (n-1)

theorem powerSeriesMTest (hr : 0 ≤ r) (h : Absolute (terms a c (a+r))) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a c) (PowerSeriesSum a c) ∧
    ContinuousOn (PowerSeriesSum a c) (Icc (a-r) (a+r)) := by
  let I := Icc (a-r) (a+r)
  let F (n : ℕ) (x : I) := indexedPowers a c n x
  have hc (n) : Continuous (indexedPowers a c n) := by
    unfold indexedPowers PowerTerm definition_4_1_1
    fun_prop
  have hb (n) (_ : 0 < n) : BoundedRangeIn RealDistance (F n) :=
    compactSegmentBounded (hc n).continuousOn
  have ht (n) (_ : 0 < n) : ContinuousIn dist RealDistance (F n) :=
    continuousBridge.mpr ((hc n).comp continuous_subtype_val)
  have hm (i : ℕ) : |normTerms F i| ≤ |terms a c (a+r) i| := by
    rw [normTerms,abs_of_nonneg (p066_l11 (hb (i+1) (by omega)))]
    apply supNormLe (abs_nonneg _)
    intro x
    have hx : |x.val-a| ≤ r := abs_le.mpr
      ⟨by linarith [x.property.1],by linarith [x.property.2]⟩
    change |c i * (x.val-a)^i| ≤ |c i * (a+r-a)^i|
    rw [abs_mul,abs_mul,abs_pow,abs_pow,add_sub_cancel_left,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  obtain ⟨u,hu,hcu⟩ := theorem_3_5_7 (distLaws _) hb ht (corollary_7_3_2 hm h).choose
  have he : u = fun x : I => PowerSeriesSum a c x := by
    funext x
    exact (sumOfConvergentTerms (a := a) (c := c) (x := x)
      (remark_3_5_3.mp (p065_l59 hu) x)).symm
  rw [he] at hu hcu
  exact ⟨hu,continuousOn_iff_continuous_restrict.mpr (continuousBridge.mp hcu)⟩

theorem theorem_4_1_6_c_uniform (a : ℝ) (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a c) (PowerSeriesSum a c) ∧
    ContinuousOn (PowerSeriesSum a c) (Icc (a-r) (a+r)) :=
  powerSeriesMTest hr.le (theorem_4_1_6_b (by rwa [add_sub_cancel_left,abs_of_pos hr]))

abbrev UniformOnSmallerIntervals := @theorem_4_1_6_c_uniform

theorem smallerRadius (hx : x ∈ convergenceInterval a c) :
    ∃ r > 0, ENNReal.ofReal r < Radius c ∧ x ∈ Ioo (a-r) (a+r) := by
  obtain ⟨r,_,hr,hR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  obtain ⟨hu,hp⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp hr
  obtain ⟨hl,hh⟩ := abs_lt.mp hu
  exact ⟨r,hp,hR,by constructor <;> linarith⟩

theorem theorem_4_1_6_c (a : ℝ) (c : ℕ → ℝ) :
    ContinuousOn (PowerSeriesSum a c) (convergenceInterval a c) := by
  intro x hx
  obtain ⟨r,hr,hR,hx⟩ := smallerRadius hx
  have hn := Icc_mem_nhds hx.1 hx.2
  exact (((theorem_4_1_6_c_uniform a hr hR).2 x
    (Ioo_subset_Icc_self hx)).continuousAt hn).continuousWithinAt

abbrev ContinuousPowerSeriesSum := theorem_4_1_6_c
abbrev exercise_4_1_1_c_uniform := @theorem_4_1_6_c_uniform
abbrev VerifyUniformPowerSeries := @exercise_4_1_1_c_uniform
abbrev exercise_4_1_1_c := theorem_4_1_6_c
abbrev VerifyContinuousPowerSeries := exercise_4_1_1_c

end

end Tao.Analysis2.Chapter04
