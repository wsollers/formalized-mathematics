import Tao.Analysis2.Chapter03.UniformSeriesTest

/-! Example 3.5.8. The geometric series on a smaller closed interval (PDF 66). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

variable {r : ℝ}

abbrev centeredSegment (r : ℝ) := Icc (-r) r

def centeredPower (r : ℝ) (n : ℕ) (x : ↥(centeredSegment r)) := (x : ℝ)^n

theorem p066_l26 (hr : 0 < r) (n : ℕ) :
    ContinuousIn dist RealDistance (centeredPower r n) ∧
    BoundedRangeIn RealDistance (centeredPower r n) ∧ SupNorm (centeredPower r n) = r^n := by
  have h (x : ↥(centeredSegment r)) : |centeredPower r n x| ≤ r^n := by
    rw [centeredPower,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr x.property) n
  have hb := boundedByConstant (pow_nonneg hr.le n) h
  refine ⟨continuousBridge.mpr (continuous_subtype_val.pow n),hb,
    le_antisymm (supNormLe (pow_nonneg hr.le n) h) ?_⟩
  have hx := absLeSupNorm hb ⟨r,by linarith,le_rfl⟩
  change |r^n| ≤ _ at hx
  rwa [abs_of_nonneg (pow_nonneg hr.le n)] at hx

abbrev NormOfPowerOnClosedSegment := @p066_l26

theorem p066_l27 (hr : 0 < r) (hr' : r < 1) :
    Absolute (fun i : ℕ => r^(i+1)) ∧ SeriesConverges (fun i : ℕ => r^(i+1)) := by
  apply theorem_7_5_1_a 1
  have ht : UpperLimit (LabelledRoots 1 (fun i : ℕ => r^(i+1))) ≤ (r : EReal) := by
    apply (aboveInf _ 0).trans
    apply upperBound
    intro i _
    apply EReal.coe_le_coe_iff.mpr
    change |r^(0+i+1)| ^ (((i+0+1 : ℕ) : ℝ)⁻¹) ≤ r
    rw [zero_add,add_zero,abs_of_nonneg (pow_nonneg hr.le _),
      Real.pow_rpow_inv_natCast hr.le (by omega : i+1 ≠ 0)]
  exact ht.trans_lt (by exact_mod_cast hr')

abbrev GeometricNormRootTest := @p066_l27

theorem example_3_5_8 (hr : 0 < r) (hr' : r < 1) :
    UniformSeries (centeredPower r) (fun x => (x : ℝ)/(1-x)) ∧
    ContinuousIn dist RealDistance (fun x : ↥(centeredSegment r) => (x : ℝ)/(1-x)) := by
  have he : normTerms (centeredPower r) = fun i => r^(i+1) :=
    funext fun i => (p066_l26 hr (i+1)).2.2
  have hs : SeriesConverges (normTerms (centeredPower r)) := by
    rw [he]
    exact (p066_l27 hr hr').2
  obtain ⟨f,hf,hc⟩ := theorem_3_5_7 (distLaws _) (fun n _ => (p066_l26 hr n).2.1)
    (fun n _ => (p066_l26 hr n).1) hs
  have hpt : PointwiseSeries (centeredPower r) (fun x => (x : ℝ)/(1-x)) := by
    intro x
    exact example_3_5_4.1 ⟨x.val,by linarith [x.property.1],by linarith [x.property.2]⟩
  have h := p057_l07 example_1_1_4 (p065_l59 hf) hpt
  subst f
  exact ⟨hf,hc⟩

abbrev UniformClosedGeometricSeries := @example_3_5_8

end

end Tao.Analysis2.Chapter03
