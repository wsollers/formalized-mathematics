import Tao.Analysis2.Chapter05.SquareWaveError

/-! Exercise 5.2.5 (PDF 113). On each side of the high half of
the square wave use a ramp of length δ. The error is bounded by
one on the ramps and zero in the two constant regions, up to the
single endpoint of the period. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter03

variable {δ : ℝ}

def rampLevel (δ x : ℝ) := max 0 (min 1 (min (x/δ) ((1/2-x)/δ)))

def rampWave (δ : ℝ) := periodize (fun x => (rampLevel δ x:ℂ))

theorem rampBounds (δ x : ℝ) : 0 ≤ rampLevel δ x ∧ rampLevel δ x ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem rampLow (hδ : 0 < δ) {x : ℝ} (hx : x ≤ 0 ∨ 1/2 ≤ x) : rampLevel δ x = 0 := by
  apply max_eq_left
  apply min_le_of_right_le
  rcases hx with h|h
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg h hδ.le)
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le)

theorem rampHigh (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Icc δ (1/2-δ)) : rampLevel δ x = 1 := by
  apply le_antisymm (rampBounds ..).2
  exact le_max_of_le_right (le_min le_rfl (le_min ((one_le_div hδ).mpr hx.1)
    ((one_le_div hδ).mpr (by linarith [hx.2]))))

theorem rampEnds (hδ : 0 < δ) : (rampLevel δ 0:ℂ) = (rampLevel δ 1:ℂ) := by
  rw [rampLow hδ (.inl le_rfl),rampLow hδ (.inr (by norm_num))]

theorem rampPeriodic (hδ : 0 < δ) : ContinuousPeriodic (rampWave δ) := by
  apply periodizeContinuous (rampEnds hδ)
  unfold rampLevel
  fun_prop

theorem rampFormula (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    rampWave δ x = (rampLevel δ x:ℂ) :=
  periodizeOnClosed (f := fun t => (rampLevel δ t:ℂ)) (rampEnds hδ) hx

theorem rampRightError (positive : 0 < δ) : rightError (rampWave δ) = 0 := by
  have actual := rightErrorIntegral (rampPeriodic positive).2
  have zero : RiemannArea (fun t => ‖rampWave δ t‖ ^ 2) (1/2) 1 0 := by
    apply (RiemannArea.zero (by norm_num : (1:ℝ)/2 ≤ 1)).congr
    intro x hx
    simp [rampFormula positive ⟨by linarith [hx.1], hx.2⟩, rampLow positive (.inr hx.1)]
  exact actual.lower.unique zero.lower

theorem rampErrorBound (positive : 0 < δ) (narrow : δ ≤ 1/4) :
    waveError (rampWave δ) ≤ 2 * δ := by
  rw [waveError, rampRightError positive, add_zero]
  have periodic := rampPeriodic positive
  have high := leftErrorIntegral periodic.2
  have bounded (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖rampWave δ x - 1‖ ^ 2 ≤ 1 := by
    rw [rampFormula positive hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    obtain ⟨lower, upper⟩ := rampBounds δ x
    nlinarith
  have continuous : Continuous (fun x => ‖rampWave δ x - 1‖ ^ 2) :=
    (periodic.2.sub continuous_const).norm.pow 2
  have first := continuousComponentArea positive.le continuous
  have last := continuousComponentArea (show 1/2-δ ≤ 1/2 by linarith) continuous
  have firstBound := first.mono (RiemannArea.constant positive.le 1)
    (fun x hx => bounded x ⟨hx.1, by linarith [hx.2]⟩)
  have lastBound := last.mono (RiemannArea.constant last.ordered 1)
    (fun x hx => bounded x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have middle : RiemannArea (fun t => ‖rampWave δ t - 1‖ ^ 2) δ (1/2-δ) 0 := by
    apply (RiemannArea.zero (show δ ≤ 1/2-δ by linarith)).congr
    intro t ht
    have formula := rampFormula positive (x := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [formula, rampHigh positive ht]
  have prefixArea := continuousComponentArea (show (0:ℝ) ≤ 1/2-δ by linarith) continuous
  rw [← high.sumAtCut prefixArea last, ← prefixArea.sumAtCut first middle]
  linarith

end

end Tao.Analysis2.Chapter05
