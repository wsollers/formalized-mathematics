import Tao.Analysis2.Chapter05.SquareWaveError

/-! Exercise 5.2.5 (PDF 113). On each side of the high half of
the square wave use a ramp of length δ. The error is bounded by
one on the ramps and zero in the two constant regions, up to the
single endpoint of the period. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Tao.Analysis1.Chapter11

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

theorem rampRightError (hδ : 0 < δ) : rightError (rampWave δ) = 0 := by
  have hc := rightErrorIntegral (rampPeriodic hδ).2
  have hu := RIcc (show (1:ℝ)/2 ≤ 1 by norm_num) 0
  rw [zero_mul] at hu
  apply hc.unique
  apply hu.congr
  intro x hx
  simp only [rampFormula hδ ⟨by linarith [hx.1],hx.2⟩,rampLow hδ (.inr hx.1),
    Complex.ofReal_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

theorem rampErrorBound (hδ : 0 < δ) (hs : δ ≤ 1/4) :
    waveError (rampWave δ) ≤ 2*δ := by
  rw [waveError,rampRightError hδ,add_zero]
  have h := leftErrorIntegral (rampPeriodic hδ).2
  have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖rampWave δ x - 1‖^2 ≤ 1 := by
    rw [rampFormula hδ hx,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    obtain ⟨hl,hr⟩ := rampBounds δ x
    nlinarith
  have hl := h.restrict boxCC (Icc_subset_Icc le_rfl (show δ ≤ 1/2 by linarith))
  have hr := h.restrict boxCC (Icc_subset_Icc (show 0 ≤ 1/2-δ by linarith) le_rfl)
  have hl' := hl.mono (RIcc hδ.le 1) (fun x hx => hu x ⟨hx.1,by linarith [hx.2]⟩)
  have hr' := hr.mono (RIcc (show 1/2-δ ≤ 1/2 by linarith) 1)
    (fun x hx => hu x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hm : RI (Icc δ (1/2-δ)) (fun t => ‖rampWave δ t - 1‖^2) 0 := by
    have hz := RIcc (show δ ≤ 1/2-δ by linarith) 0
    rw [zero_mul] at hz
    apply hz.congr
    intro t ht
    have hf := rampFormula hδ (x := t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp [hf,rampHigh hδ ht]
  have he := h.unique ((RI.append hl hm hδ.le (by linarith)).append hr (by linarith) (by linarith))
  linarith

end

end Tao.Analysis2.Chapter05
