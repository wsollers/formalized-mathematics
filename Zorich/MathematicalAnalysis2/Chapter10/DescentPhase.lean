import Zorich.MathematicalAnalysis2.Chapter10.InitialBrachistochroneArc
import Zorich.MathematicalAnalysis2.Chapter10.CycloidTransitTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory Topology Filter

-- PDF 112:53–113:5. The ordinary derivative test applies between
-- the finitely many exceptional parameters. Join at each exception
-- by continuity.
theorem descentIncrementNonnegative {u v : ℝ} {F : ℝ → ℝ} {E : Set ℝ}
    (exceptions : E.Finite) (ordered : u ≤ v) (continuous : ContinuousOn F (Icc u v))
    (rate : ∀ t ∈ Ioo u v, t ∉ E → ∃ d : ℝ, HasDerivAt F d t ∧ 0 ≤ d) :
    F u ≤ F v := by
  induction E, exceptions using Set.Finite.induction_on generalizing u v with
  | empty =>
    rcases ordered.eq_or_lt with rfl | strict
    · exact le_rfl
    have derivative (t : ℝ) (inside : t ∈ Ioo u v) : HasDerivAt F (deriv F t) t :=
      (rate t inside (notMem_empty _)).choose_spec.1.differentiableAt.hasDerivAt
    obtain ⟨t, inside, slope⟩ := exists_hasDerivAt_eq_slope F (deriv F) strict continuous derivative
    obtain ⟨d, value, positive⟩ := rate t inside (notMem_empty _)
    rw [value.deriv] at slope
    rw [eq_div_iff (sub_pos.mpr strict).ne'] at slope
    exact sub_nonneg.mp (slope ▸ mul_nonneg positive (sub_nonneg.mpr ordered))
  | @insert z E _ _ previous =>
    by_cases member : z ∈ Ioo u v
    · exact (previous member.1.le (continuous.mono (Icc_subset_Icc_right member.2.le))
        (fun t ht good => rate t ⟨ht.1, ht.2.trans member.2⟩
          (by simp [ht.2.ne, good]))).trans
        (previous member.2.le (continuous.mono (Icc_subset_Icc_left member.1.le))
          (fun t ht good => rate t ⟨member.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', good])))
    apply previous ordered continuous
    intro t ht good
    have different : t ≠ z := fun equal => member (equal ▸ ht)
    exact rate t ht (by simp [different, good])

variable {g r a b : ℝ} {p : descentTrack}

-- Use half the cycloid parameter, measured by elapsed time.
def descentPhase (g r a : ℝ) (p : descentTrack) (t : ℝ) :=
  descentTrackTime g a t p / (2 * √(r / g))

theorem phaseStart (g r a : ℝ) (p : descentTrack) : descentPhase g r a p a = 0 := by
  simp [descentPhase, descentTrackTime]

theorem phaseContinuous (path : AdmissibleDescent g a b p) (ordered : a ≤ b) (r : ℝ) :
    ContinuousOn (descentPhase g r a p) (Icc a b) := by
  have continuous := intervalIntegral.continuousOn_primitive_interval'
    path.finiteTime left_mem_uIcc
  rw [uIcc_of_le ordered] at continuous
  exact continuous.div_const _

theorem phaseMonotone (path : AdmissibleDescent g a b p) (r : ℝ) :
    MonotoneOn (descentPhase g r a p) (Icc a b) := by
  intro x hx y hy ordered
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2 * √(r/g))
  have first := (path.split hx).1
  have middle := ((path.split hx).2.split ⟨ordered, hy.2⟩).1
  unfold descentTrackTime
  rw [← intervalIntegral.integral_add_adjacent_intervals first.finiteTime middle.finiteTime]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ordered
    (fun _ _ => div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

theorem phaseDerivative (gravity : 0 < g) (radius : 0 < r) (path : AdmissibleDescent g a b p)
    {t : ℝ} (inside : t ∈ Ioo a b) (depth : 0 < (p t).1) (smooth : ContDiffAt ℝ 1 p t) :
    let d := descentTimeElement g p t / (2 * √(r / g))
    HasDerivAt (descentPhase g r a p) d t ∧ 0 ≤ d ∧
    (deriv p t).1 ^ 2 + (deriv p t).2 ^ 2 = 8 * r * (p t).1 * d ^ 2 := by
  have velocity : ContinuousAt (deriv p) t :=
    (smooth.derivWithin (m := 0) (by simp)).continuousAt
  have continuous : ContinuousAt (descentTimeElement g p) t :=
    ((velocity.fst.pow 2).add (velocity.snd.pow 2)).sqrt.div
      (continuousAt_const.mul smooth.continuousAt.fst).sqrt (by positivity)
  have integrable := (path.split (Ioo_subset_Icc_self inside)).1.finiteTime
  have measurable : StronglyMeasurableAtFilter (descentTimeElement g p) (𝓝 t) volume :=
    ⟨Icc a b, Icc_mem_nhds inside.1 inside.2, ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (inside.1.trans inside.2).le).mp path.finiteTime).1⟩
  refine ⟨(intervalIntegral.integral_hasDerivAt_right integrable measurable continuous).div_const _,
    by unfold descentTimeElement; positivity, ?_⟩
  simp only [descentTimeElement, div_pow, mul_pow, sq_sqrt (by positivity :
    0 ≤ (deriv p t).1 ^ 2 + (deriv p t).2 ^ 2), sq_sqrt (by positivity : 0 ≤ 2 * g * (p t).1),
    sq_sqrt (by positivity : 0 ≤ r / g)]
  field_simp
  ring

end
end Zorich.MathematicalAnalysis2.Chapter10
