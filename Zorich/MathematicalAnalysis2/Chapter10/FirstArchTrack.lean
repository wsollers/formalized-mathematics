import Zorich.MathematicalAnalysis2.Chapter10.DescentPhase

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory

variable {r T g : ℝ}

-- PDF 112:53–113:5. The first arch from the calculation on
-- PDF 111 is an admissible trial arc, even past its deepest point.
-- For Problem 6 also allow arrival at the level of release.
-- Positivity of depth is needed only in the open time interval.
theorem closedFirstArchTrack (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioc 0 (2 * π)) :
    AdmissibleDescent g 0 T (descentCycloid r) ∧
    descentTrackTime g 0 T (descentCycloid r) = T * √(r / g) := by
  have regular : ContDiff ℝ 1 (descentCycloid r) := by
    unfold descentCycloid
    fun_prop
  have positive (s : ℝ) (inside : s ∈ Ioo 0 T) : 0 < (descentCycloid r s).1 :=
    mul_pos radius (firstArchDepthPositive ⟨inside.1, inside.2.trans_le early.2⟩)
  have density : EqOn (descentTimeElement g (descentCycloid r))
      (fun _ => √(r / g)) (uIoo 0 T) := by
    rw [uIoo_of_le early.1.le]
    intro t member
    have depth : HasDerivAt (cycloidDepth r) (r * sin t) t := by
      have rate := ((hasDerivAt_cos t).const_sub 1).const_mul r
      rw [neg_neg] at rate
      exact rate
    have across : HasDerivAt (cycloidHorizontal r 0) (r * (1 - cos t)) t :=
      ((((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul r).add_const 0)
    have velocity : HasDerivAt (descentCycloid r) (r * sin t, r * (1 - cos t)) t := by
      have pair := depth.prodMk across
      simp only [cycloidHorizontal, add_zero] at pair
      exact pair
    have value := cycloidDensityAtPositiveDepth gravity radius
      (show 0 < cycloidDepth r t from positive t member)
    rw [cycloidTimeDensity, depth.deriv, across.deriv] at value
    rw [descentTimeElement, velocity.deriv]
    exact value
  refine ⟨⟨regular.continuous.continuousOn, ?_, ⟨∅, finite_empty, fun s hs _ =>
    ⟨positive s hs, regular.contDiffAt⟩⟩, intervalIntegrable_const.congr_uIoo density.symm⟩, ?_⟩
  · exact fun t _ => mul_nonneg radius.le (sub_nonneg.mpr (cos_le_one t))
  rw [descentTrackTime, intervalIntegral.integral_congr_uIoo density,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem firstArchTrack (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioo 0 (2 * π)) :
    AdmissibleDescent g 0 T (descentCycloid r) ∧
    descentTrackTime g 0 T (descentCycloid r) = T * √(r / g) :=
  closedFirstArchTrack gravity radius (Ioo_subset_Ioc_self early)

-- Apply Problem 5(c) to a point of positive depth. It allows
-- the competitor on its own interval, with the doubled tangent
-- angle of (10.92) as parameter.
theorem initialPhaseBound {p : descentTrack} {a b z : ℝ} (gravity : 0 < g)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b (p a) (p b)) p)
    (member : z ∈ Icc a b) (radius : 0 < r) (early : T ∈ Ioo 0 (2 * π))
    (finish : descentCycloid r T = p z) :
    descentPhase g r a p z ≤ T / 2 := by
  obtain ⟨candidate, time⟩ := firstArchTrack gravity radius early
  have start : descentCycloid r 0 = p a := by simp [descentCycloid, origin]
  have compare := initialTrackComparison path minimum member early.1
    (show descentCycloid r ∈ descendingTracks g 0 T (p a) (p z) from ⟨candidate, start, finish⟩)
  rw [time] at compare
  rw [descentPhase, div_le_iff₀ (by positivity : 0 < 2 * √(r / g))]
  linarith

end
end Zorich.MathematicalAnalysis2.Chapter10
