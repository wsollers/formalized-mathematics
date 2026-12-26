import Zorich.MathematicalAnalysis2.Chapter10.IncrementBisection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : ℝ → Y} {g : ℝ → ℝ}

-- The increments of the real comparison function add exactly.
omit [NormedSpace ℝ Y] in
private theorem combineComparison (a b c : ℝ)
    (left : ‖f b - f a‖ ≤ g b - g a) (right : ‖f c - f b‖ ≤ g c - g b) :
    ‖f c - f a‖ ≤ g c - g a := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f b) _).trans
  simpa only [sub_add_sub_cancel] using add_le_add right left

private theorem comparisonOfSlopes {a b : ℝ} (ordered : a ≤ b)
    (bound : ‖slope f a b‖ ≤ slope g a b) : ‖f b - f a‖ ≤ g b - g a := by
  rcases ordered.eq_or_lt with same | strict
  · simp [same]
  have positive := sub_pos.mpr strict
  rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos positive,
    slope_def_field, ← div_eq_inv_mul] at bound
  exact (div_le_div_iff_of_pos_right positive).mp bound

-- Repeat the bisection of Theorem 1 on a closed interior subinterval.
-- A failing interval split at its limiting point has at least one
-- failing piece, contradicting the nearby slope comparisons.
private theorem comparisonByBisection {a b : ℝ} (ordered : a ≤ b)
    (localBound : ∀ z ∈ Icc a b, ∀ᶠ t in 𝓝[≠] z, ‖slope f z t‖ ≤ slope g z t) :
    ‖f b - f a‖ ≤ g b - g a := by
  by_contra! failure
  obtain ⟨u, v, z, inside, _, _, _, _, _, left, right, intervals⟩ :=
    bisectFailingIncrements f (fun l r => g r - g l)
      (fun l m r => combineComparison l m r) ordered failure
  have near := eventually_nhdsWithin_iff.mp (localBound z inside)
  obtain ⟨n, first, last⟩ := ((left.eventually near).and (right.eventually near)).exists
  obtain ⟨lower, upper, fails⟩ := intervals n
  apply fails.not_ge
  apply combineComparison (u n) z (v n)
  · rcases lower.eq_or_lt with same | strict
    · simp [same]
    apply comparisonOfSlopes lower
    rw [slope_comm f, slope_comm g]
    exact first strict.ne
  rcases upper.eq_or_lt with same | strict
  · simp [← same]
  exact comparisonOfSlopes upper (last strict.ne')

-- PDF 96:25–30. Supplied solution. Use g(t) + εt to obtain strict
-- derivative comparison on [ε,1−ε]. Then pass to the two endpoints.
theorem exercise_10_4_1 (curve : ContinuousOn f (Icc (0 : ℝ) 1))
    (comparison : ContinuousOn g (Icc (0 : ℝ) 1))
    (curveDerivative : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (comparisonDerivative : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (bound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv f t‖ ≤ deriv g t) :
    ‖f 1 - f 0‖ ≤ g 1 - g 0 := by
  have source : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have target : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using source.const_sub 1
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/2 :=
    Eventually.and self_mem_nhdsWithin (source.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  have left : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨source, near.mono (fun ε small => by
      constructor <;> linarith [small.1, small.2])⟩
  have right : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨target, near.mono (fun ε small => by
      constructor <;> linarith [small.1, small.2])⟩
  have increment := (((curve 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp right).sub
    ((curve 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp left)).norm
  have upper := (((comparison 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp right).add
    (source.mul target)).sub (((comparison 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp left).add
      (source.mul source))
  simp only [zero_mul, add_zero] at upper
  apply le_of_tendsto_of_tendsto increment upper
  filter_upwards [near] with ε small
  apply comparisonByBisection (f := f) (g := fun t => g t + ε * t)
    (by linarith [small.2] : ε ≤ 1 - ε)
  intro z member
  have inside : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨small.1.trans_le member.1, member.2.trans_lt (by linarith [small.1])⟩
  have strict : ‖deriv f z‖ < deriv g z + ε * 1 := by
    linarith [bound z inside, small.1]
  have limit := ((comparisonDerivative z inside).hasDerivAt.add
    ((hasDerivAt_id' z).const_mul ε)).tendsto_slope
  exact ((curveDerivative z inside).hasDerivAt.tendsto_slope.norm.eventually_lt limit strict).mono
      (fun _ inequality => inequality.le)

abbrev CurveIncrementComparison := @exercise_10_4_1

end
end Zorich.MathematicalAnalysis2.Chapter10
