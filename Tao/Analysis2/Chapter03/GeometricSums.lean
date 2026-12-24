import Tao.Analysis2.Chapter03.GeometricPartial

/-! Exercise 3.2.2(b,c). The geometric series begins at exponent one (PDF 59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set

theorem exercise_3_2_2_c_closed :
    (∀ x : ℝ, |x| = 1 → ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L) ∧
    (¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f) ∧
    ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      UniformLimitIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
  have divergence (x : ℝ) (endpoint : |x| = 1) :
      ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L := by
    rintro ⟨L, converges⟩
    obtain ⟨N, _, close⟩ := converges (1 / 3) (by norm_num)
    have first : |geometricPartial N x - L| ≤ 1 / 3 := close N le_rfl
    have next : |geometricPartial (N + 1) x - L| ≤ 1 / 3 := close (N + 1) (by omega)
    have gap : |geometricPartial (N + 1) x - geometricPartial N x| = 1 := by
      unfold geometricPartial
      rw [Finset.sum_range_succ, add_sub_cancel_left, abs_pow, endpoint, one_pow]
    have small := abs_sub_le (geometricPartial (N + 1) x) L (geometricPartial N x)
    rw [abs_sub_comm L (geometricPartial N x), gap] at small
    linarith
  have noPointwise : ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
    rintro ⟨f, pointwise⟩
    exact divergence 1 abs_one ⟨_, pointwise ⟨1, by norm_num⟩⟩
  refine ⟨divergence, noPointwise, ?_⟩
  rintro ⟨f, uniform⟩
  exact noPointwise ⟨f, exercise_3_2_2_a example_1_1_4 uniform⟩

abbrev GeometricEndpointDivergence := exercise_3_2_2_c_closed

theorem p053_l15 :
    (∀ {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f}, MetricLaws ρ →
      UniformLimitIn ρ F f → PointwiseIn ρ F f) ∧
    ∃ F : ℕ → openSegment → ℝ, (∃ f, PointwiseIn RealDistance F f) ∧
      ¬ ∃ f, UniformLimitIn RealDistance F f :=
  ⟨fun hρ h => exercise_3_2_2_a hρ h,openPower,⟨_,exercise_3_2_2_b.1⟩,exercise_3_2_2_b.2⟩

abbrev StrictlyStrongerUniformConvergence := @p053_l15

end

end Tao.Analysis2.Chapter03
