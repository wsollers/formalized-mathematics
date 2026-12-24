import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter09.FunctionMetrics

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology

variable {a b : ℝ} {u : ℕ → SegmentFunction a b} {f : Icc a b → ℝ}

-- PDF 38:34–41. The maximum in (9.9) is attained by compactness.
abbrev p038_l36 := @p020_l24

-- PDF 39:3–9. In (9.10) the threshold must work for all arguments.
-- To recover a strict bound on the maximum, use a maximizing point.
theorem p039_l06 (ab : a ≤ b) (u : ℕ → SegmentFunction a b) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N, ∀ x, |u m x - u n x| < ε := by
  rw [definition_9_5_1]
  constructor
  · intro cauchy ε positive
    obtain ⟨N,small⟩ := cauchy ε positive
    refine ⟨N,fun m hm n hn x => ?_⟩
    exact ((p038_l36 ab (u m) (u n)).2 ⟨x,rfl⟩).trans_lt (small m hm n hn)
  intro pairwise ε positive
  obtain ⟨N,small⟩ := pairwise ε positive
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨x,maximum⟩ := (p038_l36 ab (u m) (u n)).1
  exact maximum ▸ small m hm n hn x

-- PDF 39:10–19. Define (9.11) one scalar limit at a time.
theorem p039_l10 (ab : a ≤ b) (cauchy : CauchySeq u) (x : Icc a b) :
    CauchySeq (fun n => u n x) := by
  apply (definition_9_5_1 _).mpr
  intro ε positive
  obtain ⟨N,small⟩ := (p039_l06 ab u).mp cauchy ε positive
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  exact small m hm n hn x

theorem p039_l15 (ab : a ≤ b) (cauchy : CauchySeq u) :
    ∃ f : Icc a b → ℝ, ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  choose f limits using fun x => (definition_9_5_3 ℝ).mp example_9_5_1 _ (p039_l10 ab cauchy x)
  exact ⟨f,limits⟩

-- PDF 39:20–26. Keep N and n fixed and pass to the limit in m.
-- The non-strict inequality in (9.12) survives this passage.
theorem p039_l23 (limits : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    {ε : ℝ} {N : ℕ} (small : ∀ m > N, ∀ n > N, ∀ x, |u m x - u n x| < ε)
    (n : ℕ) (hn : n > N) (x : Icc a b) : |f x - u n x| ≤ ε := by
  apply le_of_tendsto ((limits x).sub_const (u n x)).abs
  filter_upwards [eventually_gt_atTop N] with m hm
  exact (small m hm n hn x).le

-- PDF 39:27–37. Write y for the point x + h in the interval.
lemma p039_l29 (f g : Icc a b → ℝ) (x y : Icc a b) :
    f y - f x = f y - g y + (g y - g x) + (g x - f x) := by ring

lemma p039_l34 (f g : Icc a b → ℝ) (x y : Icc a b) :
    |f y - f x| ≤ |f y - g y| + |g y - g x| + |g x - f x| := by
  rw [p039_l29 f g]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

-- PDF 39:38–45. One continuous approximant controls the middle
-- term. The two outer terms have the same uniform bound.
theorem p039_l38 (ab : a ≤ b) (cauchy : CauchySeq u)
    (limits : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro x ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨N,small⟩ := (p039_l06 ab u).mp cauchy _ third
  let n := N + 1
  have error := p039_l23 limits small n (Nat.lt_succ_self N)
  obtain ⟨δ,radius,close⟩ := Metric.continuous_iff.mp (u n).continuous x _ third
  refine ⟨δ,radius,fun y near => ?_⟩
  have middle := close y near
  rw [Real.dist_eq] at middle ⊢
  apply (p039_l34 f (u n) x y).trans_lt
  rw [abs_sub_comm (u n x)]
  linarith [error x,error y]

-- PDF 39:46. Now that f belongs to C[a,b], the same estimate
-- proves convergence to f in the given metric.
theorem example_9_5_4 (ab : a ≤ b) : CompleteSpace (SegmentFunction a b) := by
  apply (definition_9_5_3 _).mpr
  intro u cauchy
  obtain ⟨f,limits⟩ := p039_l15 ab cauchy
  let limit : SegmentFunction a b := ⟨f,p039_l38 ab cauchy limits⟩
  refine ⟨limit,Metric.tendsto_atTop.mpr ?_⟩
  intro ε positive
  obtain ⟨N,small⟩ := (p039_l06 ab u).mp cauchy _ (half_pos positive)
  refine ⟨N+1,fun n hn => ?_⟩
  rw [dist_comm]
  exact ((p020_l33 ab limit (u n) _).mpr (p039_l23 limits small n hn)).trans_lt
    (half_lt_self positive)

abbrev UniformDistanceMaximum := @p038_l36
abbrev UniformCauchyCondition := @p039_l06
abbrev CauchyAtEachPoint := @p039_l10
abbrev PointwiseLimitExists := @p039_l15
abbrev UniformLimitEstimate := @p039_l23
abbrev IncrementThroughApproximant := @p039_l29
abbrev ThreeTermIncrementBound := @p039_l34
abbrev ContinuousLimitByThirds := @p039_l38
abbrev CompleteUniformMetric := @example_9_5_4

end
end Zorich.MathematicalAnalysis2.Chapter09
