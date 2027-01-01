import OSearcoid.MetricSpaces.Chapter11.Polygons

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Chapter03

def disks := closedBall (1 : ℂ) 1 ∪ closedBall (-1 : ℂ) 1

theorem p218_l32 (a b : ℂ) (first : a ∈ disks) (second : b ∈ disks) :
    segment ℝ a 0 ⊆ disks ∧ segment ℝ 0 b ⊆ disks := by
  have radial (z : ℂ) (member : z ∈ disks) : segment ℝ 0 z ⊆ disks := by
    rcases member with right | left
    · exact ((convex_closedBall _ _).segment_subset (by simp) right).trans subset_union_left
    exact ((convex_closedBall _ _).segment_subset (by simp) left).trans subset_union_right
  rw [segment_symm ℝ a 0]
  exact ⟨radial a first, radial b second⟩
abbrev TwoSegmentsThroughZeroJoinAnyTwoPointsInTheTangentDisks := p218_l32

private theorem verticalOutside {t : ℝ} (nonzero : t ≠ 0) :
    (⟨0,t⟩ : ℂ) ∉ disks := by
  rintro (right | left)
  · have squared := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp right) 2
    norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply] at squared
    nlinarith [sq_pos_of_ne_zero nonzero]
  have squared := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp left) 2
  norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply] at squared
  nlinarith [sq_pos_of_ne_zero nonzero]

theorem example_11_9_2_disks : PolygonallyConnected disks ∧ ¬ Convex ℝ disks := by
  constructor
  · intro a first b second
    obtain ⟨left, right⟩ := p218_l32 _ _ first second
    exact (reachIff first).mp (.tail (.single left) right)
  intro convex
  have up (x : ℝ) : dist (⟨x, 1⟩ : ℂ) (x : ℂ) = 1 := by
    have vertical : (⟨x, 1⟩ : ℂ) - (x : ℂ) = Complex.I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, vertical, Complex.norm_I]
  have first : (⟨1, 1⟩ : ℂ) ∈ disks := .inl (by rw [mem_closedBall]; simpa using (up 1).le)
  have last : (⟨-1, 1⟩ : ℂ) ∈ disks := .inr (by rw [mem_closedBall]; simpa using (up (-1)).le)
  have middle := convex first last (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  apply verticalOutside (t := 1) one_ne_zero
  convert middle using 1
  apply Complex.ext <;> norm_num
abbrev TangentClosedUnitDisksArePolygonallyConnectedButNotConvex := example_11_9_2_disks

theorem exercise_11_3 : IsPreconnected disks ∧ ¬ IsPreconnected (interior disks) := by
  refine ⟨(theorem_11_9_3 example_11_9_2_disks.1).2, fun connected => ?_⟩
  have left : (-1 : ℂ) ∈ interior disks :=
    interior_maximal (ball_subset_closedBall.trans subset_union_right) isOpen_ball
      (mem_ball_self zero_lt_one)
  have right : (1 : ℂ) ∈ interior disks :=
    interior_maximal (ball_subset_closedBall.trans subset_union_left) isOpen_ball
      (mem_ball_self zero_lt_one)
  obtain ⟨z, member, vertical⟩ := connected.intermediate_value left right
    Complex.continuous_re.continuousOn (show (0:ℝ) ∈ Icc (-1:ℂ).re (1:ℂ).re by norm_num)
  have zero : z = 0 := by
    have height : z.im = 0 := by
      by_contra nonzero
      apply verticalOutside nonzero
      convert interior_subset member using 1
      apply Complex.ext <;> simp [vertical]
    exact Complex.ext vertical height
  rw [zero] at member
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp member)
  apply verticalOutside (half_pos positive).ne'
  apply inside
  rw [mem_ball, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos (half_pos positive)] using half_lt_self positive
abbrev TheInteriorOfTwoTangentDisksIsDisconnected := exercise_11_3

theorem example_11_9_2_circle : Pathwise circle ∧ ¬ PolygonallyConnected circle := by
  refine ⟨(isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
    (0 : ℂ) zero_le_one).joinedIn, ?_⟩
  have trapped (z : ℂ) (edge : segment ℝ 1 z ⊆ circle) : z = 1 := by
    have unit := (circleEquation z).mp (edge (right_mem_segment ℝ _ _))
    have middle := (circleEquation _).mp (edge
      (show (1/2 : ℝ) • (1 : ℂ) + (1/2 : ℝ) • z ∈ segment ℝ 1 z from
        ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩))
    norm_num at middle
    have real : z.re = 1 := by nlinarith
    have imaginary : z.im = 0 := by nlinarith
    exact Complex.ext real imaginary
  intro polygonal
  have atOne : (1 : ℂ) ∈ circle := by simp [circle]
  have equal := trappedVertex trapped ((reachIff atOne).mpr
    (polygonal 1 atOne (-1) (by simp [circle])))
  norm_num at equal
abbrev TheUnitCircleHasPathsButNoNonconstantPolygonalRoutes := example_11_9_2_circle

def cusp : Set Plane := {p | p = 0 ∨ 0 < p 1 ∧ p 1 ≤ (p 0)^2}
def parabola (x : ℝ) : Plane := !₂[x, x^2]

theorem p305_l82 {p : Plane} (member : p ∈ cusp) :
    segment ℝ p (parabola (p 0)) ⊆ cusp := by
  rcases member with rfl | positive
  · have top : parabola ((0 : Plane) 0) = 0 := by
      ext i; fin_cases i <;> simp [parabola]
    rw [top]
    rintro _ ⟨a,b,_,_,_,rfl⟩
    exact .inl (by simp)
  rintro _ ⟨a,b,ha,hb,weights,rfl⟩
  right
  change 0 < a * p 1 + b * (p 0)^2 ∧
    a * p 1 + b * (p 0)^2 ≤ (a * p 0 + b * p 0)^2
  rw [← add_mul, weights, one_mul]
  constructor
  · calc
      0 < p 1 := positive.1
      _ = a * p 1 + b * p 1 := by rw [← add_mul, weights, one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left positive.2 hb)
  calc
    _ ≤ a * (p 0)^2 + b * (p 0)^2 := add_le_add (mul_le_mul_of_nonneg_left positive.2 ha) le_rfl
    _ = _ := by rw [← add_mul, weights, one_mul]
abbrev VerticalSegmentsInTheCuspReachTheParabola := @p305_l82

-- The parabola is a pathwise connected set, not one path, because of Errata OSearcoid-055.
theorem p305_l85_trace : range parabola ⊆ cusp ∧ IsPathConnected (range parabola) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    by_cases zero : x = 0
    · left; ext i; fin_cases i <;> simp [parabola, zero]
    exact .inr ⟨sq_pos_of_ne_zero zero, le_rfl⟩
  exact isPathConnected_range (f := parabola) (planeMap continuous_id' (by fun_prop))
abbrev ParabolaIsAPathConnectedSubsetOfTheCusp := p305_l85_trace

theorem p305_l85_counterexample : ¬∃ f : unitInterval → Plane, Continuous f ∧ range f = range parabola := by
  rintro ⟨f, continuous, equal⟩
  have compact := isCompact_range continuous
  rw [equal] at compact
  obtain ⟨bound, upper⟩ := (compact.image
    (show Continuous (fun p : Plane => p 0) by fun_prop)).bddAbove
  exact (lt_add_one bound).not_ge (upper ⟨_, mem_range_self (f := parabola) (bound + 1), rfl⟩)
abbrev TheWholeUnboundedParabolaIsNotOneUnitIntervalTrace := p305_l85_counterexample

theorem exercise_11_9_paths : Pathwise cusp := by
  intro p first q second
  obtain ⟨inside, connected⟩ := p305_l85_trace
  have along := (connected.joinedIn _ (mem_range_self (p 0)) _ (mem_range_self (q 0))).mono inside
  exact (JoinedIn.of_segment_subset (p305_l82 first)).trans
    (along.trans (JoinedIn.of_segment_subset (p305_l82 second)).symm)
abbrev ParabolicArcsAndVerticalSegmentsJoinEveryPairInTheCusp := exercise_11_9_paths

theorem p305_l94 {s : Plane} (member : s ∈ cusp) (nonzero : s ≠ 0) :
    let t := s 1 / (2 * (s 0)^2)
    t ∈ Ioo (0 : ℝ) 1 ∧ t • s ∈ segment ℝ 0 s ∧ ((t • s) 0)^2 < (t • s) 1 ∧ t • s ∉ cusp := by
  intro t
  have bounds := member.resolve_left nonzero
  have positive := bounds.1.trans_le bounds.2
  have denominator : 0 < 2 * (s 0)^2 := by positivity
  have small : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos bounds.1 denominator, (div_lt_one denominator).mpr (by linarith [bounds.2])⟩
  have equation : t * (2 * (s 0)^2) = s 1 := div_mul_cancel₀ _ denominator.ne'
  have high : ((t • s) 0)^2 < (t • s) 1 := by
    change (t * s 0)^2 < t * s 1
    nlinarith [congrArg (fun x : ℝ => t * x) equation, mul_pos small.1 bounds.1]
  refine ⟨small, ⟨1-t,t,sub_nonneg.mpr small.2.le,small.1.le,sub_add_cancel _ _, by simp⟩,
    high, ?_⟩
  rintro (zero | inside)
  · rw [zero] at high; norm_num at high
  exact high.not_ge inside.2
abbrev APositiveFractionOfEveryNonzeroCuspPointLiesAboveTheParabola := @p305_l94

-- Only the degenerate segment remains because of Errata OSearcoid-056.
theorem p306_l03_nondegenerate {s : Plane} (edge : segment ℝ 0 s ⊆ cusp) : s = 0 := by
  by_contra different
  obtain ⟨_, inside, _, outside⟩ := p305_l94 (edge (right_mem_segment ℝ _ _)) different
  exact outside (edge inside)
abbrev OnlyDegenerateCuspSegmentsCanStartAtTheOrigin := @p306_l03_nondegenerate

theorem p306_l03_counterexample : segment ℝ (0 : Plane) 0 ⊆ cusp := by
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact .inl (by simp)
abbrev TheConstantOriginSegmentIsAllowed := p306_l03_counterexample

theorem exercise_11_9_not_polygonal : ¬ PolygonallyConnected cusp := by
  intro polygonal
  have origin : (0 : Plane) ∈ cusp := .inl rfl
  have equal := trappedVertex (fun _ edge => p306_l03_nondegenerate edge)
    ((reachIff origin).mpr (polygonal _ origin _ (p305_l85_trace.1 (mem_range_self 1))))
  have impossible := congrArg (fun p : Plane => p 0) equal
  exact one_ne_zero (α := ℝ) impossible
abbrev NoPolygonalRouteEscapesTheCuspOrigin := exercise_11_9_not_polygonal

end OSearcoid.MetricSpaces.Chapter11
