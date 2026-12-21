import OSearcoid.MetricSpaces.Chapter11.Paths

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Real Chapter03

def sinePoint (x : ℝ) : Plane := !₂[x, sin (1/x)]
def shortGraph := sinePoint '' Ioc (0 : ℝ) 1
abbrev shortCurve := shortGraph ∪ axisSegment

private theorem graphMap : ContinuousOn sinePoint (Ioi 0) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact planeMap continuous_subtype_val
    (Real.continuous_sin.comp (continuous_const.div continuous_subtype_val
      (fun t => (show 0 < t.val from t.property).ne')))

private theorem positiveGraph : sinePoint '' Ioi 0 = sineGraph := by
  ext p
  constructor
  · rintro ⟨x, positive, rfl⟩; exact ⟨positive, rfl⟩
  intro member
  refine ⟨p 0, member.1, ?_⟩
  ext i; fin_cases i
  · rfl
  exact member.2.symm

theorem p216_l25 : IsPreconnected sineGraph := by
  rw [← positiveGraph]
  exact isPreconnected_Ioi.image _ graphMap
abbrev PositiveSineGraphIsConnected := p216_l25

theorem p216_l26 : closure sineGraph = sineGraph ∪ axisSegment := by
  rw [closure_eq_self_union_frontier, show frontier sineGraph = _ from exercise_3_4,
    ← union_assoc, union_self]
abbrev FullSineGraphClosureAdjoinsTheVerticalSegment := p216_l26

theorem p305_l73 : IsPathConnected shortGraph :=
  ((convex_Ioc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨1, zero_lt_one, le_rfl⟩).image'
    (graphMap.mono fun _ member => member.1)
abbrev TruncatedPositiveSineGraphIsPathConnected := p305_l73

private theorem shortInside : shortGraph ⊆ sineGraph := by
  rw [← positiveGraph]
  exact image_mono fun _ member => member.1

theorem p305_l74 : closure shortGraph = shortCurve := by
  apply Subset.antisymm
  · intro p limit
    have upper : p 0 ≤ 1 := by
      have bounded : shortGraph ⊆ {q : Plane | q 0 ≤ 1} := by
        rintro _ ⟨x, member, rfl⟩; exact member.2
      exact closure_minimal bounded (isClosed_le (by fun_prop) continuous_const) limit
    have full := closure_mono shortInside limit
    rw [p216_l26] at full
    rcases full with point | axis
    · rw [← positiveGraph] at point
      obtain ⟨x, positive, rfl⟩ := point
      exact Or.inl ⟨x, ⟨positive, upper⟩, rfl⟩
    exact Or.inr axis
  refine union_subset subset_closure fun p axis => Metric.mem_closure_iff.mpr fun ε positive => ?_
  have limit := frontier_subset_closure (example_3_3_5_axis axis).1
  obtain ⟨q, member, near⟩ := Metric.mem_closure_iff.mp limit _ (lt_min positive zero_lt_one)
  have small := (planeGaps p q).1.trans_lt (lt_min_iff.mp near).2
  rw [axis.1, sub_zero] at small
  rw [← positiveGraph] at member
  obtain ⟨x, fromRight, rfl⟩ := member
  exact ⟨_, ⟨x, ⟨fromRight, (le_abs_self _).trans small.le⟩, rfl⟩, (lt_min_iff.mp near).1⟩
abbrev TheTruncatedGraphHasTheSameVerticalLimitSegment := p305_l74

private theorem axisConvex : Convex ℝ axisSegment := by
  intro p hp q hq a b ha hb weights
  constructor
  · change a * p 0 + b * q 0 = 0
    simp [hp.1, hq.1]
  exact (convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1) hp.2 hq.2 ha hb weights

theorem p305_l79 {S : Set Plane} (includes : axisSegment ⊆ S)
    (inside : S ⊆ sineGraph ∪ axisSegment) {p : Plane} (axis : p ∈ axisSegment) :
    connectedComponentIn (ball p (1/2) ∩ S) p = ball p (1/2) ∩ axisSegment := by
  let region := ball p (1/2) ∩ S
  let piece := connectedComponentIn region p
  have center : p ∈ ball p (1/2) := mem_ball_self (by norm_num)
  have base : p ∈ piece := mem_connectedComponentIn ⟨center, includes axis⟩
  have bounds : piece ⊆ region := connectedComponentIn_subset _ _
  refine Subset.antisymm ?_ (((convex_ball p (1/2)).inter axisConvex).isPreconnected
    |>.subset_connectedComponentIn ⟨center, axis⟩ (inter_subset_inter_right _ includes))
  intro q member
  refine ⟨(bounds member).1, ?_⟩
  rcases inside (bounds member).2 with graph | onAxis
  · obtain ⟨x, hx, y, hy, high, low⟩ := p060_l17 graph.1
    have near (t : ℝ) (pos : 0 < t) (small : t ≤ q 0) :
        |p 1 - sin (1/t)| < 1/2 := by
      obtain ⟨u, belongs, first⟩ := isPreconnected_connectedComponentIn.intermediate_value
        base member (f := fun z : Plane => z 0) (by fun_prop)
        (show t ∈ Icc (p 0) (q 0) from ⟨axis.1.symm ▸ pos.le, small⟩)
      change u 0 = t at first
      rcases inside (bounds belongs).2 with branch | vertical
      · rw [← first, ← branch.2]
        exact (planeGaps u p).2.trans_lt (bounds belongs).1
      exact (pos.ne (vertical.1.symm.trans first)).elim
    have top := near x hx.1 hx.2.le
    have bottom := near y hy.1 (hy.2.trans hx.2).le
    rw [high] at top; rw [low] at bottom
    linarith [(abs_lt.mp top).1, (abs_lt.mp bottom).2]
  exact onAxis
abbrev SmallBallComponentThroughALimitPointStaysOnTheAxis := @p305_l79

theorem p305_l76_closed : shortCurve \ shortGraph = axisSegment ∧
    IsClosed (shortCurve \ shortGraph) := by
  have equal : shortCurve \ shortGraph = axisSegment := by
    ext p
    exact ⟨fun member => member.1.resolve_left member.2,
      fun axis => ⟨.inr axis, fun branch => (shortInside branch).1.ne' axis.1⟩⟩
  refine ⟨equal, ?_⟩
  rw [equal]
  exact (isClosed_eq (show Continuous (fun p : Plane => p 0) by fun_prop) continuous_const).inter
    (isClosed_Icc.preimage (show Continuous (fun p : Plane => p 1) by fun_prop))
abbrev ThePartOffThePositiveBranchIsExactlyTheClosedVerticalSegment := p305_l76_closed

theorem p305_l76 {p q : Plane} (start : p ∈ axisSegment) (finish : q ∈ sineGraph)
    (path : Path p q) :
    let visits := Icc (0 : ℝ) 1 ∩ {t | path.extend t 0 = 0}
    IsClosed visits ∧ ∃ r, IsGreatest visits r ∧ r < 1 := by
  intro visits
  have closed : IsClosed visits := isClosed_Icc.inter
    (isClosed_eq (by have := path.continuous_extend; fun_prop) continuous_const)
  have compact := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨r, last⟩ := compact.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by change path.extend 0 0 = 0; rw [path.extend_zero, start.1]⟩
  refine ⟨closed, r, last, lt_of_le_of_ne last.1.1.2 ?_⟩
  rintro rfl
  have zero : path.extend 1 0 = 0 := last.1.2
  rw [path.extend_one] at zero
  exact finish.1.ne' zero
abbrev APathLeavingTheVerticalSegmentHasALastZeroAbscissaBeforeItsEnd := @p305_l76

theorem p305_l78 {p q : Plane} (path : Path p q) {r : ℝ} (before : r < 1) :
    ∃ δ ∈ Ioc 0 (1-r), path.extend '' Icc r (r+δ) ⊆ ball (path.extend r) (1/2) := by
  obtain ⟨radius, positive, control⟩ :=
    Metric.continuousAt_iff.mp (path.continuous_extend.continuousAt (x := r)) (1/2) (by norm_num)
  let δ := min (radius/2) (1-r)
  refine ⟨δ, ⟨lt_min (half_pos positive) (sub_pos.mpr before), min_le_right _ _⟩, ?_⟩
  rintro _ ⟨t, between, rfl⟩
  apply control
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr between.1)]
  linarith [between.2, show δ ≤ radius/2 from min_le_left _ _]
abbrev AShortClosedTimeIntervalMapsInsideTheHalfRadiusBall := @p305_l78

theorem p216_l19 {p q : Plane} (start : p ∈ axisSegment) (finish : q ∈ sineGraph) :
    ¬ JoinedIn (sineGraph ∪ axisSegment) p q := by
  rintro ⟨path, contained⟩
  have stays (t : ℝ) : path.extend t ∈ sineGraph ∪ axisSegment :=
    (range_subset_iff.mpr contained : range path ⊆ _) (by rw [← path.extend_range]; exact mem_range_self t)
  obtain ⟨r, last, before⟩ := (p305_l76 start finish path).2
  have zero : path.extend r 0 = 0 := last.1.2
  have axis : path.extend r ∈ axisSegment :=
    (stays r).resolve_left fun branch => branch.1.ne' zero
  obtain ⟨δ, bounds, inside⟩ := p305_l78 path before
  have interval := (isPreconnected_Icc (a := r) (b := r+δ)).image path.extend
    path.continuous_extend.continuousOn
  have initial : r ∈ Icc r (r+δ) := ⟨le_rfl, by linarith [bounds.1]⟩
  have final : r+δ ∈ Icc r (r+δ) := ⟨initial.2, le_rfl⟩
  have confined : path.extend '' Icc r (r+δ) ⊆
      ball (path.extend r) (1/2) ∩ (sineGraph ∪ axisSegment) := by
    rintro z hz
    refine ⟨inside hz, ?_⟩
    obtain ⟨t, _, rfl⟩ := hz
    exact stays t
  have piece := interval.subset_connectedComponentIn (mem_image_of_mem _ initial) confined
  have endpoint := piece (mem_image_of_mem _ final)
  rw [p305_l79 subset_union_right Subset.rfl axis] at endpoint
  exact (lt_add_of_pos_right r bounds.1).not_ge
    (last.2 ⟨⟨by linarith [last.1.1.1, bounds.1], by linarith [bounds.2]⟩, endpoint.2.1⟩)
abbrev NoPathCrossesFromAnyAxisPointToThePositiveSineGraph := @p216_l19

private theorem axisOrigin : (0 : Plane) ∈ axisSegment := ⟨rfl, by change (0:ℝ) ∈ Icc (-1) 1; norm_num⟩

theorem example_11_8_3 : IsPreconnected (closure sineGraph) ∧ ¬ Pathwise (closure sineGraph) := by
  refine ⟨p216_l25.closure, ?_⟩
  rw [p216_l26]
  have graph : sinePoint 1 ∈ sineGraph := ⟨zero_lt_one, rfl⟩
  exact fun joins => p216_l19 axisOrigin graph (joins _ (.inr axisOrigin) _ (.inl graph))
abbrev SineGraphClosureIsConnectedButNotPathwiseConnected := example_11_8_3

theorem example_11_9_5 : IsClosed (closure sineGraph) ∧ IsPreconnected (closure sineGraph) ∧
    ¬ Pathwise (closure sineGraph) := ⟨isClosed_closure, example_11_8_3⟩
abbrev ClosednessCannotReplaceOpennessInThePathCriterion := example_11_9_5

theorem exercise_11_8_connected : IsPreconnected shortCurve := by
  rw [← p305_l74]; exact p305_l73.isConnected.2.closure
abbrev TruncatedSineCurveWithItsLimitSegmentIsConnected := exercise_11_8_connected

theorem exercise_11_8_not_pathwise : ¬ Pathwise shortCurve := by
  have point : sinePoint 1 ∈ shortGraph := ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  exact fun joins => p216_l19 axisOrigin (shortInside point)
    ((joins _ (.inr axisOrigin) _ (.inl point)).mono (union_subset_union_left _ shortInside))
abbrev TruncatedSineCurveWithItsLimitSegmentIsNotPathwiseConnected := exercise_11_8_not_pathwise

theorem exercise_11_1 :
    PreconnectedSpace shortCurve ∧ ∃ center : shortCurve, ∃ r : ℝ, 0 < r ∧
      ¬ IsPreconnected (ball center r) := by
  let center : shortCurve := ⟨0, .inr axisOrigin⟩
  refine ⟨Subtype.preconnectedSpace exercise_11_8_connected, center, 1/2, by norm_num, ?_⟩
  intro connected
  have projected := connected.image Subtype.val continuous_subtype_val.continuousOn
  have inside : Subtype.val '' ball center (1/2) ⊆ ball (0 : Plane) (1/2) ∩ shortCurve := by
    rintro _ ⟨z, near, rfl⟩
    exact ⟨near, z.property⟩
  have component := projected.subset_connectedComponentIn
    (mem_image_of_mem _ (mem_ball_self (x := center) (by norm_num : (0 : ℝ) < 1/2))) inside
  have limit : (0 : Plane) ∈ closure shortGraph := by rw [p305_l74]; exact .inr axisOrigin
  obtain ⟨q, branch, close⟩ := Metric.mem_closure_iff.mp limit (1/2) (by norm_num)
  let point : shortCurve := ⟨q, .inl branch⟩
  have hit : q ∈ connectedComponentIn (ball (0 : Plane) (1/2) ∩ shortCurve) 0 :=
    component ⟨point, show dist q 0 < 1/2 by rwa [dist_comm], rfl⟩
  rw [p305_l79 subset_union_right (union_subset_union_left _ shortInside) axisOrigin] at hit
  exact (shortInside branch).1.ne' hit.2.1
abbrev AConnectedMetricSpaceCanContainADisconnectedOpenBall := exercise_11_1

end OSearcoid.MetricSpaces.Chapter11
