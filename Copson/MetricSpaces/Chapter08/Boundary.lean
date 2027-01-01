import Copson.MetricSpaces.Chapter08.Green
import Copson.MetricSpaces.Chapter08.Contractions

noncomputable section
open Metric Set Filter Topology
namespace Copson.MetricSpaces.Chapter08

abbrev Force := ℝ × ℝ × ℝ → ℝ
def box (δ : ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ ×ˢ unitSegment

def p130_l05 (F : Force) (δ μ ν : ℝ) :=
  Continuous F ∧ 0 ≤ μ ∧ 0 ≤ ν ∧
  ∀ x y z w t, (x,y,t) ∈ box δ → (z,w,t) ∈ box δ →
    |F (x,y,t) - F (z,w,t)| ≤ μ * |x-z| + ν * |y-w|
abbrev BoundaryData := p130_l05

variable {F : Force} {δ μ ν M scale : ℝ}

theorem p130_l17 (regular : Continuous F) (positive : 0 < δ) :
    ∃ M, IsGreatest ((fun p => |F p|) '' box δ) M := by
  have compact : IsCompact (box δ) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have center : (0,0,0) ∈ box δ := by simp [box, unitSegment, positive.le]
  obtain ⟨p, inside, greatest⟩ := compact.exists_isMaxOn ⟨_, center⟩ regular.abs.continuousOn
  exact ⟨_, ⟨p, inside, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact greatest hq⟩
abbrev UniformForceBound := @p130_l17

def forcing (F : Force) (v : SlopeTrace) (t : ℝ) := F (Position v t, trace v t, t)

theorem p130_l20 (regular : Continuous F) (v : SlopeTrace) : Continuous (forcing F v) :=
  regular.comp ((continuous_iff_continuousAt.mpr fun t =>
    ((p131_l16 v).2 t).continuousAt).prodMk ((continuousTrace v).prodMk continuous_id))
abbrev ContinuousForceAlongCurve := @p130_l20

def p130_l10 (F : Force) (scale δ : ℝ) (v : SlopeTrace) :=
  Position v 1 = 0 ∧ ∀ t ∈ unitSegment, |Position v t| ≤ δ ∧ |trace v t| ≤ δ ∧
    HasDerivWithinAt (trace v) (scale * forcing F v t) unitSegment t
abbrev BoundarySolution := p130_l10

def p131_l17 (regular : Continuous F) (scale : ℝ) (v : SlopeTrace) : SlopeTrace :=
  ⟨fun t => GreenSlope scale (forcing F v) t, (continuous_iff_continuousAt.mpr fun t =>
    ((p131_l05 (p130_l20 regular v) scale).2.2 t).continuousAt).comp continuous_subtype_val⟩
abbrev BoundaryOperator := @p131_l17

lemma trace_bound {v : SlopeTrace} (inside : v ∈ closedBall 0 δ) (t : ℝ) :
    |trace v t| ≤ δ := by
  simpa [trace, Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := v) (g := 0)
    (projIcc 0 1 zero_le_one t)).trans (mem_closedBall.mp inside)

lemma position_bound {v : SlopeTrace} (inside : v ∈ closedBall 0 δ) {t : ℝ}
    (time : t ∈ unitSegment) : |Position v t| ≤ δ := by
  simpa [Position, p131_l15, trace] using
    ((p132_l07 v 0 time).1.trans (p132_l07 v 0 time).2).trans (mem_closedBall.mp inside)

lemma graph_in_box {v : SlopeTrace} (inside : v ∈ closedBall 0 δ) {t : ℝ}
    (time : t ∈ unitSegment) : (Position v t, trace v t, t) ∈ box δ :=
  ⟨abs_le.mp (position_bound inside time), abs_le.mp (trace_bound inside t), time⟩

theorem p131_l25 (regular : Continuous F) (nonneg : 0 ≤ M) (bound : ∀ p ∈ box δ, |F p| ≤ M)
    {v : SlopeTrace} (inside : v ∈ closedBall 0 δ) (scale : ℝ) :
    dist (BoundaryOperator regular scale v) 0 ≤ |scale| * M/2 := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have estimate := p131_l24 (g := forcing F v) scale nonneg
    (fun _ hu => bound _ (graph_in_box inside hu)) t.property
  simpa [Real.dist_eq, BoundaryOperator, p131_l17] using estimate.1.trans estimate.2
abbrev SlopeImageBound := @p131_l25

theorem p131_l26 (regular : Continuous F) (positive : 0 < M)
    (bound : ∀ p ∈ box δ, |F p| ≤ M) (small : |scale| < 2*δ/M) :
    MapsTo (BoundaryOperator regular scale) (closedBall 0 δ) (ball 0 δ) := by
  intro v inside
  exact mem_ball.mpr ((p131_l25 regular positive.le bound inside scale).trans_lt
    (by linarith [(lt_div_iff₀ positive).mp small]))
abbrev BoundaryMapsIntoOpenBall := @p131_l26

theorem p132_l10 (data : BoundaryData F δ μ ν) {v w : SlopeTrace}
    (left : v ∈ closedBall 0 δ) (right : w ∈ closedBall 0 δ) {t} (time : t ∈ unitSegment) :
    |forcing F v t-forcing F w t| ≤ (μ+ν)*dist v w := by
  refine (data.2.2.2 _ _ _ _ _ (graph_in_box left time) (graph_in_box right time)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((p132_l07 v w time).1.trans (p132_l07 v w time).2) data.2.1)
    (mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact
      ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t)) data.2.2.1)
abbrev ForceDifferenceBound := @p132_l10

theorem p132_l16 (data : BoundaryData F δ μ ν) (scale : ℝ) (v : SlopeTrace)
    (left : v ∈ closedBall 0 δ) (w : SlopeTrace) (right : w ∈ closedBall 0 δ) :
    dist (BoundaryOperator data.1 scale v) (BoundaryOperator data.1 scale w) ≤
      |scale| * (μ+ν)/2 * dist v w := by
  have nonneg := add_nonneg data.2.1 data.2.2.1
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (GreenSlope scale (forcing F v) t) (GreenSlope scale (forcing F w) t) ≤ _
  rw [Real.dist_eq, p132_l04 (p130_l20 data.1 v) (p130_l20 data.1 w)]
  have estimate := p131_l24 (g := fun u => forcing F v u - forcing F w u) scale
    (mul_nonneg nonneg dist_nonneg) (fun _ hu => p132_l10 data left right hu) t.property
  exact (estimate.1.trans estimate.2).trans_eq (by ring)
abbrev BoundaryOperatorLipschitz := @p132_l16

lemma trace_fixed_iff (regular : Continuous F) (v : SlopeTrace) :
    BoundaryOperator regular scale v = v ↔ EqOn (trace v) (GreenSlope scale (forcing F v)) unitSegment := by
  constructor
  · intro fixed t time
    exact (trace_at v ⟨t, time⟩).trans
      (congrArg (fun w : SlopeTrace => w ⟨t, time⟩) fixed.symm)
  · intro equal
    ext t
    exact (equal t.property).symm.trans (trace_at v t)

theorem p131_l05_iff (regular : Continuous F) (v : SlopeTrace) :
    BoundarySolution F scale δ v ↔ v ∈ closedBall 0 δ ∧ BoundaryOperator regular scale v = v := by
  rw [trace_fixed_iff]
  have along := p130_l20 regular v
  constructor
  · rintro ⟨finish, solves⟩
    refine ⟨?_, (p130_l27 along (fun t _ => ((p131_l16 v).2 t).hasDerivWithinAt)
      (fun t ht => (solves t ht).2.2) (p131_l16 v).1 finish).2⟩
    have nonneg := (abs_nonneg _).trans (solves 0 (by simp [unitSegment])).2.1
    apply (ContinuousMap.dist_le nonneg).mpr
    intro t
    simpa [Real.dist_eq] using (solves t t.property).2.1
  · rintro ⟨inside, equal⟩
    have ends := p131_l05 along scale
    constructor
    · have difference := primitiveDifference (v := fun _ => 0)
        (x := fun t => Position v t - GreenPosition scale (forcing F v) t)
        continuousOn_const (fun t ht =>
          (((p131_l16 v).2 t).sub (p131_l21 along scale t)).hasDerivWithinAt.congr_deriv
            (sub_eq_zero.mpr (equal ht)))
        (show (1 : ℝ) ∈ unitSegment by simp [unitSegment])
      simpa [ends.1, ends.2.1, (p131_l16 v).1, eq_comm] using difference
    · intro t ht
      exact ⟨position_bound inside ht, trace_bound inside t,
        ((ends.2.2 t).hasDerivWithinAt).congr_of_mem (fun _ hu => equal hu) ht⟩
abbrev BoundaryIntegralEquivalence := @p131_l05_iff

theorem p131_l05_position (regular : Continuous F) (v : SlopeTrace) :
    BoundaryOperator regular scale v = v ↔
      EqOn (Position v) (GreenPosition scale (forcing F v)) unitSegment := by
  rw [trace_fixed_iff]
  have along := p130_l20 regular v
  constructor
  · intro equal t ht
    have difference := primitiveDifference (v := fun _ => 0)
      (x := fun u => Position v u - GreenPosition scale (forcing F v) u)
      continuousOn_const (fun u hu =>
        (((p131_l16 v).2 u).sub (p131_l21 along scale u)).hasDerivWithinAt.congr_deriv
          (sub_eq_zero.mpr (equal hu))) ht
    rw [intervalIntegral.integral_zero, (p131_l16 v).1, (p131_l05 along scale).1,
      sub_self, sub_zero] at difference
    exact sub_eq_zero.mp difference.symm
  · intro equal t ht
    exact UniqueDiffWithinAt.eq_deriv unitSegment (uniqueDiffOn_Icc zero_lt_one _ ht)
      ((p131_l16 v).2 t).hasDerivWithinAt
      ((p131_l21 along scale t).hasDerivWithinAt.congr_of_mem (fun _ hu => equal hu) ht)
abbrev GreenEquationInPositionCoordinates := @p131_l05_position

-- Proved on a closed ball because of Errata Copson-046.
theorem p132_l19 (data : BoundaryData F δ μ ν) (radius : 0 < δ) (positive : 0 < M)
    (bound : ∀ p ∈ box δ, |F p| ≤ M) (small : |scale| * M < 2*δ)
    (short : |scale| * (μ+ν) < 2) : ∃! v, BoundarySolution F scale δ v := by
  have invariant := (p131_l26 data.1 positive bound ((lt_div_iff₀ positive).mpr small)).mono_right
    ball_subset_closedBall
  have nonneg := add_nonneg data.2.1 data.2.2.1
  have ratio : |scale| * (μ+ν)/2 < 1 := by linarith
  obtain ⟨v, inside, fixed, _⟩ := completeInvariant isClosed_closedBall.isComplete invariant
    (mem_closedBall_self radius.le) (by positivity) ratio (p132_l16 data scale)
  refine ⟨v, (p131_l05_iff data.1 v).mpr ⟨inside, fixed⟩, ?_⟩
  intro w solves
  obtain ⟨insideW, fixedW⟩ := (p131_l05_iff data.1 w).mp solves
  exact p120_l02 (p132_l16 data scale) ratio insideW inside fixedW fixed
abbrev ExplicitBoundaryThresholds := @p132_l19

theorem p132_l19_test_counterexample :
    let constant : Force := fun _ => 1
    ∃ data : BoundaryData constant 1 1 0,
      (∀ p ∈ box 1, |constant p| ≤ 1) ∧
      |(3/2 : ℝ)| * 1 < 2 * 1 ∧ |(3/2 : ℝ)| * (1+0) < 2 ∧
      ¬ dist (0 : SlopeTrace) (BoundaryOperator data.1 (3/2) 0) <
        1 * (1-|(3/2 : ℝ)| * (1+0)/2) := by
  intro constant
  have data : BoundaryData constant 1 1 0 :=
    ⟨continuous_const, zero_le_one, le_rfl, fun x y z w t _ _ => by
      simp [constant, abs_nonneg]⟩
  refine ⟨data, fun p _ => by norm_num [constant], by norm_num, by norm_num, ?_⟩
  have point := ContinuousMap.dist_apply_le_dist (f := (0 : SlopeTrace))
    (g := BoundaryOperator data.1 (3/2) 0) (⟨1, zero_le_one, le_rfl⟩ : unitSegment)
  have value : GreenSlope (3/2) (forcing constant 0) 1 = 3/4 := by
    norm_num [GreenSlope, p131_l22, leftMoment, rightMoment, forcing, constant, integral_id]
  change dist (0 : ℝ) (GreenSlope (3/2) (forcing constant 0) 1) ≤ _ at point
  rw [value, Real.dist_eq] at point
  norm_num at point ⊢
  linarith
abbrev SeparateBoundsDoNotImplyCenterTest := p132_l19_test_counterexample

theorem p130_l09 (data : BoundaryData F δ μ ν) (radius : 0 < δ) :
    ∀ᶠ scale in 𝓝 (0 : ℝ), ∃! v, BoundarySolution F scale δ v := by
  obtain ⟨supremum, _, maximum⟩ := p130_l17 data.1 radius
  let M := max 1 supremum
  have positive : 0 < M := lt_max_of_lt_left zero_lt_one
  have bound (p) (hp : p ∈ box δ) : |F p| ≤ M :=
    (maximum ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  have small := (continuous_abs.mul continuous_const).continuousAt
    (x := (0 : ℝ)) |>.eventually (gt_mem_nhds (show |(0 : ℝ)| * M < 2*δ by simp [radius]))
  have short := (continuous_abs.mul continuous_const).continuousAt
    (x := (0 : ℝ)) |>.eventually (gt_mem_nhds (show |(0 : ℝ)| * (μ+ν) < 2 by norm_num))
  exact (small.and short).mono fun _ good => p132_l19 data radius positive bound good.1 good.2
abbrev SmallParameterBoundaryTheorem := @p130_l09

theorem p132_l24_counterexample :
    HasDerivAt (fun t : ℝ => t^2) 0 0 ∧ (0 : ℝ)^2 = 0 ∧ (1 : ℝ)^2 - 0*1 - 0 ≠ 0 := by
  exact ⟨by simpa using! (hasDerivAt_id' (0 : ℝ)).fun_pow 2, by norm_num, by norm_num⟩
abbrev InitialSlopeDoesNotFixRightEndpoint := p132_l24_counterexample

-- The second condition is at 1 because of Errata Copson-047.
theorem p132_l24_corrected (x : ℝ → ℝ) (a b : ℝ) :
    (x 0 = a ∧ x 1 = b) ↔ (x 0 - (a+(b-a)*0) = 0 ∧ x 1 - (a+(b-a)*1) = 0) := by
  simp [sub_eq_zero]
abbrev SubtractEndpointInterpolant := p132_l24_corrected

theorem p132_l24_initial {x v : ℝ → ℝ} (a b : ℝ)
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment,
      HasDerivWithinAt v (scale * F (x t,v t,t)) unitSegment t) :
    let y := fun t => x t - (b*t+a)
    let w := fun t => v t - b
    (x 0 = a ∧ v 0 = b ↔ y 0 = 0 ∧ w 0 = 0) ∧
      ∀ t ∈ unitSegment, HasDerivWithinAt y (w t) unitSegment t ∧
        HasDerivWithinAt w (scale * F (y t+(b*t+a),w t+b,t)) unitSegment t := by
  intro y w
  refine ⟨by simp [y, w, sub_eq_zero], fun t ht => ⟨?_, ?_⟩⟩
  · simpa [y, w] using! (velocity t ht).fun_sub
      (((hasDerivAt_id' t).const_mul b).add_const a).hasDerivWithinAt
  · simpa [y, w] using (acceleration t ht).sub_const b
abbrev ShiftToZeroInitialData := @p132_l24_initial

end Copson.MetricSpaces.Chapter08
