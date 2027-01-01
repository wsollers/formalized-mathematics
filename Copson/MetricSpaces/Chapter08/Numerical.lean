import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

noncomputable section
open Filter Function Metric Set Topology
namespace Copson.MetricSpaces.Chapter08

variable {a b k δ start root : ℝ} {f : ℝ → ℝ}

theorem p117_l22 (f : ℝ → ℝ) (start : ℝ) :
    f^[0] start = start ∧ ∀ n : ℕ, f^[n+1] start = f (f^[n] start) :=
  ⟨rfl, fun n => iterate_succ_apply' f n start⟩
abbrev RealSuccessiveApproximations := p117_l22

theorem p117_l23_counterexample : ∃ g : ℝ → ℝ,
    Tendsto (fun n => g^[n] 1) atTop (𝓝 0) ∧ g 0 ≠ 0 := by
  let g := fun x : ℝ => if x = 0 then 1 else x/2
  have formula (n : ℕ) : g^[n] 1 = (1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n previous =>
      rw [iterate_succ_apply', previous, pow_succ]
      simp [g, show (1/2 : ℝ)^n ≠ 0 by positivity, div_eq_mul_inv]
  refine ⟨g, ?_, by simp [g]⟩
  simp_rw [formula]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
abbrev DiscontinuousIterationMissesRoot := p117_l23_counterexample

-- `regular` added because of Errata Copson-038.
theorem p117_l23_corrected (limit : Tendsto (fun n => f^[n] start) atTop (𝓝 root))
    (regular : ContinuousAt f root) : f root = root := isFixedPt_of_tendsto_iterate limit regular
abbrev ContinuousIterationFindsRoot := @p117_l23_corrected

theorem p117_l31_counterexample :
    ∀ ξ : ℝ, (1 : ℝ)/2 - 0 ≠ deriv (fun x : ℝ => x/2) ξ * (0-0) ∧
      (1 : ℝ)/2 - 0 ≠ deriv (fun x : ℝ => x/2) ξ * (0-1) := by
  intro ξ
  rw [((hasDerivAt_id' ξ).div_const 2).deriv]
  norm_num
abbrev HalfSlopeSignError := p117_l31_counterexample

-- Differences in the same order because of Errata Copson-039.
theorem p117_l31_corrected (regular : ContinuousOn f (Icc a b))
    (smooth : DifferentiableOn ℝ f (Ioo a b)) {x y : ℝ} (left : x ∈ Icc a b)
    (right : y ∈ Icc a b) (ordered : x < y) :
    ∃ ξ ∈ Ioo x y, f y-f x = deriv f ξ*(y-x) := by
  obtain ⟨ξ, between, slope⟩ := exists_deriv_eq_slope f ordered
    (regular.mono (Icc_subset_Icc left.1 right.2)) (smooth.mono (Ioo_subset_Ioo left.1 right.2))
  exact ⟨ξ, between, ((eq_div_iff (sub_ne_zero.mpr ordered.ne')).mp slope).symm⟩
abbrev ConsistentMeanValueSign := @p117_l31_corrected

theorem p117_l33 (regular : ContinuousOn f (Icc a b))
    (smooth : DifferentiableOn ℝ f (Ioo a b)) (bound : ∀ x ∈ Ioo a b, |deriv f x| ≤ k) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (f x) (f y) ≤ k * dist x y := by
  have forward {x y} (left : x ∈ Icc a b) (right : y ∈ Icc a b) (less : x < y) :
      dist (f y) (f x) ≤ k * dist y x := by
    obtain ⟨ξ, inside, formula⟩ := p117_l31_corrected regular smooth left right less
    rw [Real.dist_eq, Real.dist_eq, formula, abs_mul]
    exact mul_le_mul_of_nonneg_right (bound _ (Ioo_subset_Ioo left.1 right.2 inside)) (abs_nonneg _)
  intro x left y right
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [dist_comm, dist_comm x]; exact forward left right less
  · simp
  · exact forward right left greater
abbrev DerivativeControlsClosedInterval := @p117_l33

theorem p117_l26 (regular : ContinuousOn f (Icc a b)) (smooth : DifferentiableOn ℝ f (Ioo a b))
    (invariant : MapsTo f (Icc a b) (Icc a b)) (small : k < 1)
    (bound : ∀ x ∈ Ioo a b, |deriv f x| ≤ k) (seed : start ∈ Icc a b) :
    ∃ z ∈ Icc a b, f z = z ∧ Tendsto (fun n => f^[n] start) atTop (𝓝 z) ∧
      ∀ y ∈ Icc a b, f y = y → y = z := by
  have control := p117_l33 regular smooth bound
  obtain ⟨z, inside, fixed, limit⟩ := completeInvariant isClosed_Icc.isComplete invariant
    seed (le_max_left 0 k) (max_lt zero_lt_one small)
    (fun x hx y hy => (control x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  exact ⟨z, inside, fixed, limit, fun y member other =>
    p120_l02 control small member inside other fixed⟩
abbrev IntervalIterationSolution := @p117_l26

theorem p118_l24 : LipschitzCondition 1 univ (abs : ℝ → ℝ) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  exact ⟨⟨one_pos, fun x _ y _ => by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y⟩,
    not_differentiableAt_abs_zero⟩
abbrev LipschitzCorner := p118_l24

theorem p118_l25 : Continuous (fun x : ℝ => x^2) ∧
    ¬ ∃ k, LipschitzCondition k univ (fun x : ℝ => x^2) := by
  refine ⟨by fun_prop, ?_⟩
  rintro ⟨k, positive, bound⟩
  have comparison := bound (k+1) trivial 0 trivial
  simp [Real.dist_eq, abs_of_pos (show 0 < k+1 by linarith)] at comparison
  nlinarith
abbrev ContinuousButNotGlobalLipschitz := p118_l25

theorem p120_l23 (contracts : ContractionOn k univ f) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧
      ∀ seed, Tendsto (fun n => f^[n] seed) atTop (𝓝 z) := by
  obtain ⟨z, fixed, unique⟩ := globalFixed (f := f) contracts.1.1.le contracts.2
    (fun x y => contracts.1.2 x (mem_univ _) y (mem_univ _))
  exact ⟨z, fixed, unique, fun seed => p118_l05 (fun _ _ => mem_univ _)
    (mem_univ seed) contracts (mem_univ z) fixed⟩
abbrev RealContractionFromEverySeed := @p120_l23

def p120_l30 (f : ℝ → ℝ) (x : ℝ) := x - f x / deriv f x
abbrev NewtonStep := p120_l30

theorem p120_l31 (nonzero : deriv f start ≠ 0) :
    NewtonStep f start = start ↔ f start = 0 := by
  simp [NewtonStep, p120_l30, div_eq_zero_iff, nonzero]
abbrev NewtonFixedPointIsRoot := @p120_l31

theorem p121_l06 (nonzero : deriv f start ≠ 0)
    (twice : DifferentiableAt ℝ (deriv f) start) :
    HasDerivAt (NewtonStep f) (f start * deriv (deriv f) start / (deriv f start)^2) start := by
  have first : DifferentiableAt ℝ f start := by
    by_contra fails
    exact nonzero (deriv_zero_of_not_differentiableAt fails)
  have derivative := (hasDerivAt_id' start).sub (first.hasDerivAt.div twice.hasDerivAt nonzero)
  refine derivative.congr_deriv ?_
  field_simp <;> ring
abbrev NewtonDerivative := @p121_l06

def p121_l02 (f : ℝ → ℝ) (a b k : ℝ) :=
  ContinuousOn (fun x => f x / deriv f x) (Icc a b) ∧
  DifferentiableOn ℝ (fun x => f x / deriv f x) (Ioo a b) ∧
  ∀ x ∈ Icc a b, deriv f x ≠ 0 ∧ DifferentiableAt ℝ (deriv f) x ∧
    |f x * deriv (deriv f) x / (deriv f x)^2| ≤ k
abbrev NewtonData := p121_l02

theorem p121_l07 (data : NewtonData f a b k) {x y : ℝ}
    (left : x ∈ Icc a b) (right : y ∈ Icc a b) (ordered : x < y) :
    ∃ ξ ∈ Ioo x y, NewtonStep f y - NewtonStep f x =
      (y-x) * (f ξ * deriv (deriv f) ξ / (deriv f ξ)^2) := by
  obtain ⟨ξ, between, slope⟩ := p117_l31_corrected (f := NewtonStep f)
    (continuousOn_id.sub data.1) (differentiableOn_id.sub data.2.1) left right ordered
  obtain ⟨nonzero, twice, _⟩ := data.2.2 ξ
    (Icc_subset_Icc left.1 right.2 (Ioo_subset_Icc_self between))
  exact ⟨ξ, between, by rw [slope, (p121_l06 nonzero twice).deriv, mul_comm]⟩
abbrev NewtonSecantIdentity := @p121_l07

theorem p121_l09 (data : NewtonData f a b k) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (NewtonStep f x) (NewtonStep f y) ≤ k * dist x y := by
  refine p117_l33 (continuousOn_id.sub data.1) (differentiableOn_id.sub data.2.1) ?_
  intro x member
  obtain ⟨nonzero, twice, bound⟩ := data.2.2 x (Ioo_subset_Icc_self member)
  rwa [(p121_l06 nonzero twice).deriv]
abbrev NewtonContractionEstimate := @p121_l09

theorem p121_l10 (data : NewtonData f a b k) (ordered : a ≤ b) :
    ∃ lo hi, NewtonStep f '' Icc a b = Icc lo hi :=
  ⟨_, _, ContinuousOn.image_Icc ordered (continuousOn_id.sub data.1)⟩
abbrev NewtonClosedIntervalImage := @p121_l10

theorem p121_l11_counterexample :
    let g := fun x : ℝ => x-2
    NewtonData g 0 1 (1/2) ∧ (1/2 : ℝ) ∈ Ioo 0 1 ∧
      |g (1/2) / deriv g (1/2)| < 4*(1-1/2) ∧
      ∀ x ∈ ball (1/2 : ℝ) 4 ∩ Icc 0 1, NewtonStep g x ≠ x := by
  intro g
  have slope : deriv g = fun _ => 1 := funext fun x => ((hasDerivAt_id' x).sub_const 2).deriv
  refine ⟨?_, by norm_num, by rw [slope]; norm_num [g], ?_⟩
  · unfold NewtonData p121_l02
    rw [slope]
    simp only [div_one]
    refine ⟨by unfold g; fun_prop, by unfold g; fun_prop, fun x _ =>
      ⟨one_ne_zero, differentiableAt_const _, by simp⟩⟩
  · intro x member fixed
    have zero := (p120_l31 (f := g) (start := x) (by rw [slope]; exact one_ne_zero)).mp fixed
    unfold g at zero
    linarith [member.2.2]
abbrev NewtonIntervalEscape := p121_l11_counterexample

-- `inside` added because of Errata Copson-042.
theorem p121_l11_corrected (data : NewtonData f a b k) (small : k < 1)
    (seed : start ∈ Ioo a b) (initial : |f start / deriv f start| < δ*(1-k))
    (inside : ball start δ ⊆ Icc a b) :
    ∃ z ∈ ball start δ ∩ Icc a b, f z = 0 ∧
      Tendsto (fun n => (NewtonStep f)^[n] start) atTop (𝓝 z) ∧
      ∀ y ∈ Icc a b, f y = 0 → y = z := by
  have nonneg := (abs_nonneg _).trans (data.2.2 start (Ioo_subset_Icc_self seed)).2.2
  have positive : 0 < δ := pos_of_mul_pos_left ((abs_nonneg _).trans_lt initial) (sub_pos.mpr small).le
  have near : dist start (NewtonStep f start) < δ*(1-k) := by
    simpa only [Real.dist_eq, NewtonStep, p120_l30, sub_sub_cancel] using initial
  have bound := fun x (hx : x ∈ ball start δ) y (hy : y ∈ ball start δ) =>
    p121_l09 data x (inside hx) y (inside hy)
  have invariant := ballInvariant positive nonneg bound near
  have steps (n : ℕ) : dist ((NewtonStep f)^[n] start) ((NewtonStep f)^[n+1] start) ≤
      dist start (NewtonStep f start) * k^n := by
    rw [iterate_succ_apply, mul_comm]
    exact iterateBound invariant (mem_ball_self positive) (invariant (mem_ball_self positive))
      nonneg bound n
  obtain ⟨z, limit⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric k _ small steps)
  have member : z ∈ ball start δ := mem_ball'.mpr
    ((dist_le_of_le_geometric_of_tendsto₀ k _ small steps limit).trans_lt
      ((div_lt_iff₀ (sub_pos.mpr small)).mpr near))
  have fixed := isFixedPt_of_tendsto_iterate limit
    ((LipschitzOnWith.of_dist_le' bound).continuousOn.continuousAt (isOpen_ball.mem_nhds member))
  exact ⟨z, ⟨member, inside member⟩, (p120_l31 (data.2.2 z (inside member)).1).mp fixed,
    limit, fun y hy zero => p120_l02 (p121_l09 data) small hy (inside member)
      ((p120_l31 (data.2.2 y hy).1).mpr zero) fixed⟩
abbrev NewtonConvergenceInContainedBall := @p121_l11_corrected

end Copson.MetricSpaces.Chapter08
