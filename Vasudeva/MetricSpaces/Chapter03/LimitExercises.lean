import Vasudeva.MetricSpaces.Chapter03.Tietze
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Real
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

-- 156:3-7 Uniform convergence permits a moving argument.
theorem exercise_3_8_19_diagonal {u : ℕ → X → Y} {f : X → Y} (regular : ∀ n, Continuous (u n))
    (uniform : TendstoUniformly u f atTop) {v : ℕ → X} {x : X} (limit : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => u n (v n)) atTop (𝓝 (f x)) :=
  uniform.tendsto_comp (theorem_3_6_5 regular uniform).continuousAt limit
abbrev UniformMovingArgument := @exercise_3_8_19_diagonal

-- 156:7-48 A sequence of continuous tents with moving peaks diverges on the diagonal.
theorem exercise_3_8_19_pointwise :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (u n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => u n x) atTop (𝓝 0)) ∧
      ∃ v : ℕ → ℝ, (∀ n, v n ∈ Icc 0 1) ∧ Tendsto v atTop (𝓝 0) ∧
        Tendsto (fun n => u n (v n)) atTop atTop := by
  refine ⟨fun n x => (n+1:ℝ)*spike n x, fun n =>
    (continuous_const.mul (figure_3_2 n).1).continuousOn, ?_,
    fun n => 1/(n+1:ℝ), fun n => ⟨by positivity, (div_le_one (by positivity)).mpr
      (by simp)⟩, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · intro x member
    apply tendsto_const_nhds.congr'
    rcases member.1.eq_or_lt with rfl | positive
    · exact Eventually.of_forall fun n => by simp [spike]
    have shrinking : Tendsto (fun n : ℕ => 2/(n+1:ℝ)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
    filter_upwards [shrinking.eventually (gt_mem_nhds positive)] with n late
    have lower := div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) (by positivity : (0:ℝ) < n+1)
    rw [(figure_3_2 n).2.2.2, if_neg positive.not_ge, if_neg (lower.trans late).not_ge,
      if_neg late.not_ge, mul_zero]
  · simp only [fun n => (figure_3_2 n).2.2.1, mul_one]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
abbrev MovingTentCounterexample := exercise_3_8_19_pointwise

-- 156:53-63 The ratio has a nonnegative derivative and its maximum occurs at one.
theorem p156_l53 :
    let ratio := fun x : ℝ => x/(1+x) * sin x
    ratio 0 = 0 ∧ MonotoneOn ratio (Icc 0 1) ∧ ratio 1 = sin 1 / 2 ∧
      ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt ratio ((x*(1+x)*cos x + sin x)/(1+x)^2) x ∧
        0 ≤ (x*(1+x)*cos x + sin x)/(1+x)^2 := by
  intro ratio
  have acute : Icc (0:ℝ) 1 ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc (by linarith [pi_pos]) (by linarith [two_le_pi])
  have sign (x : ℝ) (inside : x ∈ Icc (0:ℝ) 1) : 0 ≤ sin x := by
    simpa using strictMonoOn_sin.monotoneOn (acute (left_mem_Icc.mpr zero_le_one))
      (acute inside) inside.1
  refine ⟨by simp [ratio], ?_, by unfold ratio; ring, ?_⟩
  · intro x left y right order
    have first := left.1
    have second := right.1
    exact mul_le_mul ((div_le_div_iff₀ (by positivity : 0 < 1+x)
      (by positivity : 0 < 1+y)).mpr (by linarith))
      (strictMonoOn_sin.monotoneOn (acute left) (acute right) order) (sign x left) (by positivity)
  · intro x inside
    have first := inside.1
    have positive : 0 < 1+x := by positivity
    refine ⟨?_, div_nonneg (add_nonneg (mul_nonneg (mul_nonneg first positive.le)
      (cos_nonneg_of_mem_Icc (acute inside))) (sign x inside)) (sq_nonneg _)⟩
    convert ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) positive.ne').mul
      (hasDerivAt_sin x) using 1
    field_simp
    ring
abbrev SineRatioMonotonicity := p156_l53

-- 156:49-63 The geometric sine series is uniformly summable on the unit segment.
theorem exercise_3_8_20 :
    let terms := fun n : ℕ => fun x : Icc (0:ℝ) 1 => (x.val/(1+x.val) * sin x.val)^(n+1)
    definition_3_6_9 terms (fun x => ∑' n, terms n x) := by
  intro terms
  have finite : Summable (fun n : ℕ => (1/2:ℝ)^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine (theorem_3_6_12 finite (terms := terms) ?_).1
  intro n x
  have lower := x.property.1
  rw [terms, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x.val/(1+x.val))]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith [x.property.2]))
abbrev GeometricSineUniform := exercise_3_8_20

def jumpSeriesTerm (locations weights : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  if locations n < x then weights n else 0

-- 157:1-20 Absolutely summable weights give uniform convergence even on the whole line.
theorem exercise_3_8_21_uniform (locations : ℕ → ℝ) {weights : ℕ → ℝ}
    (finite : Summable fun n => |weights n|) :
    definition_3_6_9 (jumpSeriesTerm locations weights)
      (fun x => ∑' n, jumpSeriesTerm locations weights n x) ∧
      ∀ x, Summable fun n => jumpSeriesTerm locations weights n x := by
  apply theorem_3_6_12 finite
  intro n x
  unfold jumpSeriesTerm
  split <;> simp
abbrev UniformJumpSeries := @exercise_3_8_21_uniform

lemma continuousOfNearApproximants {f : X → ℝ} {x : X}
    (approximates : ∀ ε > 0, ∃ g : X → ℝ, ContinuousAt g x ∧
      ∀ᶠ y in 𝓝 x, dist (g y) (f y) ≤ ε) : ContinuousAt f x := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨g, regular, close⟩ := approximates (ε/3) (by positivity)
  filter_upwards [close, Metric.tendsto_nhds.mp regular.tendsto (ε/3) (by positivity)]
    with y good localBound
  have center := close.self_of_nhds
  linarith [dist_triangle (f y) (g y) (f x), dist_triangle (g y) (g x) (f x),
    dist_comm (f y) (g y)]

-- 157:18-23 Outside the jump locations each partial sum is locally constant.
theorem exercise_3_8_21_continuity {locations weights : ℕ → ℝ}
    (finite : Summable fun n => |weights n|) {x : ℝ} (away : ∀ n, locations n ≠ x) :
    ContinuousAt (fun y => ∑' n, jumpSeriesTerm locations weights n y) x := by
  apply continuousOfNearApproximants
  intro ε positive
  obtain ⟨N, tail⟩ := definition_3_6_3.mp (exercise_3_8_21_uniform locations finite).1 ε positive
  refine ⟨partialSum (jumpSeriesTerm locations weights) N, ?_,
    Eventually.of_forall fun y => (tail N le_rfl y).le⟩
  unfold partialSum
  refine tendsto_finsetSum (f := jumpSeriesTerm locations weights)
    (a := fun n => jumpSeriesTerm locations weights n x) _ ?_
  intro n _
  rcases lt_or_gt_of_ne (away n) with left | right
  · exact (continuousAt_const (y := weights n)).congr
      ((lt_mem_nhds left).mono fun y hy => (if_pos hy).symm)
  · exact (continuousAt_const (y := (0:ℝ))).congr
      ((gt_mem_nhds right).mono fun y hy => (if_neg hy.not_gt).symm)
abbrev ContinuousOffJumps := @exercise_3_8_21_continuity

-- 157:24-26 A continuous real function on a closed subset of the line extends.
theorem exercise_3_8_22_extension {F : Set ℝ} (closed : IsClosed F) (f : C(F, ℝ)) :
    ∃ g : C(ℝ, ℝ), g.restrict F = f := ContinuousMap.exists_restrict_eq closed f
abbrev RealClosedExtension := @exercise_3_8_22_extension

-- 157:25-26 The empty closed domain satisfies even an impossible negative absolute bound.
theorem p157_l25_counterexample :
    IsClosed (∅ : Set ℝ) ∧ (∃ f : C((∅ : Set ℝ), ℝ), ∀ x, |f x| ≤ -1) ∧
      ¬∃ g : C(ℝ, ℝ), ∀ x, |g x| ≤ -1 := by
  refine ⟨isClosed_empty, ⟨0, fun x => False.elim x.property⟩, ?_⟩
  rintro ⟨g, bound⟩
  linarith [abs_nonneg (g 0), bound 0]
abbrev NegativeBoundEmptyDomain := p157_l25_counterexample

-- 157:25-37 The same nonnegative absolute bound can be preserved.
theorem exercise_3_8_22_bound {F : Set ℝ} (closed : IsClosed F) (f : C(F, ℝ)) {M : ℝ}
    (nonnegative : 0 ≤ M) (bound : ∀ x, |f x| ≤ M) :
    ∃ g : C(ℝ, ℝ), (∀ x, |g x| ≤ M) ∧ g.restrict F = f := by
  obtain ⟨g, bounds, agrees⟩ := f.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-M) M) (fun x => abs_le.mp (bound x)) ⟨0, by simp [nonnegative]⟩ closed
  exact ⟨g, fun x => abs_le.mpr (bounds x), agrees⟩
abbrev BoundedRealExtension := @exercise_3_8_22_bound

def sinePulse (n : ℕ) (x : ℝ) :=
  if x ∈ Icc (1/(n+2:ℝ)) (1/(n+1:ℝ)) then sin (π/x)^2 else 0

-- 157:38-72 The shrinking support eventually misses every fixed point.
theorem exercise_3_8_23_pointwise : definition_3_6_1 sinePulse (fun _ => 0) := by
  intro x
  apply tendsto_const_nhds.congr'
  by_cases positive : 0 < x
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive)]
      with n late
    exact (if_neg (fun inside => late.not_ge inside.2)).symm
  · exact Eventually.of_forall fun n =>
      (if_neg (fun inside => positive (lt_of_lt_of_le (by positivity) inside.1))).symm
abbrev SinePulsePointwise := exercise_3_8_23_pointwise

-- 157:69-73 Mid-frequency samples attain unit height, preventing uniform convergence.
theorem exercise_3_8_23_nonuniform : ¬TendstoUniformly sinePulse (fun _ => 0) atTop := by
  intro uniform
  obtain ⟨n, tail⟩ := definition_3_6_3.mp uniform 1 one_pos
  let t := 1/(n+1+1/2:ℝ)
  have inside : t ∈ Icc (1/(n+2:ℝ)) (1/(n+1:ℝ)) :=
    ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
      one_div_le_one_div_of_le (by positivity) (by linarith)⟩
  have phase : π/t = π/2 + ((n+1 : ℕ):ℝ)*π := by
    unfold t; push_cast; simp only [one_div, div_inv_eq_mul]; ring
  have impossible := tail n le_rfl t
  have sample : sinePulse n t = 1 := by
    rw [sinePulse, if_pos inside, phase, sin_add_nat_mul_pi, sin_pi_div_two, mul_one,
      ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  norm_num [sample, Real.dist_eq] at impossible
abbrev SinePulseNotUniform := exercise_3_8_23_nonuniform

end Vasudeva.MetricSpaces.Chapter03
