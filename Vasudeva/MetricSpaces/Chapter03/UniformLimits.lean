import Vasudeva.MetricSpaces.Chapter03.Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Real
variable {X Y : Type*} [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}

-- 130:31-36 Pointwise limits on arbitrary domains.
def definition_3_6_1 (u : ℕ → X → Y) (f : X → Y) :=
  ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))
abbrev MetricPointwiseLimit := @definition_3_6_1

-- 130:31-35 Pointwise limits by vanishing distance.
theorem equation_3_8 : definition_3_6_1 u f ↔
    ∀ x, Tendsto (fun n => dist (u n x) (f x)) atTop (𝓝 0) :=
  forall_congr' fun _ => tendsto_iff_dist_tendsto_zero
abbrev PointwiseDistanceLimit := @equation_3_8

-- 130:37-43 The threshold for pointwise convergence may depend on the point.
theorem equation_3_9 : definition_3_6_1 u f ↔ ∀ x, ∀ ε > 0,
    ∃ N, ∀ n ≥ N, dist (u n x) (f x) < ε :=
  forall_congr' fun _ => Metric.tendsto_atTop
abbrev PointwiseThreshold := @equation_3_9

-- 132:25-30 Uniform convergence has a common tail index.
theorem definition_3_6_3 : TendstoUniformly u f atTop ↔ ∀ ε > 0,
    ∃ N, ∀ n ≥ N, ∀ x, dist (u n x) (f x) < ε := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, dist_comm (f _) (u _ _)]
abbrev UniformThreshold := @definition_3_6_3

-- 132:31-37 Supremum errors tend to zero; only the tail needs real upper bounds.
theorem p132_l31 [Nonempty X] : TendstoUniformly u f atTop ↔
    (∀ᶠ n in atTop, BddAbove (range fun x => dist (u n x) (f x))) ∧
    Tendsto (fun n => ⨆ x, dist (u n x) (f x)) atTop (𝓝 0) := by
  rw [definition_3_6_3]
  constructor
  · intro uniform
    obtain ⟨start, tail⟩ := uniform 1 one_pos
    refine ⟨(eventually_ge_atTop start).mono fun n late => ⟨1, forall_mem_range.mpr
      fun x => (tail n late x).le⟩, Metric.tendsto_atTop.mpr ?_⟩
    intro ε positive
    obtain ⟨N, control⟩ := uniform _ (half_pos positive)
    refine ⟨N, fun n late => ?_⟩
    have bounded : BddAbove (range fun x => dist (u n x) (f x)) :=
      ⟨_, forall_mem_range.mpr fun x => (control n late x).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg.trans
      (le_ciSup bounded (Classical.arbitrary X)))]
    exact (ciSup_le fun x => (control n late x).le).trans_lt (half_lt_self positive)
  rintro ⟨bounded, tends⟩ ε positive
  exact eventually_atTop.mp ((bounded.and (tends.eventually (gt_mem_nhds positive))).mono
    fun n data x => (le_ciSup data.1 x).trans_lt data.2)
abbrev UniformSupremumTest := @p132_l31

-- 132:38-39 Uniform convergence forces pointwise convergence.
theorem p132_l38 (uniform : TendstoUniformly u f atTop) : definition_3_6_1 u f :=
  uniform.tendsto_at
abbrev MetricUniformImpliesPointwise := @p132_l38

def spike (n : ℕ) (x : ℝ) := max 0 (1 - |(n+1 : ℝ)*x - 1|)

-- 130:44-131:21 The moving triangle is supported on the shrinking interval and peaks at its middle.
theorem figure_3_2 (n : ℕ) :
    Continuous (spike n) ∧ (∀ x, spike n x ∈ Icc (0 : ℝ) 1) ∧
    spike n (1/(n+1 : ℝ)) = 1 ∧
    ∀ x, spike n x = if x ≤ 0 then 0 else if x ≤ 1/(n+1 : ℝ) then (n+1 : ℝ)*x
      else if x ≤ 2/(n+1 : ℝ) then 2-(n+1 : ℝ)*x else 0 := by
  have positive : 0 < (n+1 : ℝ) := by positivity
  refine ⟨by unfold spike; fun_prop, fun x => ⟨le_max_left _ _, max_le zero_le_one
    (sub_le_self _ (abs_nonneg _))⟩, ?_, ?_⟩
  · rw [spike, mul_div_cancel₀ _ positive.ne']
    norm_num
  intro x
  simp only [spike, le_div_iff₀' positive, max_def, abs_eq_max_neg]
  split_ifs <;> nlinarith
abbrev ShrinkingTriangleProfile := figure_3_2

lemma spikeEventuallyZero (x : ℝ) : ∀ᶠ n in atTop, spike n x = 0 := by
  by_cases left : x ≤ 0
  · exact Eventually.of_forall fun n => by rw [(figure_3_2 n).2.2.2, if_pos left]
  have shrinks : Tendsto (fun n : ℕ => 2/(n+1 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [shrinks.eventually (gt_mem_nhds (lt_of_not_ge left))] with n right
  have less := div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (n+1 : ℝ))
  rw [(figure_3_2 n).2.2.2, if_neg left, if_neg (less.trans right).not_ge, if_neg right.not_ge]

-- 130:44-131:7 The triangles converge pointwise to zero but not uniformly.
theorem example_3_6_2_i :
    definition_3_6_1 spike (fun _ => 0) ∧ ¬TendstoUniformly spike (fun _ => 0) atTop := by
  constructor
  · intro x
    exact tendsto_const_nhds.congr' ((spikeEventuallyZero x).mono fun _ zero => zero.symm)
  intro uniform
  obtain ⟨N, tail⟩ := definition_3_6_3.mp uniform (1/2) (by norm_num)
  have error := tail N le_rfl (1/(N+1 : ℝ))
  rw [(figure_3_2 N).2.2.1, Real.dist_eq] at error
  norm_num at error
abbrev PointwiseMovingTriangle := example_3_6_2_i

def endpoint (x : ℝ) := if x = 1 then (1 : ℝ) else 0

-- 131:8-22 Powers form descending curves and tend pointwise to the endpoint indicator.
theorem figure_3_3 (x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) :
    Antitone (fun n : ℕ => x^(n+1)) ∧ Tendsto (fun n : ℕ => x^(n+1)) atTop (𝓝 (endpoint x)) := by
  refine ⟨antitone_nat_of_succ_le fun n => by
    rw [pow_succ x (n+1)]; exact mul_le_of_le_one_right (pow_nonneg inside.1 _) inside.2, ?_⟩
  rcases inside.2.eq_or_lt with rfl | below
  · simp [endpoint]
  rw [endpoint, if_neg below.ne]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one inside.1 below).comp (tendsto_add_atTop_nat 1)
abbrev PowerEndpointLimit := figure_3_3

-- 131:18-20 A strict logarithmic threshold suffices for the power error.
theorem p131_l18 {x ε : ℝ} (inside : x ∈ Ioo (0 : ℝ) 1) (positive : 0 < ε) {n : ℕ}
    (large : log ε / log x < n) : x^n < ε := by
  rw [← log_lt_log_iff (pow_pos inside.1 _) positive, log_pow]
  exact (div_lt_iff_of_neg (log_neg inside.1 inside.2)).mp large
abbrev PowerLogThreshold := @p131_l18

lemma endpointDiscontinuous : ¬ContinuousOn endpoint (Icc 0 1) := by
  intro regular
  have tends : Tendsto endpoint (𝓝[Ioo 0 1] 1) (𝓝 (endpoint 1)) :=
    (regular 1 (by simp)).mono Ioo_subset_Icc_self
  haveI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  have other : Tendsto endpoint (𝓝[Ioo 0 1] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x inside =>
      (if_neg inside.2.ne).symm)
  simpa [endpoint] using tendsto_nhds_unique tends other

-- 131:8-132:8 The endpoint jump prevents uniform convergence of powers.
theorem example_3_6_2_ii :
    ¬TendstoUniformlyOn (fun n : ℕ => fun x => x^(n+1)) endpoint atTop (Icc 0 1) :=
  fun uniform => endpointDiscontinuous (uniform.continuousOn
    (Frequently.of_forall fun _ => by fun_prop))
abbrev PowerLimitNotUniform := example_3_6_2_ii

-- 132:9-24 A reciprocal bound gives uniform convergence on the entire nonnegative ray.
theorem example_3_6_2_iii :
    let g := fun n : ℕ => fun x : ℝ => x/(1+(n+1 : ℝ)*x)
    (∀ (n : ℕ) (x : ℝ), 0 ≤ x → g n x ∈ Icc 0 (1/(n+1 : ℝ))) ∧
    TendstoUniformlyOn g (fun _ => 0) atTop (Ici 0) := by
  intro g
  have bound (n : ℕ) (x : ℝ) (positive : 0 ≤ x) : g n x ∈ Icc 0 (1/(n+1 : ℝ)) :=
    ⟨by unfold g; positivity, by unfold g; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
  refine ⟨bound, Metric.tendstoUniformlyOn_iff.mpr fun ε positive => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive)]
    with n small x member
  simpa [Real.dist_eq, abs_of_nonneg (bound n x member).1] using
    (bound n x member).2.trans_lt small
abbrev RationalProfilesUniform := example_3_6_2_iii

-- 133:1-10 The complementary angle is positive and acute.
theorem equation_3_10 {t : ℝ} (positive : 0 < t) : π/2 - arctan t ∈ Ioo 0 (π/2) :=
  ⟨sub_pos.mpr (arctan_lt_pi_div_two _), sub_lt_self _ (arctan_pos.mpr positive)⟩
abbrev AcuteComplement := @equation_3_10

-- 133:11-28 Inverse tangent error equals the acute inverse cotangent.
theorem equation_3_11 {t : ℝ} (positive : 0 < t) :
    (tan (π/2 - arctan t))⁻¹ = t ∧ |arctan t - π/2| = arctan t⁻¹ := by
  rw [tan_pi_div_two_sub, tan_arctan, inv_inv, abs_sub_comm,
    abs_of_pos (equation_3_10 positive).1, arctan_inv_of_pos positive]
  exact ⟨rfl,rfl⟩
abbrev InverseCotangentError := @equation_3_11

def angles (n : ℕ) (x : ℝ) := arctan ((n+1 : ℝ)*x)
def angleLimit (x : ℝ) := if x = 0 then 0 else π/2

-- 132:40-133:35 Arctangents converge uniformly away from zero but not on either full ray.
theorem example_3_6_4 :
    (∀ a > 0, TendstoUniformlyOn angles angleLimit atTop (Ici a)) ∧
    (∀ x ≥ 0, Tendsto (fun n => angles n x) atTop (𝓝 (angleLimit x))) ∧
    ¬TendstoUniformlyOn angles angleLimit atTop (Ioi 0) ∧
    ¬TendstoUniformlyOn angles angleLimit atTop (Ici 0) := by
  have uniform (a : ℝ) (positive : 0 < a) : TendstoUniformlyOn angles angleLimit atTop (Ici a) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε tolerance
    have grows : Tendsto (fun n : ℕ => (n+1 : ℝ)*a) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const positive
    have limit := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp grows
    filter_upwards [limit.eventually (lt_mem_nhds (sub_lt_self _ tolerance))] with n near x member
    have lower : π/2 - ε < angles n x := lt_of_lt_of_le near
      (arctan_mono (mul_le_mul_of_nonneg_left member (by positivity)))
    have upper : angles n x < π/2 := arctan_lt_pi_div_two _
    rw [angleLimit, if_neg (positive.trans_le member).ne', Real.dist_eq, abs_of_pos (sub_pos.mpr upper)]
    linarith
  have fails : ¬TendstoUniformlyOn angles angleLimit atTop (Ioi 0) := by
    intro tends
    obtain ⟨n, bound⟩ := (Metric.tendstoUniformlyOn_iff.mp tends (π/4) (by positivity)).exists
    have positive : 0 < (n+1 : ℝ) := by positivity
    have error := bound (n+1 : ℝ)⁻¹ (inv_pos.mpr positive)
    rw [angleLimit, if_neg (inv_pos.mpr positive).ne', angles, mul_inv_cancel₀ positive.ne',
      arctan_one, Real.dist_eq, abs_lt] at error
    linarith
  refine ⟨uniform, fun x nonnegative => ?_, fails, fun tends => fails (tends.mono Ioi_subset_Ici_self)⟩
  rcases nonnegative.eq_or_lt with rfl | positive
  · simp [angles, angleLimit]
  exact (uniform x positive).tendsto_at self_mem_Ici
abbrev ArctangentBoundaryLayer := example_3_6_4

-- 133:29-33 At the integer threshold the error may equal the tolerance.
theorem p133_l31_counterexample :
    (tan (π/4))⁻¹ / 1 ≤ 1 ∧ ¬|angles 0 1 - angleLimit 1| < π/4 := by
  simp only [angles, angleLimit, one_ne_zero, if_false, Nat.cast_zero, zero_add, mul_one,
    tan_pi_div_four, inv_one, div_one, le_refl, true_and, arctan_one]
  rw [abs_of_neg (by linarith [pi_pos] : π/4 - π/2 < 0)]
  linarith
abbrev ArctangentThresholdEquality := p133_l31_counterexample

-- 133:29-33 A strict threshold gives a strict error for acute tolerances.
-- Strict cutoff because of Errata Vasudeva-028.
theorem p133_l31_corrected {a x ε : ℝ} (positive : 0 < a) (member : a ≤ x)
    (acute : ε ∈ Ioo (0:ℝ) (π/2)) {n : ℕ}
    (large : (tan ε)⁻¹/a < (n+1:ℝ)) : |angles n x - angleLimit x| < ε := by
  have pos := positive.trans_le member
  have threshold := ((div_lt_iff₀ positive).mp large).trans_le
    (mul_le_mul_of_nonneg_left member (by positivity))
  have tangent := tan_pos_of_pos_of_lt_pi_div_two acute.1 acute.2
  have reciprocal : ((n+1:ℝ)*x)⁻¹ < tan ε := by
    simpa [one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr tangent) threshold
  rw [angles, angleLimit, if_neg pos.ne', (equation_3_11 (by positivity)).2]
  exact (arctan_strictMono reciprocal).trans_eq
    (arctan_tan (by linarith [pi_div_two_pos, acute.1]) acute.2)
abbrev StrictArctangentThreshold := @p133_l31_corrected

-- 133:42-47 Use a common third-tolerance tail.
theorem equation_3_12 (uniform : TendstoUniformly u f atTop) {ε : ℝ} (positive : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ x, dist (u n x) (f x) < ε/3 :=
  definition_3_6_3.mp uniform _ (by positivity)
abbrev UniformThird := @equation_3_12

-- 133:48-52 The selected approximant varies by less than a third near the base point.
theorem equation_3_13 [MetricSpace X] (regular : ∀ n, Continuous (u n)) (N : ℕ)
    (a : X) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x⦄, dist x a < δ → dist (u N x) (u N a) < ε/3 :=
  Metric.continuousAt_iff.mp (regular N).continuousAt _ (by positivity)
abbrev LocalThird := @equation_3_13

-- 133:38-60 A uniform limit of continuous maps is continuous.
theorem theorem_3_6_5 [MetricSpace X] (regular : ∀ n, Continuous (u n))
    (uniform : TendstoUniformly u f atTop) : Continuous f :=
  uniform.continuous (Frequently.of_forall regular)
abbrev ContinuousMetricUniformLimit := @theorem_3_6_5

-- 134:1-31 The uniform Cauchy criterion for complete targets.
theorem proposition_3_6_6 [CompleteSpace Y] (u : ℕ → X → Y) :
    (∃ f, TendstoUniformly u f atTop) ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, dist (u m x) (u n x) < ε := by
  constructor
  · rintro ⟨f, uniform⟩ ε positive
    obtain ⟨N, tail⟩ := definition_3_6_3.mp uniform _ (half_pos positive)
    refine ⟨N, fun m late n later x => (dist_triangle _ (f x) _).trans_lt ?_⟩
    rw [dist_comm (f x)]
    linarith [tail m late x, tail n later x]
  intro control
  have cauchy (x : X) : CauchySeq fun n => u n x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨N, tail⟩ := control ε positive
    exact ⟨N, fun m late n later => tail m late n later x⟩
  choose f limits using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  refine ⟨f, definition_3_6_3.mpr fun ε positive => ?_⟩
  obtain ⟨N, tail⟩ := control _ (half_pos positive)
  refine ⟨N, fun m late x => lt_of_le_of_lt ?_ (half_lt_self positive)⟩
  exact le_of_tendsto (tendsto_const_nhds.dist (limits x))
    ((eventually_ge_atTop N).mono fun n later => (tail m late n later x).le)
abbrev CompleteTargetUniformCriterion := @proposition_3_6_6

end Vasudeva.MetricSpaces.Chapter03
