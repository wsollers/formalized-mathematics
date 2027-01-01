import Vasudeva.MetricSpaces.Chapter05.Ascoli
import Vasudeva.MetricSpaces.Chapter05.SetExercises

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Filter Set Metric Topology Chapter01 Chapter02

def risingStep (n : ℕ) : UnitCurve :=
  ⟨fun x => max (-1/2) (min (1/2) ((((n : ℝ)+1) * ((n : ℝ)+2)) * x.val - ((n : ℝ)+3/2))),
    by fun_prop⟩

private lemma stepBound (n : ℕ) (x : UnitSegment) : |risingStep n x| ≤ 1/2 := by
  simp only [risingStep, ContinuousMap.coe_mk, neg_div]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma stepEndpoints (n : ℕ) :
    (∀ x : UnitSegment, x.val ≤ stepRadius (n+1) → risingStep n x = -1/2) ∧
    (∀ x : UnitSegment, stepRadius n ≤ x.val → risingStep n x = 1/2) := by
  have positive : 0 ≤ ((n : ℝ)+1)*((n : ℝ)+2) := by positivity
  constructor
  · intro x small
    have value : ((n : ℝ)+1)*((n : ℝ)+2)*stepRadius (n+1) = n+1 := by
      simp only [stepRadius, Nat.cast_add, Nat.cast_one, show (n : ℝ)+1+1 = n+2 by ring]
      field_simp
    exact max_eq_left (min_le_of_right_le (by linarith [mul_le_mul_of_nonneg_left small positive]))
  intro x large
  have value : ((n : ℝ)+1)*((n : ℝ)+2)*stepRadius n = n+2 := by
    unfold stepRadius; field_simp
  simp only [risingStep, ContinuousMap.coe_mk]
  rw [min_eq_left (by linarith [mul_le_mul_of_nonneg_left large positive])]
  norm_num

theorem p203_l10 :
    (∀ n, risingStep n ∈ closedBall (0 : UnitCurve) 1) ∧
    (∀ m n, m ≠ n → dist (risingStep m) (risingStep n) = 1) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ¬CauchySeq (risingStep ∘ φ) := by
  have ordered (m n : ℕ) (earlier : m < n) : dist (risingStep m) (risingStep n) = 1 := by
    apply le_antisymm
    · apply (ContinuousMap.dist_le zero_le_one).mpr
      intro x
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [stepBound m x, stepBound n x])
    let x := reciprocalPoint n
    have lower : dist (risingStep m x) (risingStep n x) ≤ dist (risingStep m) (risingStep n) :=
      ContinuousMap.dist_apply_le_dist x
    rw [(stepEndpoints m).1 x (radiusAntitone earlier), (stepEndpoints n).2 x le_rfl,
      Real.dist_eq] at lower
    norm_num at lower
    exact lower
  refine ⟨fun n => ?_, fun m n different => ?_, fun φ increasing cauchy => ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    apply (ContinuousMap.norm_le (risingStep n) zero_le_one).mpr
    intro x
    rw [Real.norm_eq_abs]
    exact (stepBound n x).trans (by norm_num)
  · rcases lt_or_gt_of_ne different with less | more
    · exact ordered _ _ less
    rw [dist_comm]
    exact ordered _ _ more
  obtain ⟨N, estimate⟩ := Metric.cauchySeq_iff.mp cauchy 1 one_pos
  exact (ordered _ _ (increasing N.lt_succ_self)).not_lt (estimate N le_rfl _ N.le_succ)
abbrev UnitSeparatedPiecewiseLinearCurves := p203_l10

theorem exercise_5_6_6 : ¬IsCompact (closedBall (0 : UnitCurve) 1) := by
  intro compact
  obtain ⟨φ, increasing, cauchy⟩ := (theorem_5_1_12 _).mp compact.totallyBounded
    risingStep p203_l10.1
  exact p203_l10.2.2 φ increasing cauchy
abbrev ContinuousUnitBallNotCompact := exercise_5_6_6

theorem p203_l45 {r : ℝ} (positive : 0 < r) : ¬IsCompact (closedBall (0 : UnitCurve) r) := by
  intro compact
  apply exercise_5_6_6
  apply (compact.image (f := fun f : UnitCurve => r⁻¹ • f)
    (continuous_const_smul r⁻¹)).of_isClosed_subset isClosed_closedBall
  intro f member
  rw [mem_closedBall, dist_zero_right] at member
  exact ⟨r • f, by rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos positive]; exact mul_le_of_le_one_right positive.le member,
    inv_smul_smul₀ positive.ne' f⟩
abbrev NoCompactPositiveRadiusCurveBall := @p203_l45

theorem exercise_5_6_7 : ¬LocallyCompactSpace UnitCurve := by
  intro localCompact
  obtain ⟨_, positive, compact⟩ := Metric.exists_isCompact_closedBall (0 : UnitCurve)
  exact p203_l45 positive compact
abbrev ContinuousCurvesNotLocallyCompact := exercise_5_6_7

def shortSelfMaps : Set UnitCurve :=
  {f | (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x y, dist (f x) (f y) ≤ dist x y}

theorem exercise_5_6_9_counterexample :
    ∃ f ∈ shortSelfMaps, sSup (range (fun t => |f origin - f t|)) ≠ 0 := by
  let f : UnitCurve := ⟨Subtype.val, continuous_subtype_val⟩
  have upper : BddAbove (range (fun t => |f origin - f t|)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [f, origin, abs_of_nonneg t.property.1] using t.property.2
  refine ⟨f, ⟨fun x => x.property, fun _ _ => le_rfl⟩, ?_⟩
  let endpoint : UnitSegment := ⟨1, by norm_num⟩
  have positive : 0 < |f origin - f endpoint| := by norm_num [f, origin, endpoint]
  exact (positive.trans_le (le_csSup upper (mem_range_self endpoint))).ne'
abbrev OneCurveFormulaFailsOnDiagonal := exercise_5_6_9_counterexample

-- Uniform distance used because of Errata Vasudeva-045.
theorem exercise_5_6_9_corrected : IsCompact shortSelfMaps := by
  have closed : IsClosed shortSelfMaps := by
    rw [show shortSelfMaps =
        (⋂ x : UnitSegment, {f : UnitCurve | f x ∈ Icc (0 : ℝ) 1}) ∩
        (⋂ x : UnitSegment, ⋂ y : UnitSegment, {f : UnitCurve | dist (f x) (f y) ≤ dist x y})
        by ext f; simp only [shortSelfMaps, mem_setOf_eq, mem_inter_iff, mem_iInter]]
    exact (isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const x)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const)
  exact (theorem_5_5_5 closed).mpr
    ⟨⟨1, one_pos, fun f inside x => by rw [abs_of_nonneg (inside.1 x).1]; exact (inside.1 x).2⟩,
      fun ε positive => ⟨ε, positive, fun f inside x y near => (inside.2 x y).trans_lt near⟩⟩
abbrev NonexpansiveSelfMapsCompactInSupMetric := exercise_5_6_9_corrected

theorem equation_5_9 (u : ℕ → UnitCurve) (N : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ n ≤ N, ∀ x y, dist x y < δ → dist (u n x) (u n y) < ε/3 := by
  obtain ⟨δ, radius, common⟩ := equation_5_5
    (example_5_5_2_i ((finite_Iic N).image u)) positive
  exact ⟨δ, radius, fun n earlier => common _ (mem_image_of_mem _ earlier)⟩
abbrev FinitePrefixThirdTolerance := @equation_5_9

theorem exercise_5_6_20 {u : ℕ → UnitCurve} {f : UnitSegment → ℝ}
    (uniform : TendstoUniformly (fun n x => u n x) f atTop) : definition_5_5_1 (range u) := by
  let limit : UnitCurve := ⟨f, uniform.continuous
    (Eventually.of_forall fun n => (u n).continuous).frequently⟩
  have converges : Tendsto u atTop (𝓝 limit) := by
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    filter_upwards [Metric.tendstoUniformly_iff.mp uniform _ (half_pos positive)] with n near
    rw [dist_comm]
    exact ((ContinuousMap.dist_le (half_pos positive).le).mpr fun x => (near x).le).trans_lt
      (half_lt_self positive)
  intro ε positive
  obtain ⟨δ, radius, common⟩ := compactModulus (exercise_5_6_16 converges) ε positive
  exact ⟨δ, radius, fun g inside => common g (mem_insert_of_mem _ inside)⟩
abbrev UniformlyConvergentCurvesEquicontinuous := @exercise_5_6_20

end Vasudeva.MetricSpaces.Chapter05
