import Vasudeva.MetricSpaces.Chapter01.Transformations
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Filter Topology Set
open scoped ENNReal
variable {X E S : Type*}

abbrev definition_1_3_1 (X : Type*) := ℕ → X
abbrev PointSequence := definition_1_3_1

def definition_1_3_2 (d : X → X → ℝ) (u : ℕ → X) (x : X) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, d (u n) x < ε
abbrev Approaches {X : Type*} := @definition_1_3_2 X

def p045_l11 (d : X → X → ℝ) (u : ℕ → X) := ∃ x, Approaches d u x
abbrev ConvergentIn {X : Type*} := @p045_l11 X

def p045_l12 (d : X → X → ℝ) (u : ℕ → X) := ¬ConvergentIn d u
abbrev DivergentIn {X : Type*} := @p045_l12 X

lemma approaches_dist [MetricSpace X] {u : ℕ → X} {x : X} :
    Approaches dist u x ↔ Tendsto u atTop (𝓝 x) := Metric.tendsto_atTop.symm

theorem p045_l13 [MetricSpace X] (u : ℕ → X) (x : X) :
    Approaches dist u x ↔ Tendsto (fun n => dist (u n) x) atTop (𝓝 0) :=
  approaches_dist.trans tendsto_iff_dist_tendsto_zero
abbrev DistanceLimitCriterion := @p045_l13

theorem p045_l18 {d : X → X → ℝ} (laws : definition_1_2_1 d) {u : ℕ → X} {x y : X}
    (first : Approaches d u x) (second : Approaches d u y) : x = y := by
  letI := laws.space
  exact tendsto_nhds_unique (approaches_dist.mp first) (approaches_dist.mp second)
abbrev UniqueMetricLimit := @p045_l18

theorem example_1_3_3_i (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n => |u n - x|) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]; simp only [Real.dist_eq]
abbrev AbsoluteErrorLimit := example_1_3_3_i

theorem example_1_3_3_ii {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (u : ℕ → Tuple p n) (x : Tuple p n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) := by
  constructor
  · intro tends i
    exact ((PiLp.continuous_apply p _ i).tendsto x).comp tends
  · intro coordinates
    have product : Tendsto (fun k i => u k i) atTop (𝓝 (fun i => x i)) :=
      tendsto_pi_nhds.mpr coordinates
    exact ((PiLp.continuous_toLp p (fun _ : Fin n => ℝ)).tendsto _).comp product
abbrev PowerMetricCoordinateLimits := @example_1_3_3_ii

theorem example_1_3_3_iii {n : ℕ} (u : ℕ → Tuple ∞ n) (x : Tuple ∞ n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) :=
  example_1_3_3_ii u x
abbrev MaximumMetricCoordinateLimits := @example_1_3_3_iii

lemma eq_of_discrete_lt_one {x y : X} (near : discrete x y < 1) : x = y := by
  by_contra different
  simp [discrete, different] at near

theorem example_1_3_3_iv (u : ℕ → X) (x : X) :
    Approaches discrete u x ↔ ∀ᶠ n in atTop, u n = x := by
  classical
  constructor
  · intro tends
    obtain ⟨start, bound⟩ := tends 1 zero_lt_one
    exact eventually_atTop.mpr ⟨start, fun n large => eq_of_discrete_lt_one (bound n large)⟩
  · intro fixed ε positive
    exact eventually_atTop.mp (fixed.mono fun n same => by simpa [discrete, same])
abbrev DiscreteLimit := @example_1_3_3_iv

variable [NormedAddCommGroup E]

theorem example_1_3_3_vii {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → PowerSpace E p}
    {x : PowerSpace E p} (converges : Tendsto u atTop (𝓝 x)) (i : ℕ) :
    Tendsto (fun k => u k i) atTop (𝓝 (x i)) :=
  ((lp.lipschitzWith_one_eval p i).continuous.tendsto x).comp converges
abbrev PowerSequenceCoordinateLimit := @example_1_3_3_vii

theorem p048_l60 {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : PowerSpace ℝ p) :
    let moving : ℕ → PowerSpace ℝ p := fun n => x + lp.single p n (1 : ℝ)
    (∀ i, Tendsto (fun n => moving n i) atTop (𝓝 (x i))) ∧
      (∀ n, dist (moving n) x = 1) ∧ ¬Tendsto moving atTop (𝓝 x) := by
  have positive : 0 < p := zero_lt_one.trans_le Fact.out
  have far (n : ℕ) : dist (x + lp.single p n (1 : ℝ)) x = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, lp.norm_single positive, norm_one]
  refine ⟨fun i => ?_, far, fun tends => ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n larger
    simp only [lp.coeFn_add, Pi.add_apply,
      lp.single_apply_ne (E := fun _ : ℕ => ℝ) p n 1 larger.ne, add_zero]
  · obtain ⟨start, bound⟩ := Metric.tendsto_atTop.mp tends 1 zero_lt_one
    exact (far start).ge.not_gt (bound start le_rfl)
abbrev MovingUnitVector := @p048_l60

def cutoff {p : ℝ≥0∞} (m : ℕ) (x : PowerSpace E p) : PowerSpace E p :=
  ∑ i ∈ Finset.range m, lp.single p i (x i)

theorem theorem_1_3_4 {p : ℝ≥0∞} [Fact (1 ≤ p)] (finite : p ≠ ∞)
    (u : ℕ → PowerSpace E p) (x : PowerSpace E p)
    (coordinates : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)))
    (tails : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ k, ‖u k - cutoff m (u k)‖ < ε) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨M, small⟩ := tails _ third
  have fixedLimit : Tendsto (fun m => cutoff m x) atTop (𝓝 x) :=
    (lp.hasSum_single finite x).tendsto_sum_nat
  obtain ⟨N, near⟩ := Metric.tendsto_atTop.mp fixedLimit _ third
  let m := max M N
  have heads : Tendsto (fun k => cutoff m (u k)) atTop (𝓝 (cutoff m x)) := by
    unfold cutoff
    exact tendsto_finsetSum _ fun i _ =>
      ((lp.isometry_single i).continuous.tendsto _).comp (coordinates i)
  obtain ⟨start, bound⟩ := Metric.tendsto_atTop.mp heads _ third
  refine ⟨start, fun k large => ?_⟩
  have first : dist (u k) (cutoff m (u k)) < ε/3 := by
    rw [dist_eq_norm]; exact small m (le_max_left _ _) k
  linarith [dist_triangle (u k) (cutoff m (u k)) x,
    dist_triangle (cutoff m (u k)) (cutoff m x) x, bound k large, near m (le_max_right _ _)]
abbrev CoordinateAndUniformTailLimit := @theorem_1_3_4

abbrev ConstantCurves := {f : Icc (0 : ℝ) 1 → ℝ // ∀ s t, f s = f t}
def valueAtZero (f : ConstantCurves) : ℝ := f.val ⟨0, by norm_num⟩

theorem p051_l01_counterexample :
    let d := fun f g => dist (valueAtZero f) (valueAtZero g)
    Nontrivial ConstantCurves ∧ definition_1_2_1 d ∧
      ∀ (u : ℕ → ConstantCurves) (f : ConstantCurves), Approaches d u f ↔
        ∀ t, Tendsto (fun n => (u n).val t) atTop (𝓝 (f.val t)) := by
  intro d
  let constant (x : ℝ) : ConstantCurves := ⟨fun _ => x, fun _ _ => rfl⟩
  letI : Nonempty ConstantCurves := ⟨constant 0⟩
  have same (f : ConstantCurves) (t) : f.val t = valueAtZero f := f.property t _
  have injective : Function.Injective valueAtZero := by
    intro f g equal
    exact Subtype.ext (funext fun t => (same f t).trans (equal.trans (same g t).symm))
  refine ⟨⟨constant 0, constant 1, fun equal => zero_ne_one (congrArg valueAtZero equal)⟩,
    pullMetric injective, fun u f => ?_⟩
  change Approaches dist (valueAtZero ∘ u) (valueAtZero f) ↔ _
  rw [approaches_dist]
  constructor
  · intro tends t
    simpa only [same, Function.comp_def] using tends
  · exact fun pointwise => pointwise ⟨0, by norm_num⟩
abbrev PointwiseOnConstantFunctions := p051_l01_counterexample

theorem example_1_3_5_ii {a b : ℝ} (u : ℕ → C(Icc a b, E)) (x : C(Icc a b, E)) :
    Tendsto u atTop (𝓝 x) ↔ TendstoUniformly (fun n t => u n t) x atTop :=
  ContinuousMap.tendsto_iff_tendstoUniformly
abbrev UniformContinuousFunctionLimit := @example_1_3_5_ii

theorem example_1_3_5_iii [Nonempty S] (u : ℕ → BoundedMaps S E) (x : BoundedMaps S E) :
    Tendsto u atTop (𝓝 x) ↔ TendstoUniformly (fun n t => u n t) x atTop := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  constructor
  · intro tends ε positive
    filter_upwards [tends ε positive] with n small
    intro t
    rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at small
    exact lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - x) t) small
  · intro uniform ε positive
    filter_upwards [uniform _ (half_pos positive)] with n small
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le' (ε/2) ?_) (half_lt_self positive)
    intro t
    change ‖x t - u n t‖ ≤ ε / 2
    rw [← dist_eq_norm]
    exact (small t).le
abbrev UniformBoundedFunctionLimit := @example_1_3_5_iii

end Vasudeva.MetricSpaces.Chapter01
