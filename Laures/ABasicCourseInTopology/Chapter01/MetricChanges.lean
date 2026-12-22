import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Filter Topology

variable {X : Type*}

theorem exercise_1_1_1_a (d : X → X → ℝ) :
    definition_1_1_1 d ↔ (∀ x y, d x y = 0 ↔ x = y) ∧
      ∀ x y z, d x y ≤ d x z + d y z := by
  constructor
  · rintro ⟨_, h, hs, ht⟩
    exact ⟨h, fun x y z => by rw [hs y z]; exact ht x z y⟩
  rintro ⟨h, ht⟩
  have diag (x) := (h x x).mpr rfl
  have hs (x y) : d x y = d y x := by linarith [ht x y x, ht y x y, diag x, diag y]
  refine ⟨fun x y => ?_, h, hs, fun x y z => ?_⟩
  · linarith [diag x, ht x x y]
  · rw [hs y z]; exact ht x z y
abbrev CommonEndpointTest := @exercise_1_1_1_a

theorem exercise_1_1_1_b : ∃ d : Bool → Bool → ℝ,
    (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    ¬ definition_1_1_1 d := by
  let d (x y : Bool) : ℝ := if x = y then 0 else if x then 2 else 1
  refine ⟨d, fun x y => ?_, fun x y z => ?_, fun h => ?_⟩
  · cases x <;> cases y <;> norm_num [d]
  · cases x <;> cases y <;> cases z <;> norm_num [d]
  · have := h.2.2.1 true false
    norm_num [d] at this
abbrev DirectedTriangleCounterexample := exercise_1_1_1_b

abbrev Plane := ℝ × ℝ

theorem exercise_1_1_2_metrics (x y : Plane) :
    dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) = |x.1 - y.1| + |x.2 - y.2| ∧
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = √((x.1 - y.1)^2 + (x.2 - y.2)^2) ∧
    dist x y = max |x.1 - y.1| |x.2 - y.2| := by
  rw [WithLp.prod_dist_eq_of_L1, WithLp.prod_dist_eq_of_L2, Prod.dist_eq]
  simp [Real.dist_eq, sq_abs]
abbrev ThreePlaneDistances := exercise_1_1_2_metrics

theorem exercise_1_1_2 {α : Type*} (l : Filter α) (u : α → Plane) (x : Plane) :
    (Tendsto (WithLp.toLp 1 ∘ u) l (𝓝 (WithLp.toLp 1 x)) ↔ Tendsto u l (𝓝 x)) ∧
    (Tendsto (WithLp.toLp 2 ∘ u) l (𝓝 (WithLp.toLp 2 x)) ↔ Tendsto u l (𝓝 x)) := by
  have aux (e : Plane ≃ₜ WithLp 1 Plane) :
      Tendsto (e ∘ u) l (𝓝 (e x)) ↔ Tendsto u l (𝓝 x) := by
    constructor
    · intro h
      simpa [Function.comp_def] using (e.symm.continuous.tendsto (e x)).comp h
    · exact fun h => (e.continuous.tendsto x).comp h
  refine ⟨aux (WithLp.homeomorphProd 1 ℝ ℝ).symm, ?_⟩
  exact ⟨fun h => (WithLp.prod_continuous_ofLp 2 ℝ ℝ).continuousAt.tendsto.comp h,
    fun h => (WithLp.prod_continuous_toLp 2 ℝ ℝ).continuousAt.tendsto.comp h⟩
abbrev SamePlaneLimits := @exercise_1_1_2

def squash (r : ℝ) := r / (1 + r)

theorem squash_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squash a ≤ squash b ↔ a ≤ b := by
  unfold squash
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + b)]
  constructor <;> intro h <;> linarith

variable [MetricSpace X]

theorem exercise_1_1_3_metric :
    definition_1_1_1 (fun x y : X => squash (dist x y)) ∧
    ∀ x y : X, squash (dist x y) < 1 := by
  refine ⟨⟨fun x y => ?_, fun x y => ?_, fun x y => congrArg squash (dist_comm x y), fun x y z => ?_⟩,
    fun x y => ?_⟩
  · unfold squash; positivity
  · have h : 0 < 1 + dist x y := by positivity
    simp [squash, div_eq_zero_iff, h.ne']
  · apply le_trans ((squash_le dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
      (dist_triangle x y z))
    unfold squash
    rw [add_div]
    exact add_le_add
      (div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith [dist_nonneg (x := y) (y := z)]))
      (div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith [dist_nonneg (x := x) (y := y)]))
  · exact (div_lt_one (by positivity : 0 < 1 + dist x y)).mpr (by linarith)
abbrev BoundedDistance := @exercise_1_1_3_metric

theorem exercise_1_1_3_limits {α : Type*} (l : Filter α) (u : α → X) (x : X) :
    Tendsto (fun i => squash (dist (u i) x)) l (𝓝 0) ↔ Tendsto u l (𝓝 x) := by
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hp : 0 < squash ε := by unfold squash; positivity
    filter_upwards [h.eventually (gt_mem_nhds hp)] with i hi
    exact lt_of_not_ge fun h' => not_le.mpr hi ((squash_le hε.le dist_nonneg).mpr h')
  · intro h
    have hd := tendsto_iff_dist_tendsto_zero.mp h
    have hdiv := hd.div (tendsto_const_nhds.add hd) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
abbrev BoundedMetricLimits := @exercise_1_1_3_limits

end Laures.ABasicCourseInTopology.Chapter01
