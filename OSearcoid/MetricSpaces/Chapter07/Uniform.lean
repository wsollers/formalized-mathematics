import OSearcoid.MetricSpaces.Chapter07.Functions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Bornology Set Filter Metric Chapter01 Chapter02 Chapter06
open scoped Topology
variable {X Y : Type*} [MetricSpace Y]

def definition_7_7_6_pointwise (F : ℕ → X → Y) (g : X → Y) :=
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))
abbrev PointwiseLimit {X Y : Type*} [MetricSpace Y] := @definition_7_7_6_pointwise X Y _

def definition_7_7_6_uniform (F : ℕ → X → Y) (g : X → Y) :=
  (∀ n, controlled (F n) g) ∧ Tendsto (fun n => discrepancy (F n) g) atTop (𝓝 0)
abbrev UniformLimit {X Y : Type*} [MetricSpace Y] := @definition_7_7_6_uniform X Y _

variable {F : ℕ → X → Y} {g : X → Y}

theorem errorAt (uniform : UniformLimit F g) (n : ℕ) (x : X) :
    dist (F n x) (g x) ≤ discrepancy (F n) g := le_ciSup (uniform.1 n) x

theorem theorem_7_7_8 (uniform : UniformLimit F g) : PointwiseLimit F g :=
  fun x => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => errorAt uniform n x) uniform.2)
abbrev UniformLimitsArePointwiseLimits := @theorem_7_7_8

theorem uniqueUniform {h : X → Y} (pointwise : PointwiseLimit F g)
    (uniform : UniformLimit F h) : h = g :=
  funext fun x => tendsto_nhds_unique (theorem_7_7_8 uniform x) (pointwise x)

theorem p301_l03 (uniform : UniformLimit F g) {a : Y} {r : ℝ}
    (inside : range g ⊆ ball a r) : ∀ᶠ n in atTop, range (F n) ⊆ ball a (r + 1) := by
  filter_upwards [uniform.2.eventually (gt_mem_nhds zero_lt_one)] with n small
  rintro _ ⟨x, rfl⟩
  rw [mem_ball, add_comm]
  exact (dist_triangle _ (g x) _).trans_lt (add_lt_add
    ((errorAt uniform n x).trans_lt small) (mem_ball.mp (inside (mem_range_self x))))
abbrev UniformApproximationEnlargesTheRangeBallByOne := @p301_l03

theorem p300_l76 (uniform : UniformLimit F g) (bounds : ∀ n, BoundedFunction (F n)) :
    ∃ n, ∀ x y, dist (g x) (g y) ≤ 2 + diam (range (F n)) := by
  obtain ⟨n, small⟩ := (uniform.2.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨n, fun x y => ?_⟩
  have middle := dist_le_diam_of_mem (bounds n) (mem_range_self x) (mem_range_self y)
  linarith [errorAt uniform n x, errorAt uniform n y, dist_comm (g x) (F n x),
    dist_triangle (g x) (F n x) (g y), dist_triangle (F n x) (F n y) (g y)]
abbrev OneUniformApproximantBoundsTheLimitDiameter := @p300_l76

theorem exercise_7_6 (bounds : ∀ n, BoundedFunction (F n)) (uniform : UniformLimit F g) :
    BoundedFunction g := by
  obtain ⟨n, estimate⟩ := p300_l76 uniform bounds
  exact Metric.isBounded_range_iff.mpr ⟨_, estimate⟩
abbrev UniformLimitsOfBoundedFunctionsAreBounded := @exercise_7_6

theorem exercise_7_9 (unbounded : ∀ n, ¬ BoundedFunction (F n)) (bound : BoundedFunction g) :
    ¬ UniformLimit F g := by
  intro uniform
  let C := discrepancy (F 0) g
  apply unbounded 0
  apply Metric.isBounded_range_iff.mpr
  refine ⟨C + (diam (range g) + C), fun x y => ?_⟩
  exact (dist_triangle _ (g x) _).trans (add_le_add (errorAt uniform 0 x)
    ((dist_triangle _ (g y) _).trans (add_le_add
      (dist_le_diam_of_mem bound (mem_range_self x) (mem_range_self y))
      ((dist_comm _ _).trans_le (errorAt uniform 0 y)))))
abbrev UnboundedTermsPrecludeABoundedUniformLimit := @exercise_7_9

variable [Nonempty X]

theorem uniformByBound {error : ℕ → ℝ} (small : Tendsto error atTop (𝓝 0))
    (controls : ∀ n x, dist (F n x) (g x) ≤ error n) : UniformLimit F g := by
  have finite (n) : controlled (F n) g :=
    ⟨error n, by rintro _ ⟨x, rfl⟩; exact controls n x⟩
  exact ⟨finite, squeeze_zero (fun n => dist_nonneg.trans
    (le_ciSup (finite n) (Classical.arbitrary X))) (fun n => ciSup_le (controls n)) small⟩

theorem note_7_7_7 : UniformLimit F g ↔
    (∀ n, controlled (F n) g) ∧ TendstoUniformly F g atTop := by
  constructor
  · intro uniform
    refine ⟨uniform.1, Metric.tendstoUniformly_iff.mpr fun r positive => ?_⟩
    filter_upwards [uniform.2.eventually (gt_mem_nhds positive)] with n small x
    exact (dist_comm _ _).trans_lt ((errorAt uniform n x).trans_lt small)
  rintro ⟨finite, usual⟩
  refine ⟨finite, Metric.tendsto_nhds.mpr fun r positive => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp usual _ (half_pos positive)] with n close
  have nonnegative : 0 ≤ discrepancy (F n) g :=
    dist_nonneg.trans (le_ciSup (finite n) (Classical.arbitrary X))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nonnegative]
  exact lt_of_le_of_lt (ciSup_le fun x => (dist_comm _ _).trans_le (close x).le)
    (half_lt_self positive)
abbrev UniformConvergenceRequiresEveryErrorToBeBounded := @note_7_7_7

theorem note_7_7_7_bounded (f : ℕ → BMap X Y) (target : BMap X Y) :
    UniformLimit (fun n => (f n).val) target.val ↔ Tendsto f atTop (𝓝 target) :=
  ⟨fun uniform => tendsto_iff_dist_tendsto_zero.mpr uniform.2,
    fun limit => ⟨fun n => p124_l33 (f n).property target.property,
      tendsto_iff_dist_tendsto_zero.mp limit⟩⟩
abbrev UniformConvergenceEqualsBoundedFunctionMetricConvergence := @note_7_7_7_bounded

theorem theorem_7_7_1 {f : ℕ → BMap X Y} {target : BMap X Y}
    (limit : Tendsto f atTop (𝓝 target)) :
    PointwiseLimit (fun n => (f n).val) target.val :=
  theorem_7_7_8 ((note_7_7_7_bounded _ _).mpr limit)
abbrev SupremumMetricLimitsConvergeAtEachArgument := @theorem_7_7_1

theorem p128_l32 {f : ℕ → BMap X Y} (bound : IsBounded (range f))
    (pointwise : PointwiseLimit (fun n => (f n).val) g) (x : X) :
    dist (g x) ((f 0).val x) ≤ diam (range f) :=
  le_of_tendsto ((pointwise x).dist tendsto_const_nhds) (Eventually.of_forall fun n =>
    (evalGap (f n) (f 0) x).trans
      (dist_le_diam_of_mem bound (mem_range_self n) (mem_range_self 0)))
abbrev PointwiseLimitRemainsNearTheFirstFunction := @p128_l32

theorem theorem_7_7_4 {f : ℕ → BMap X Y} (bound : IsBounded (range f))
    (pointwise : PointwiseLimit (fun n => (f n).val) g) : BoundedFunction g := by
  obtain ⟨C, initial⟩ := Metric.isBounded_range_iff.mp (f 0).property
  apply Metric.isBounded_range_iff.mpr
  refine ⟨diam (range f) + (C + diam (range f)), fun x y => ?_⟩
  exact (dist_triangle _ ((f 0).val x) _).trans (add_le_add (p128_l32 bound pointwise x)
    ((dist_triangle _ ((f 0).val y) _).trans (add_le_add (initial x y)
      ((dist_comm _ _).trans_le (p128_l32 bound pointwise y)))))
abbrev BoundedFamiliesHaveBoundedPointwiseLimits := @theorem_7_7_4

theorem exercise_7_15 {f h : ℕ → X → ℝ} {u v : X → ℝ}
    (first : UniformLimit f u) (second : UniformLimit h v) :
    UniformLimit (fun n x => f n x + h n x) (fun x => u x + v x) := by
  apply uniformByBound (error := fun n => discrepancy (f n) u + discrepancy (h n) v)
    (by simpa only [add_zero] using first.2.add second.2)
  intro n x
  refine le_trans ?_ (add_le_add (errorAt first n x) (errorAt second n x))
  simp only [Real.dist_eq]
  rw [show f n x + h n x - (u x + v x) = (f n x - u x) + (h n x - v x) by ring]
  exact abs_add_le _ _
abbrev UniformLimitsRespectAddition := @exercise_7_15

end OSearcoid.MetricSpaces.Chapter07
