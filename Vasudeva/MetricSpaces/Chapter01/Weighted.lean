import Vasudeva.MetricSpaces.Chapter01.Sequences
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology

variable {X : Type*}

def weighted (w : ℕ → ℝ) (d : ℕ → X → X → ℝ) (x y : X) :=
  ∑' k, w k * d k x y

structure Components (w : ℕ → ℝ) (d : ℕ → X → X → ℝ) : Prop where
  positive : ∀ k, 0 < w k
  finite : Summable w
  laws : ∀ k, definition_1_2_5 (d k)
  bounded : ∀ k x y, d k x y ≤ 1
  separates : ∀ x y, (∀ k, d k x y = 0) → x = y

namespace Components
variable {w : ℕ → ℝ} {d : ℕ → X → X → ℝ} (family : Components w d)
include family

lemma nonnegative (x y : X) (k : ℕ) : 0 ≤ w k * d k x y :=
  mul_nonneg (family.positive k).le ((family.laws k).nonneg x y)

lemma bound (x y : X) (k : ℕ) : w k * d k x y ≤ w k :=
  mul_le_of_le_one_right (family.positive k).le (family.bounded k x y)

lemma summable (x y : X) : Summable fun k => w k * d k x y :=
  Summable.of_nonneg_of_le (family.nonnegative x y) (family.bound x y) family.finite

lemma component_le (x y : X) (k : ℕ) : w k * d k x y ≤ weighted w d x y :=
  (family.summable x y).le_tsum k (fun i _ => family.nonnegative x y i)

lemma metric : definition_1_2_1 (weighted w d) := by
  refine ⟨(family.laws 0).points, fun x y => tsum_nonneg (family.nonnegative x y), ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro zero
      apply family.separates
      intro k
      have term := le_antisymm ((family.component_le x y k).trans_eq zero)
        (family.nonnegative x y k)
      exact (mul_eq_zero.mp term).resolve_left (family.positive k).ne'
    · rintro rfl
      simp [weighted, fun k => (family.laws k).self x]
  · intro x y
    exact tsum_congr fun k => congrArg (w k * ·) ((family.laws k).symm x y)
  · intro x y z
    unfold weighted
    rw [← (family.summable x y).tsum_add (family.summable y z)]
    exact (family.summable x z).tsum_le_tsum (fun k => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((family.laws k).triangle _ _ _) (family.positive k).le)
      ((family.summable x y).add (family.summable y z))

lemma limit (u : ℕ → X) (x : X) :
    Approaches (weighted w d) u x ↔ ∀ k, Approaches (d k) u x := by
  constructor
  · intro converges k ε positive
    obtain ⟨N, bound⟩ := converges _ (mul_pos (family.positive k) positive)
    exact ⟨N, fun n large => lt_of_mul_lt_mul_left
      ((family.component_le _ _ k).trans_lt (bound n large)) (family.positive k).le⟩
  · intro componentwise
    letI := family.metric.space
    apply (p045_l13 u x).mpr
    have tends (k : ℕ) : Tendsto (fun n => w k * d k (u n) x) atTop (𝓝 0) := by
      have zero : Tendsto (fun n => d k (u n) x) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε positive
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ((family.laws k).nonneg _ _)]
          using componentwise k ε positive
      simpa using zero.const_mul (w k)
    have series := tendsto_tsum_of_dominated_convergence
      (f := fun n k => w k * d k (u n) x) (g := fun _ => 0) family.finite tends
      (Eventually.of_forall fun n k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (family.nonnegative _ _ _)]
        exact family.bound _ _ _)
    change Tendsto (fun n => ∑' k, w k * d k (u n) x) atTop (𝓝 0)
    simpa only [tsum_zero] using series

end Components

def geometric (k : ℕ) := (1/2 : ℝ)^(k+1)
lemma geometricSummable : Summable geometric :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma compressedFamily [Nonempty X] {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)]
    [∀ i, Nonempty (Y i)] (observe : ∀ k, X → Y k)
    (separates : ∀ x y, (∀ k, observe k x = observe k y) → x = y) :
    Components geometric (fun k x y => compress (dist (observe k x) (observe k y))) := by
  refine ⟨fun k => by unfold geometric; positivity, geometricSummable, fun k => ?_,
    fun _ _ _ => (compress_lt_one dist_nonneg).le, ?_⟩
  · have laws := (proposition_1_2_3 (Y k)).1
    exact ⟨inferInstance, fun _ _ => laws.nonneg _ _, fun _ => (laws.zero _ _).mpr rfl,
      fun _ _ => laws.symm _ _, fun _ _ _ => laws.triangle _ _ _⟩
  · intro x y allZero
    exact separates x y fun k => ((proposition_1_2_3 (Y k)).1.zero _ _).mp (allZero k)

variable [Nonempty X] [MetricSpace X]

def seriesDistance : (ℕ → X) → (ℕ → X) → ℝ :=
  weighted geometric (fun k x y => compress (dist (x k) (y k)))

theorem example_1_2_4_ii (X : Type*) [Nonempty X] [MetricSpace X] :
    definition_1_2_1 (seriesDistance : (ℕ → X) → (ℕ → X) → ℝ) :=
  (compressedFamily (Y := fun _ => X) (fun k (x : ℕ → X) => x k) fun _ _ => funext).metric
abbrev GeometricallyWeightedMetric := @example_1_2_4_ii

theorem example_1_3_3_v (u : ℕ → ℕ → X) (x : ℕ → X) :
    Approaches seriesDistance u x ↔ ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (x k)) := by
  have family := compressedFamily (Y := fun _ => X) (fun k (v : ℕ → X) => v k)
    (fun _ _ => funext)
  unfold seriesDistance
  rw [family.limit]
  refine forall_congr' fun k => ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro tends ε positive
    obtain ⟨N, bound⟩ := tends (compress ε) (by unfold compress; positivity)
    refine ⟨N, fun n large => ?_⟩
    exact lt_of_not_ge fun tooFar =>
      (proposition_1_1_1.monotoneOn positive.le dist_nonneg tooFar).not_gt (bound n large)
  · intro tends ε positive
    obtain ⟨N, bound⟩ := tends ε positive
    exact ⟨N, fun n large => lt_of_le_of_lt
      (div_le_self dist_nonneg (le_add_of_nonneg_right dist_nonneg)) (bound n large)⟩
abbrev GeometricCoordinateConvergence := @example_1_3_3_v

def inverseSquares (k : ℕ) := (1 : ℝ) / ((k : ℝ) + 1)^2

lemma inverseSquaresSummable : Summable inverseSquares := by
  change Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)^2)
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem p068_l39 : HasSum inverseSquares (Real.pi ^ 2 / 6) := by
  change HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)^2) (Real.pi ^ 2 / 6)
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
abbrev InverseSquareWeightSum := p068_l39

def clipped (k : ℕ) (x y : ℕ → ℝ) := min 1 (dist (x k) (y k))

lemma clippedFamily : Components inverseSquares clipped := by
  have laws := example_1_2_2_xiv ℝ
  refine ⟨fun k => by unfold inverseSquares; positivity, inverseSquaresSummable, fun k => ?_,
    fun _ _ _ => min_le_left _ _, fun x y zero => funext fun k => (laws.zero _ _).mp (zero k)⟩
  exact ⟨inferInstance, fun _ _ => laws.nonneg _ _, fun _ => (laws.zero _ _).mpr rfl,
    fun _ _ => laws.symm _ _, fun _ _ _ => laws.triangle _ _ _⟩

theorem exercise_1_6_9_metric : definition_1_2_1 (weighted inverseSquares clipped) :=
  clippedFamily.metric
abbrev ClippedSeriesMetric := exercise_1_6_9_metric

theorem exercise_1_6_9_limit (u : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    Approaches (weighted inverseSquares clipped) u x ↔
      ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (x k)) := by
  rw [clippedFamily.limit]
  refine forall_congr' fun k => ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro tends ε positive
    obtain ⟨N, bound⟩ := tends _ (lt_min zero_lt_one positive)
    refine ⟨N, fun n large => ?_⟩
    have small := bound n large
    unfold clipped at small
    rcases min_lt_iff.mp small with impossible | near
    · exact ((min_le_left _ _).not_gt impossible).elim
    · exact near.trans_le (min_le_right _ _)
  · intro tends ε positive
    obtain ⟨N, near⟩ := tends ε positive
    exact ⟨N, fun n large => (min_le_right _ _).trans_lt (near n large)⟩
abbrev ClippedCoordinateCriterion := exercise_1_6_9_limit

abbrev Window (k : ℕ) := Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)
def window (k : ℕ) (f : C(ℝ, ℝ)) : C(Window k, ℝ) :=
  ⟨fun t => f t, f.continuous.comp continuous_subtype_val⟩

theorem p068_l61 (k : ℕ) :
    let d := fun f g => dist (window k f) (window k g)
    definition_1_2_5 d ∧ definition_1_2_5 (fun f g => compress (d f g)) ∧
      ∀ f g, d f g = (⨆ t : Window k, |f t - g t|) ∧
        (d f g = 0 ↔ EqOn f g (Window k)) ∧ compress (d f g) < 1 := by
  intro d
  have metric := (proposition_1_2_3 C(Window k, ℝ)).1
  refine ⟨⟨inferInstance, fun _ _ => dist_nonneg, fun _ => dist_self _, fun _ _ => dist_comm _ _,
    fun _ _ _ => dist_triangle _ _ _⟩, ⟨inferInstance, fun _ _ => metric.nonneg _ _,
    fun _ => (metric.zero _ _).mpr rfl, fun _ _ => metric.symm _ _, fun _ _ _ => metric.triangle _ _ _⟩,
    fun f g => ⟨?_, ?_, compress_lt_one dist_nonneg⟩⟩
  · simp only [d, ContinuousMap.dist_eq_iSup, window, ContinuousMap.coe_mk, Real.dist_eq]
  · rw [show d f g = dist (window k f) (window k g) from rfl, dist_eq_zero]
    exact ⟨fun same t inside => DFunLike.congr_fun same ⟨t, inside⟩,
      fun same => ContinuousMap.ext fun t => same t.property⟩
abbrev WindowPseudometrics := p068_l61

theorem exercise_1_6_10 :
    definition_1_2_1 (weighted geometric
      (fun k (f g : C(ℝ, ℝ)) => compress (dist (window k f) (window k g)))) := by
  apply Components.metric
  apply compressedFamily window
  intro f g same
  ext t
  obtain ⟨k, farther⟩ := exists_nat_gt |t|
  have inside : t ∈ Window k := by
    have := abs_lt.mp farther
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact DFunLike.congr_fun (same k) ⟨t, inside⟩
abbrev CompactWindowMetric := exercise_1_6_10

end Vasudeva.MetricSpaces.Chapter01
