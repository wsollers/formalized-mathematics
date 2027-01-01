import Copson.MetricSpaces.Chapter07.CompactImages
import Copson.MetricSpaces.Chapter02.MetricLaws
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Filter Metric Topology
namespace Copson.MetricSpaces.Chapter07

variable {X Y : Type*} [MetricSpace Y] {terms : ℕ → X → Y} {limit : X → Y}

def p107_l06 (terms : ℕ → X → Y) (limit : X → Y) :=
  ∀ x, Tendsto (fun n => terms n x) atTop (𝓝 (limit x))
abbrev PointwiseLimit := @p107_l06

theorem p107_l09 (existsAtEach : ∀ x, ∃ y, Tendsto (fun n => terms n x) atTop (𝓝 y)) :
    ∃! limit, p107_l06 terms limit := by
  choose limit limits using existsAtEach
  exact ⟨limit, limits, fun _ other => funext fun x => tendsto_nhds_unique (other x) (limits x)⟩
abbrev AssemblePointwiseLimit := @p107_l09

theorem p107_l10 : p107_l06 terms limit ↔
    ∀ ε > 0, ∀ x, ∃ start, ∀ n ≥ start, dist (terms n x) (limit x) < ε := by
  simp only [p107_l06, Metric.tendsto_nhds, eventually_atTop]
  exact ⟨fun bound ε positive x => bound x ε positive, fun bound x ε positive => bound ε positive x⟩
abbrev PointwiseTailCriterion := @p107_l10

open Classical in
def p107_l15 (pointwise : p107_l06 terms limit) {ε : ℝ} (positive : 0 < ε) (x : X) :=
  Nat.find (p107_l10.mp pointwise ε positive x)
abbrev FirstGoodIndex := @p107_l15

theorem p107_l17 (pointwise : p107_l06 terms limit) {ε : ℝ} (positive : 0 < ε) (x : X) :
    IsLeast {k | ∀ n ≥ k, dist (terms n x) (limit x) < ε} (p107_l15 pointwise positive x) := by
  classical
  exact ⟨Nat.find_spec (p107_l10.mp pointwise ε positive x), fun _ good => Nat.find_min' _ good⟩
abbrev FirstGoodIndexMinimal := @p107_l17

theorem p107_l23 : TendstoUniformly terms limit atTop ↔
    ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ x, dist (terms n x) (limit x) < ε := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, dist_comm (limit _) (terms _ _)]
abbrev UniformTailCriterion := @p107_l23

theorem p107_l18 (pointwise : p107_l06 terms limit) : TendstoUniformly terms limit atTop ↔
    ∀ ε : ℝ, ∀ positive : 0 < ε, BddAbove (range (p107_l15 pointwise positive)) := by
  rw [p107_l23]
  constructor
  · intro uniform ε positive
    obtain ⟨start, tail⟩ := uniform ε positive
    refine ⟨start, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (p107_l17 pointwise positive x).2 (fun n late => tail n late x)
  · intro bounded ε positive
    obtain ⟨bound, above⟩ := bounded ε positive
    exact ⟨bound, fun n late x => (p107_l17 pointwise positive x).1 n
      ((above (mem_range_self x)).trans late)⟩
abbrev UniformIffFirstIndicesBounded := @p107_l18

theorem p107_l17_b :
    ∃ terms : ℕ → ℕ → ℝ, ∃ converges : p107_l06 terms (fun _ => 0),
      ¬ BddAbove (range (p107_l15 converges one_pos)) := by
  let terms := fun n x : ℕ => if n < x then (1 : ℝ) else 0
  have converges : p107_l06 terms (fun _ => 0) := fun x => tendsto_const_nhds.congr'
    ((eventually_ge_atTop x).mono fun n late => (if_neg (not_lt.mpr late)).symm)
  refine ⟨terms, converges, ?_⟩
  rintro ⟨bound, above⟩
  have impossible := (p107_l17 converges one_pos (bound+1)).1 bound (above (mem_range_self _))
  norm_num [terms, Real.dist_eq] at impossible
abbrev DelayedDropHasUnboundedThresholds := p107_l17_b

theorem p107_l22 (pointwise : p107_l06 terms limit) {ε : ℝ} (positive : 0 < ε)
    (bounded : BddAbove (range (p107_l15 pointwise positive))) :
    IsLeast {k | ∀ n ≥ k, ∀ x, dist (terms n x) (limit x) < ε}
      (sSup (range (p107_l15 pointwise positive))) := by
  refine ⟨fun n late x => (p107_l17 pointwise positive x).1 n
    ((le_csSup bounded (mem_range_self x)).trans late), ?_⟩
  intro start good
  apply csSup_le'
  rintro _ ⟨x, rfl⟩
  exact (p107_l17 pointwise positive x).2 (fun n late => good n late x)
abbrev LeastCommonTailIsSupremum := @p107_l22

abbrev p107_l28 (X Y : Type*) [MetricSpace Y] := @BoundedContinuousFunction X Y ⊥ _
abbrev BoundedMaps := p107_l28

def p107_l31 (f g : BoundedMaps X Y) := ⨆ x, dist (f x) (g x)
abbrev SupremumDistance := @p107_l31

theorem p107_l32 (X Y : Type*) [MetricSpace Y] :
    Chapter02.IsMetric (p107_l31 (X := X) (Y := Y)) := by
  letI : TopologicalSpace X := ⊥
  have same : (p107_l31 (X := X) (Y := Y)) = dist :=
    funext fun _ => funext fun _ => BoundedContinuousFunction.dist_eq_iSup.symm
  rw [same]
  exact Chapter02.p025_l13
abbrev SupremumDistanceMetric := p107_l32

variable {functions : ℕ → BoundedMaps X Y} {target : BoundedMaps X Y}

theorem p108_l18 : TendstoUniformly (fun n x => functions n x) target atTop ↔
    Tendsto functions atTop (𝓝 target) := by
  letI : TopologicalSpace X := ⊥
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.symm
abbrev UniformAsOrdinaryConvergence := @p108_l18

theorem p108_l02 : TendstoUniformly (fun n x => functions n x) target atTop ↔
    Tendsto (fun n => p107_l31 (functions n) target) atTop (𝓝 0) := by
  rw [p108_l18, tendsto_iff_dist_tendsto_zero]
  simp only [BoundedContinuousFunction.dist_eq_iSup, p107_l31]
abbrev UniformIffSupErrorsVanish := @p108_l02

theorem p108_l05_counterexample (target : BoundedMaps X Y) :
    Tendsto (fun _ : ℕ => dist target target) atTop (𝓝 0) ∧
    ¬ ∀ᶠ _ : ℕ in atTop, 0 < dist target target := by
  rw [dist_self]
  refine ⟨tendsto_const_nhds, fun eventuallyPositive => ?_⟩
  obtain ⟨_, positive⟩ := eventuallyPositive.exists
  exact lt_irrefl _ positive
abbrev ExactConvergenceAllowsZeroError := @p108_l05_counterexample

-- `0 ≤` instead of `0 <` because of Errata Copson-031.
theorem p108_l05_corrected (vanishes : Tendsto functions atTop (𝓝 target)) {ε : ℝ}
    (positive : 0 < ε) : ∀ᶠ n in atTop, 0 ≤ dist (functions n) target ∧
      dist (functions n) target < ε ∧ ∀ x, dist (functions n x) (target x) < ε := by
  letI : TopologicalSpace X := ⊥
  filter_upwards [Metric.tendsto_nhds.mp vanishes ε positive] with n small
  exact ⟨dist_nonneg, small, fun x =>
    (BoundedContinuousFunction.dist_coe_le_dist (f := functions n) (g := target) x).trans_lt small⟩
abbrev NonnegativeErrorControlsAllValues := @p108_l05_corrected

theorem p108_l12 (uniform : TendstoUniformly (fun n x => functions n x) target atTop)
    {ε : ℝ} (positive : 0 < ε) : ∀ᶠ n in atTop, dist (functions n) target ≤ ε / 2 := by
  filter_upwards [Metric.tendsto_nhds.mp (p108_l18.mp uniform) _ (half_pos positive)] with n near
  exact near.le
abbrev HalfToleranceUniformBound := @p108_l12

variable [MetricSpace X]

theorem p108_l24 (regular : ∀ n, Continuous (terms n)) (uniform : TendstoUniformly terms limit atTop) :
    Continuous limit := uniform.continuous (Eventually.of_forall regular).frequently
abbrev UniformLimitIsContinuous := @p108_l24

theorem p108_l27 (regular : ∀ n, Continuous (terms n)) (uniform : TendstoUniformly terms limit atTop)
    (a : X) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n in atTop, ∃ δ > 0, ∀ x ∈ ball a δ, dist (terms n x) (terms n a) < ε ∧
      dist (limit x) (limit a) < 3 * ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp uniform _ positive] with n near
  obtain ⟨δ, valid, control⟩ := Metric.continuousAt_iff.mp ((regular n).continuousAt (x := a)) ε positive
  refine ⟨δ, valid, fun x inside => ⟨control inside, ?_⟩⟩
  have middle := control (mem_ball.mp inside)
  linarith [dist_triangle4 (limit x) (terms n x) (terms n a) (limit a),
    near x, near a, dist_comm (terms n a) (limit a)]
abbrev ThreeErrorEstimateForContinuity := @p108_l27

abbrev p109_l07 (X : Type*) [MetricSpace X] := X → ℝ
abbrev RealFunction := p109_l07

theorem p109_l08 (a : X) : Continuous (dist · a) ∧ UniformContinuous (dist · a) :=
  ⟨continuous_id.dist continuous_const, uniformContinuous_id.dist uniformContinuous_const⟩
abbrev DistanceToPointContinuousUniformly := @p109_l08

theorem p109_l12 (x y a : X) : |dist x a - dist y a| ≤ dist x y :=
  abs_dist_sub_le x y a
abbrev DistanceToPointError := @p109_l12

theorem p109_l13 {A : Set X} (_inhabited : A.Nonempty) : UniformContinuous (infDist · A) :=
  uniformContinuous_infDist_pt A
abbrev DistanceToSetContinuousUniformly := @p109_l13

variable {A : Set X} {f g : X → ℝ}

theorem p109_l18_b (compact : IsCompact A) (regular : ContinuousOn f A) :
    UniformContinuousOn f A ∧ IsCompact (f '' A) ∧ IsClosed (f '' A) ∧
      Bornology.IsBounded (f '' A) := by
  have image := compact.image_of_continuousOn regular
  exact ⟨compact.uniformContinuousOn_of_continuous regular, image, image.isClosed, image.isBounded⟩
abbrev CompactRealImageAndUniformContinuity := @p109_l18_b

theorem p109_l18_counterexample :
    IsCompact (∅ : Set ℝ) ∧ ContinuousOn (id : ℝ → ℝ) ∅ ∧
      sSup (id '' (∅ : Set ℝ)) ∉ id '' (∅ : Set ℝ) ∧
      sInf (id '' (∅ : Set ℝ)) ∉ id '' (∅ : Set ℝ) := by simp
abbrev EmptyCompactSetMissesExtrema := p109_l18_counterexample

-- `inhabited` added because of Errata Copson-032.
theorem p109_l18_corrected (compact : IsCompact A) (inhabited : A.Nonempty)
    (regular : ContinuousOn f A) : UniformContinuousOn f A ∧ Bornology.IsBounded (f '' A) ∧
      sSup (f '' A) ∈ f '' A ∧ sInf (f '' A) ∈ f '' A := by
  have image := compact.image_of_continuousOn regular
  exact ⟨compact.uniformContinuousOn_of_continuous regular, image.isBounded,
    image.sSup_mem (inhabited.image f), image.sInf_mem (inhabited.image f)⟩
abbrev CompactRealExtrema := @p109_l18_corrected

theorem p109_l25 (connected : IsPreconnected A) (regular : ContinuousOn f A) :
    OrdConnected (f '' A) := (connected.image f regular).ordConnected
abbrev ConnectedRealImageIsInterval := @p109_l25

theorem p109_l30 (left : Continuous f) (right : Continuous g) :
    IsOpen {x | f x > g x} := isOpen_lt right left
abbrev StrictComparisonOpen := @p109_l30

theorem p109_l32 (left : Continuous f) (right : Continuous g) {a : X} (above : g a < f a) :
    ∃ b, IsOpen (f ⁻¹' Ioi b ∩ g ⁻¹' Iio b) ∧ a ∈ f ⁻¹' Ioi b ∩ g ⁻¹' Iio b ∧
      f ⁻¹' Ioi b ∩ g ⁻¹' Iio b ⊆ {x | f x > g x} := by
  obtain ⟨b, lower, upper⟩ := exists_between above
  refine ⟨b, (isOpen_Ioi.preimage left).inter (isOpen_Iio.preimage right), ⟨upper, lower⟩, ?_⟩
  intro x inside
  change g x < f x
  exact lt_trans (show g x < b from inside.2) (show b < f x from inside.1)
abbrev IntermediateLevelNeighborhood := @p109_l32

theorem p110_l09 (left : Continuous f) (right : Continuous g) :
    IsClosed {x | f x ≤ g x} := isClosed_le left right
abbrev WeakComparisonClosed := @p110_l09

theorem p110_l11 (left : Continuous f) (right : Continuous g) (dense : Dense A)
    (ordered : ∀ x ∈ A, f x ≤ g x) : f ≤ g :=
  fun x => closure_minimal (show A ⊆ {x | f x ≤ g x} from fun _ => ordered _)
    (p110_l09 left right) (dense x)
abbrev DenseComparisonExtends := @p110_l11

variable [CompactSpace X] {sequence : ℕ → X → ℝ}

theorem p110_l16 (regular : ∀ n, Continuous (sequence n))
    (ordered : Monotone sequence ∨ Antitone sequence)
    (continuous : Continuous f) (limits : p107_l06 sequence f) :
    TendstoUniformly sequence f atTop :=
  ordered.elim (fun increasing =>
    Monotone.tendstoUniformly_of_forall_tendsto regular increasing continuous limits)
    (fun decreasing => Antitone.tendstoUniformly_of_forall_tendsto regular decreasing continuous limits)
abbrev DiniUniformConvergence := @p110_l16

theorem p110_l20 (regular : ∀ n, Continuous (sequence n)) (increasing : Monotone sequence)
    (continuous : Continuous f) (limits : p107_l06 sequence f) (a : X) {ε : ℝ}
    (positive : 0 < ε) : ∃ n, 0 ≤ f a - sequence n a ∧ f a - sequence n a < ε ∧
      ∃ δ > 0, ∀ x ∈ ball a δ, ∀ m ≥ n,
      0 ≤ f x - sequence m x ∧ f x - sequence m x ≤ f x - sequence n x ∧
        f x - sequence n x < 3 * ε := by
  have below (x : X) (n : ℕ) : sequence n x ≤ f x :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (limits x)
      ((eventually_ge_atTop n).mono fun _ late => increasing late x)
  obtain ⟨n, near⟩ := (Metric.tendsto_nhds.mp (limits a) ε positive).exists
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (below a n))] at near
  have opened := isOpen_lt (continuous.sub (regular n)) (continuous_const (y := 3 * ε))
  obtain ⟨δ, valid, inside⟩ := Metric.isOpen_iff.mp opened a (show f a - sequence n a < 3 * ε by linarith)
  exact ⟨n, sub_nonneg.mpr (below a n), near, δ, valid, fun x member m late =>
    ⟨sub_nonneg.mpr (below x m), sub_le_sub_left (increasing late x) _, inside member⟩⟩
abbrev LocalDiniTail := @p110_l20

theorem p110_l28 [Nonempty X] (regular : ∀ n, Continuous (sequence n)) (increasing : Monotone sequence)
    (continuous : Continuous f) (limits : p107_l06 sequence f) {ε : ℝ} (positive : 0 < ε) :
    ∃ (centers : Finset X) (index : X → ℕ) (δ : X → ℝ) (last : X),
      last ∈ centers ∧ (∀ x ∈ centers, index x ≤ index last) ∧
      (univ ⊆ ⋃ x ∈ centers, ball x (δ x)) ∧
      ∀ n ≥ index last, ∀ x, 0 ≤ f x - sequence n x ∧ f x - sequence n x < 3 * ε := by
  choose index _ _ δ positiveRadius control using
    fun x => p110_l20 regular increasing continuous limits x positive
  have cover : univ ⊆ ⋃ x, ball x (δ x) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (positiveRadius x)⟩
  obtain ⟨centers, covered⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, hit⟩ := mem_iUnion.mp (covered (mem_univ x))
  obtain ⟨member, _⟩ := mem_iUnion.mp hit
  obtain ⟨last, chosen, greatest⟩ := centers.exists_max_image index ⟨a, member⟩
  refine ⟨centers, index, δ, last, chosen, greatest, covered, fun n late y => ?_⟩
  obtain ⟨center, hit⟩ := mem_iUnion.mp (covered (mem_univ y))
  obtain ⟨contains, inside⟩ := mem_iUnion.mp hit
  obtain ⟨nonnegative, bound, small⟩ := control center y inside n ((greatest _ contains).trans late)
  exact ⟨nonnegative, bound.trans_lt small⟩
abbrev DiniFiniteCoverAndMaximum := @p110_l28

end Copson.MetricSpaces.Chapter07
