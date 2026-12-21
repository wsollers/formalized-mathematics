import Vasudeva.MetricSpaces.Chapter03.Homeomorphisms
import Vasudeva.MetricSpaces.Chapter01.Estimates
import Vasudeva.MetricSpaces.Chapter01.Weighted
import Mathlib.Topology.Sequences

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Chapter01
open scoped ENNReal
variable {X : Type*} {d e : X → X → ℝ}

-- 127:30-39 Equality of convergences with the specified limit.
def definition_3_5_4 (d e : X → X → ℝ) := ∀ u x, Approaches d u x ↔ Approaches e u x
abbrev EquivalentMetrics {X : Type*} := @definition_3_5_4 X

def metricTopology (laws : IsMetric d) : TopologicalSpace X :=
  letI := laws.space
  inferInstance

lemma identityContinuous (first : IsMetric d) (second : IsMetric e) :
    @Continuous X X (metricTopology first) (metricTopology second) id ↔
    ∀ u x, Approaches d u x → Approaches e u x := by
  letI := first.space
  have sequential : @SequentialSpace X (metricTopology first) := inferInstance
  have criterion := @continuous_iff_seqContinuous X X (metricTopology first)
    (metricTopology second) sequential id
  rw [criterion]
  have bridge (m : X → X → ℝ) (laws : IsMetric m) (u : ℕ → X) (x : X) :
      Approaches m u x ↔ Tendsto u atTop (@nhds X (metricTopology laws) x) :=
    @approaches_dist _ laws.space u x
  exact ⟨fun preserves u x limit => (bridge e second u x).mpr
    (preserves ((bridge d first u x).mp limit)), fun preserves u x limit =>
      (bridge e second u x).mp (preserves u x ((bridge d first u x).mpr limit))⟩

-- 127:40-45 The two identity maps are continuous exactly when the topologies agree.
theorem remark_3_5_5 (first : IsMetric d) (second : IsMetric e) :
    (EquivalentMetrics d e ↔ @Continuous X X (metricTopology first) (metricTopology second) id ∧
      @Continuous X X (metricTopology second) (metricTopology first) id) ∧
    (EquivalentMetrics d e ↔ metricTopology first = metricTopology second) := by
  have criterion : EquivalentMetrics d e ↔
      @Continuous X X (metricTopology first) (metricTopology second) id ∧
      @Continuous X X (metricTopology second) (metricTopology first) id := by
    rw [identityContinuous, identityContinuous]
    exact ⟨fun same => ⟨fun u x => (same u x).mp, fun u x => (same u x).mpr⟩,
      fun both u x => ⟨both.1 u x, both.2 u x⟩⟩
  refine ⟨criterion, criterion.trans ?_⟩
  simp only [continuous_def, preimage_id]
  exact ⟨fun both => TopologicalSpace.ext fun s => ⟨both.2 s, both.1 s⟩,
    fun equal => by rw [equal]; simp⟩
abbrev EquivalentTopologyCriterion := @remark_3_5_5

lemma compareLimits {K : ℝ} (positive : 0 < K) (upper : ∀ x y, d x y ≤ K * e x y)
    {u : ℕ → X} {x : X} (limit : Approaches e u x) : Approaches d u x := by
  intro ε tolerance
  obtain ⟨N, tail⟩ := limit (ε/K) (by positivity)
  exact ⟨N, fun n late => (upper _ _).trans_lt ((lt_div_iff₀' positive).mp (tail n late))⟩

-- 128:2-13 A common two-sided comparison constant suffices.
theorem theorem_3_5_6 (first : IsMetric d) (second : IsMetric e) {K : ℝ}
    (bounds : ∀ x y, 1/K * e x y ≤ d x y ∧ d x y ≤ K * e x y) :
    EquivalentMetrics d e := by
  by_cases positive : 0 < K
  · have lower (x y : X) : e x y ≤ K * d x y := by
      rw [← div_le_iff₀' positive, div_eq_inv_mul]
      simpa [one_div] using (bounds x y).1
    exact fun _ _ => ⟨compareLimits positive lower, compareLimits positive fun x y => (bounds x y).2⟩
  have same : d = e := by
    funext x y
    have zero := le_antisymm ((bounds x y).2.trans
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp positive) (second.nonneg x y))) (first.nonneg x y)
    exact zero.trans ((second.zero x y).mpr ((first.zero x y).mp zero)).symm
  subst e
  exact fun _ _ => Iff.rfl
abbrev ComparisonImpliesEquivalence := @theorem_3_5_6

def tupleDistance (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (x y : Fin n → ℝ) :=
  dist (WithLp.toLp p x : Tuple p n) (WithLp.toLp p y)

-- 128:15-50 The finite power metrics, including one, two and infinity, share all limits.
theorem example_3_5_7_i (n : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    EquivalentMetrics (tupleDistance (n := n) p) (tupleDistance q) := by
  intro u x
  have test (s : ℝ≥0∞) [Fact (1 ≤ s)] : Approaches (tupleDistance s) u x ↔
      ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) :=
    approaches_dist.trans (example_1_3_3_ii (fun k => WithLp.toLp s (u k)) (WithLp.toLp s x))
  exact (test p).trans (test q).symm
abbrev FinitePowerEquivalence := example_3_5_7_i

-- 128:29-50 Compare Euclidean length, sum of moduli and dimension times the maximum.
theorem p128_l29 {n : ℕ} (x : Fin n → ℝ) :
    let length := Real.sqrt (∑ i, x i ^ 2)
    let total := ∑ i, |x i|
    length ≤ total ∧ total ≤ n * ‖x‖ ∧ n * ‖x‖ ≤ n * length := by
  have bound : Real.sqrt (∑ i, x i ^ 2) ≥ 0 := Real.sqrt_nonneg _
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, ?_, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
      (fun _ _ => abs_nonneg _)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => norm_le_pi_norm x i)
  · apply (pi_norm_le_iff_of_nonneg bound).mpr
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
abbrev FiniteNormChain := @p128_l29

-- 128:51-129:3 The bounded compression preserves and reflects convergence.
theorem example_3_5_7_ii (X : Type*) [MetricSpace X] :
    EquivalentMetrics (dist : X → X → ℝ) (fun x y => compress (dist x y)) := by
  intro u x
  constructor
  · intro limit ε positive
    obtain ⟨N, tail⟩ := limit ε positive
    exact ⟨N, fun n late => lt_of_le_of_lt
      (div_le_self dist_nonneg (le_add_of_nonneg_right dist_nonneg)) (tail n late)⟩
  intro limit ε positive
  obtain ⟨N, tail⟩ := limit (compress ε) (by unfold compress; positivity)
  exact ⟨N, fun n late => lt_of_not_ge fun far =>
    (proposition_1_1_1.monotoneOn positive.le dist_nonneg far).not_gt (tail n late)⟩
abbrev CompressedEquivalence := example_3_5_7_ii

def powers (n : ℕ) : UnitCurve := ⟨fun t => t.val^(n+1), by fun_prop⟩

-- 129:4-27 Powers have vanishing area but constant unit uniform error.
theorem example_3_5_7_iii :
    (∀ n, areaDistance zero_le_one (powers n) 0 = 1 / ((n+1 : ℝ)+1) ∧ dist (powers n) 0 = 1) ∧
    ¬EquivalentMetrics (dist : UnitCurve → UnitCurve → ℝ) (areaDistance zero_le_one) := by
  have formula (n : ℕ) : areaDistance zero_le_one (powers n) 0 = 1 / ((n+1 : ℝ)+1) ∧
      dist (powers n) 0 = 1 := by
    constructor
    · unfold areaDistance area
      trans ∫ t in (0 : ℝ)..1, t^(n+1)
      · apply intervalIntegral.integral_congr
        intro t member
        rw [uIcc_of_le zero_le_one] at member
        simp [extension, projIcc_of_mem zero_le_one member, powers, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg member.1 (n+1))]
      · simp [integral_pow, Nat.cast_add]
    · apply le_antisymm ((ContinuousMap.dist_le zero_le_one).mpr ?_)
      · simpa [powers, Real.dist_eq] using ContinuousMap.dist_apply_le_dist
          (f := powers n) (g := 0) (⟨1, by simp⟩ : UnitSegment)
      intro t
      simpa [powers, Real.dist_eq, abs_of_nonneg (pow_nonneg t.property.1 (n+1))] using
        pow_le_one₀ t.property.1 t.property.2 (n+1)
  refine ⟨formula, fun same => ?_⟩
  have tends : Tendsto (fun n => 1 / ((n+1 : ℝ)+1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have areaLimit : Approaches (areaDistance zero_le_one) powers 0 := by
    intro ε positive
    obtain ⟨N, tail⟩ := eventually_atTop.mp (tends.eventually (gt_mem_nhds positive))
    exact ⟨N, fun n late => (formula n).1.trans_lt (tail n late)⟩
  obtain ⟨N, tail⟩ := (same powers 0).mpr areaLimit 1 one_pos
  exact (formula N).2.not_lt (tail N le_rfl)
abbrev PowerAreaCounterexample := example_3_5_7_iii

-- 129:28-34 Uniform convergence implies convergence in area.
theorem p129_l28 (u : ℕ → UnitCurve) (f : UnitCurve) (limit : Approaches dist u f) :
    Approaches (areaDistance zero_le_one) u f := by
  intro ε positive
  obtain ⟨N, tail⟩ := limit ε positive
  refine ⟨N, fun n late => lt_of_le_of_lt ?_ (tail n late)⟩
  unfold areaDistance area
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist (u n) f)
    (fun s _ => ?_)).trans (by simp)
  rw [norm_norm, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist _
abbrev UniformImpliesArea := p129_l28

def weightedSequences (x y : PowerSpace ℝ ∞) := seriesDistance (fun k => x k) (fun k => y k)

-- 129:35-56 Moving unit vectors distinguish the uniform and weighted sequence metrics.
theorem example_3_5_7_iv :
    let moving := fun n => (lp.single ∞ n (1 : ℝ) : PowerSpace ℝ ∞)
    (∀ n, dist (moving n) 0 = 1 ∧ weightedSequences (moving n) 0 = geometric n / 2) ∧
    ¬EquivalentMetrics dist weightedSequences := by
  intro moving
  have data := p048_l60 (0 : PowerSpace ℝ ∞)
  simp only [zero_add] at data
  refine ⟨fun n => ⟨data.2.1 n, ?_⟩, fun same =>
    data.2.2 (approaches_dist.mp ((same moving 0).mpr
      ((example_1_3_3_v _ _).mpr data.1)))⟩
  unfold weightedSequences seriesDistance weighted moving
  rw [tsum_eq_single n]
  · simp [compress, lp.single_apply, Real.dist_eq]; ring
  · intro k different
    simp [lp.single_apply_ne ∞ n _ different, compress]
abbrev MovingVectorMetricGap := example_3_5_7_iv

-- 129:57-130:24 On finite complex points chordal and Euclidean convergence agree.
theorem example_3_5_7_v : EquivalentMetrics (dist : ℂ → ℂ → ℝ)
    (fun z w => chord (some z) (some w)) := by
  intro u z
  constructor
  · intro limit
    exact approaches_dist.mpr ((example_3_1_13_iv.1.tendsto z).comp (approaches_dist.mp limit))
  intro limit
  have bounded : BddAbove (range fun n => ‖u n‖) := by
    by_contra unbounded
    have tends : Tendsto (stereo ∘ some ∘ u) atTop (𝓝 (stereo (some z))) :=
      approaches_dist.mp limit
    have cauchy : CauchyIn chord (some ∘ u) := Metric.cauchySeq_iff.mp tends.cauchySeq
    exact (show some z ≠ none by simp)
      (p045_l18 example_1_2_2_xiii limit (p060_l65 u cauchy unbounded))
  obtain ⟨B, upper⟩ := bounded
  let M := max B ‖z‖ + 1
  intro ε positive
  obtain ⟨N, tail⟩ := limit (2*ε/(1+M^2)) (by positivity)
  refine ⟨N, fun n late => ?_⟩
  rw [dist_eq_norm]
  have bound := (p060_l92 (z := u n) (w := z) (M := M)
    ((upper (mem_range_self n)).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
    ((le_max_right _ _).trans_lt (lt_add_one _)) (tail n late)).1
  convert bound using 1
  field_simp
  <;> ring
abbrev FiniteChartEquivalence := example_3_5_7_v

end Vasudeva.MetricSpaces.Chapter03
