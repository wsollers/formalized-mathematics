import Hunter.AnIntroductionToRealAnalysis.Chapter07.Norms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set Filter Topology Metric
open scoped ENNReal

theorem definition_7_18 {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    ball x r = {y | dist x y < r} := by
  ext y
  rw [mem_ball, dist_comm, mem_setOf_eq]

abbrev OpenMetricBall := @definition_7_18

theorem example_7_19 (x r : ℝ) :
    ball x r = {y | |x - y| < r} ∧ ball x r = Ioo (x - r) (x + r) :=
  ⟨definition_7_18 x r, Real.ball_eq_Ioo _ _⟩

abbrev RealBallInterval := example_7_19

theorem example_7_20 (a : E 2) (b : V 1 2) (c : V ∞ 2) {r : ℝ} (hr : 0 < r) :
    ball a r = {x | (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 < r ^ 2} ∧
    diam (ball a r) = 2 * r ∧
    ball b r = {x | |x 0 - b 0| + |x 1 - b 1| < r} ∧ diam (ball b r) = 2 * r ∧
    ball c r = {x | ∀ i, x i ∈ Ioo (c i - r) (c i + r)} ∧
    ∀ i, (c i + r) - (c i - r) = 2 * r := by
  refine ⟨?_, Metric.diam_ball_eq _ hr.le, ?_, Metric.diam_ball_eq _ hr.le,
    ?_, fun _ => by ring⟩
  · ext x
    rw [mem_ball, example_7_4, Real.sqrt_lt' hr, mem_setOf_eq]
  · ext x
    rw [mem_ball, example_7_6, mem_setOf_eq]
  · ext x
    simp only [mem_ball, example_7_7, max_lt_iff, mem_setOf_eq, ← Real.ball_eq_Ioo,
      Real.dist_eq]
    constructor
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h 0, h 1⟩

abbrev DiscDiamondAndSquare := @example_7_20

theorem p101_l19 :
    frontier (ball (0 : V 1 2) 1) = {x | |x 0| + |x 1| = 1} ∧
    frontier (ball (0 : E 2) 1) = {x | x 0 ^ 2 + x 1 ^ 2 = 1} ∧
    frontier (ball (0 : V ∞ 2) 1) = {x | max |x 0| |x 1| = 1} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right, (example_7_14 x 0 0).1,
      mem_setOf_eq]
  · ext x
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right, (example_7_14 0 x 0).2.1,
      Real.sqrt_eq_iff_eq_sq (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) zero_le_one,
      one_pow, mem_setOf_eq]
  · ext x
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right, (example_7_14 0 0 x).2.2.1,
      mem_setOf_eq]

abbrev UnitFrontiers := p101_l19

variable {n : ℕ}

def coords (p : ℝ≥0∞) (x : Fin n → ℝ) : V p n := WithLp.toLp p x

theorem p101_l36 (x : Fin n → ℝ) :
    ‖coords ∞ x‖ ≤ ‖coords 2 x‖ ∧ ‖coords 2 x‖ ≤ ‖coords 1 x‖ ∧
    ‖coords 1 x‖ ≤ n * ‖coords ∞ x‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coords, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => PiLp.norm_apply_le (coords 2 x) i
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_eq_of_L1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  · rw [PiLp.norm_eq_of_L1]
    calc
      _ ≤ ∑ _i : Fin n, ‖coords ∞ x‖ :=
        Finset.sum_le_sum fun i _ => PiLp.norm_apply_le (coords ∞ x) i
      _ = _ := by simp [nsmul_eq_mul]

abbrev ThreeLengthBounds := @p101_l36

def coordBall (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin n → ℝ) (r : ℝ) :=
  coords p ⁻¹' ball (coords p x) r

lemma mem_coordBall {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ coordBall p x r ↔ ‖coords p (y - x)‖ < r := by
  simp only [coordBall, mem_preimage, mem_ball, dist_eq_norm, coords, WithLp.toLp_sub]

theorem p101_l38 (x : Fin n → ℝ) (r : ℝ) :
    coordBall 1 x r ⊆ coordBall 2 x r ∧ coordBall 2 x r ⊆ coordBall ∞ x r := by
  constructor
  · intro y hy
    exact mem_coordBall.mpr ((p101_l36 (y - x)).2.1.trans_lt (mem_coordBall.mp hy))
  · intro y hy
    exact mem_coordBall.mpr ((p101_l36 (y - x)).1.trans_lt (mem_coordBall.mp hy))

abbrev NestedCoordinateBalls := @p101_l38

theorem p101_l39_counterexample :
    ¬ coordBall ∞ (0 : Fin 3 → ℝ) 1 ⊆ coordBall 1 0 2 := by
  let y : Fin 3 → ℝ := fun _ => 3 / 4
  have hy : y ∈ coordBall ∞ 0 1 := by
    rw [mem_coordBall, sub_zero, coords, PiLp.norm_toLp]
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    norm_num [y]
  intro h
  have h' := mem_coordBall.mp (h hy)
  norm_num [sub_zero, PiLp.norm_eq_of_L1, coords, PiLp.toLp_apply, y, Finset.sum_const,
    nsmul_eq_mul] at h'

abbrev ThreeCoordinatesExceedTwo := p101_l39_counterexample

theorem p101_l39_corrected (x : Fin 2 → ℝ) :
    coordBall ∞ x 1 ⊆ coordBall 1 x 2 := by
  intro y hy
  have h := (p101_l36 (y - x)).2.2
  have h' := mem_coordBall.mp hy
  apply mem_coordBall.mpr
  norm_num at h
  linarith

abbrev SquareWithinDoubledDiamond := p101_l39_corrected

def remeasure (p q : ℝ≥0∞) (n : ℕ) : V p n ≃ₜ V q n :=
  (PiLp.homeomorph p (fun _ : Fin n => ℝ)).trans
    (PiLp.homeomorph q (fun _ : Fin n => ℝ)).symm

theorem p101_l40 (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, coordBall p x s ⊆ coordBall q x r := by
  have h := (remeasure p q n).continuous.continuousAt (x := coords p x)
  obtain ⟨s, hs, hsub⟩ := Metric.continuousAt_iff.mp h r hr
  exact ⟨s, hs, fun y hy => hsub (x := coords p y) hy⟩

abbrev ComparableNeighborhoodBases := @p101_l40

theorem p102_l03 (p q : ℝ≥0∞) (x : V p n) (S : Set (V q n)) :
    (IsOpen (remeasure p q n ⁻¹' S) ↔ IsOpen S) ∧
    (remeasure p q n ⁻¹' S ∈ 𝓝 x ↔ S ∈ 𝓝 (remeasure p q n x)) := by
  refine ⟨(remeasure p q n).isOpen_preimage, ?_⟩
  rw [← (remeasure p q n).map_nhds_eq, Filter.mem_map]

abbrev CommonOpenSetsAndNeighborhoods := @p102_l03

theorem p102_l06 {p q : ℝ≥0∞} {I Y : Type*} [TopologicalSpace Y] (l : Filter I)
    (u : I → V p n) (x : V p n) (f : V q n → Y) (g : Y → V p n) :
    (Tendsto (remeasure p q n ∘ u) l (𝓝 (remeasure p q n x)) ↔ Tendsto u l (𝓝 x)) ∧
    (Continuous (f ∘ remeasure p q n) ↔ Continuous f) ∧
    (Continuous (remeasure p q n ∘ g) ↔ Continuous g) := by
  let e := remeasure p q n
  refine ⟨?_, e.comp_continuous_iff', e.comp_continuous_iff⟩
  constructor
  · intro h
    have t := (e.symm.continuous.tendsto (e x)).comp h
    simpa [e, Function.comp_def] using t
  · exact fun h => (e.continuous.tendsto _).comp h

abbrev CommonLimitsAndContinuousMaps := @p102_l06

theorem example_7_21 {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) {r : ℝ} (hr : 0 < r) :
    ball f r = {g | ∀ x, |g x - f x| < r} :=
  Set.ext fun g => mem_ball.trans ((example_7_9 g f).2.2.2.2 r hr)

abbrev FunctionBall := @example_7_21

def discreteBall {X : Type*} (x : X) (r : ℝ) := {y | discrete y x < r}

theorem example_7_22_counterexample :
    discreteBall false 0 ≠ {false} ∧ discreteBall false 1 ≠ univ := by
  constructor
  · intro h
    have hm : false ∈ discreteBall false 0 := by rw [h]; exact mem_singleton _
    simp [discreteBall, discrete] at hm
  · intro h
    have hm : true ∈ discreteBall false 1 := by rw [h]; exact mem_univ _
    simp [discreteBall, discrete] at hm

abbrev DiscreteEndpointObstructions := example_7_22_counterexample

theorem example_7_22_corrected {X : Type*} (x : X) (r : ℝ) :
    (r ≤ 0 → discreteBall x r = ∅) ∧
    (0 < r → r ≤ 1 → discreteBall x r = {x}) ∧
    (1 < r → discreteBall x r = univ) := by
  classical
  refine ⟨fun hr => ?_, fun hr hr' => ?_, fun hr => ?_⟩
  · ext y
    exact iff_of_false (fun h => (not_lt_of_ge (hr.trans ((example_7_2 X).1 y x).1)) h)
      (notMem_empty y)
  · ext y
    by_cases h : y = x <;> simp [discreteBall, discrete, h, hr, not_lt.mpr hr']
  · ext y
    by_cases h : y = x <;> simp [discreteBall, discrete, h, hr, zero_lt_one.trans hr]

abbrev ExactDiscreteBallCases := @example_7_22_corrected

end Hunter.AnIntroductionToRealAnalysis.Chapter07
