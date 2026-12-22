import Vasudeva.MetricSpaces.Chapter01.Cauchy
import Vasudeva.MetricSpaces.Chapter01.MetricExercises
import Mathlib.Topology.ContinuousMap.Bounded.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology
open scoped BoundedContinuousFunction
variable {X : Type*}

-- Here u is read at the printed indices. Its unused value at zero is arbitrary.
theorem exercise_1_6_13 [MetricSpace X] (u : ℕ → X) {evenLimit oddLimit thirdLimit : X}
    (even : Tendsto (fun n => u (2*(n+1))) atTop (𝓝 evenLimit))
    (odd : Tendsto (fun n => u (2*(n+1)+1)) atTop (𝓝 oddLimit))
    (third : Tendsto (fun n => u (3*(n+1))) atTop (𝓝 thirdLimit)) :
    Tendsto u atTop (𝓝 thirdLimit) := by
  have grows (f : ℕ → ℕ) (large : ∀ n, n ≤ f n) : Tendsto f atTop atTop :=
    tendsto_atTop_mono large tendsto_id
  have evens : evenLimit = thirdLimit := by
    have one := even.comp (grows (fun n => 3*n+2) (by intro; omega))
    have two := third.comp (grows (fun n => 2*n+1) (by intro; omega))
    simp only [Function.comp_def] at one two
    simp_rw [show ∀ n : ℕ, 2*(3*n+2+1) = 3*(2*n+1+1) by intro; omega] at one
    exact tendsto_nhds_unique one two
  have odds : oddLimit = thirdLimit := by
    have one := odd.comp (grows (fun n => 3*n) (by intro; omega))
    have two := third.comp (grows (fun n => 2*n) (by intro; omega))
    simp only [Function.comp_def] at one two
    simp_rw [show ∀ n : ℕ, 2*(3*n+1)+1 = 3*(2*n+1) by intro; omega] at one
    exact tendsto_nhds_unique one two
  subst evenLimit oddLimit
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨M, left⟩ := Metric.tendsto_atTop.mp even ε positive
  obtain ⟨N, right⟩ := Metric.tendsto_atTop.mp odd ε positive
  refine ⟨2*(M+N+1), fun n large => ?_⟩
  by_cases parity : n % 2 = 0
  · have estimate := left (n/2-1) (by omega)
    rwa [show 2*(n/2-1+1) = n by omega] at estimate
  · have estimate := right (n/2-1) (by omega)
    rwa [show 2*(n/2-1+1)+1 = n by omega] at estimate
abbrev IntersectingProgressionLimits := @exercise_1_6_13

theorem exercise_1_6_14 (a b : ℝ) (u : ℕ → ℝ) (first : u 0 = a) (second : u 1 = b)
    (step : ∀ n, u (n+2) = (u (n+1) + u n) / 2) :
    (∀ n, dist (u n) (u (n+1)) = |b-a| * (1/2 : ℝ)^n) ∧ CauchySeq u := by
  have gaps (n : ℕ) : dist (u n) (u (n+1)) = |b-a| * (1/2 : ℝ)^n := by
    induction n with
    | zero => simp [Real.dist_eq, first, second, abs_sub_comm]
    | succ n previous =>
      rw [Real.dist_eq] at previous
      rw [Real.dist_eq, step, show u (n+1) - (u (n+1) + u n) / 2 =
        -(u n - u (n+1))/2 by ring, abs_div, abs_neg, previous, abs_of_pos
          (by norm_num : (0 : ℝ) < 2), pow_succ]
      ring
  exact ⟨gaps, cauchySeq_of_le_geometric (1/2) |b-a| (by norm_num) fun n => (gaps n).le⟩
abbrev AveragingRecurrenceCauchy := exercise_1_6_14

theorem p070_l01 (a b : ℝ) (u : ℕ → ℝ) (first : u 0 = a) (second : u 1 = b)
    (step : ∀ n, u (n+2) = (u (n+1) + u n) / 2) {n m : ℕ} (order : m ≤ n) :
    dist (u n) (u m) ≤ 2 * |b-a| * (1/2 : ℝ)^m := by
  have gaps := (exercise_1_6_14 a b u first second step).1
  have stronger : dist (u n) (u m) + 2 * |b-a| * (1/2 : ℝ)^n ≤
      2 * |b-a| * (1/2 : ℝ)^m := by
    induction order with
    | refl => simp
    | @step j _ previous =>
      rw [pow_succ]
      linarith [dist_triangle (u (j+1)) (u j) (u m), dist_comm (u (j+1)) (u j), gaps j]
  exact le_trans (le_add_of_nonneg_right (by positivity)) stronger
abbrev RecurrenceTailBound := p070_l01

theorem exercise_1_6_16 (X : Type*) [MetricSpace X] [Nonempty X] :
    CompleteSpace (X →ᵇ ℝ) ∧ ∀ f g : X →ᵇ ℝ, dist f g = ⨆ x, |f x - g x| := by
  refine ⟨inferInstance, fun f g => ?_⟩
  simp only [BoundedContinuousFunction.dist_eq_iSup, Real.dist_eq]
abbrev CompleteBoundedContinuousMaps := @exercise_1_6_16

open Classical in
def starDistance (z w : ℂ) := if z = w then (0 : ℝ) else ‖z‖ + ‖w‖

theorem exercise_1_6_17_metric : definition_1_2_1 starDistance := by
  classical
  apply (exercise_1_6_4 starDistance ?_ ?_ ?_).mpr
  · intro x y z first second ends
    simp only [starDistance, if_neg first, if_neg second, if_neg ends]
    linarith [norm_nonneg y]
  · intro x y; unfold starDistance; split <;> positivity
  · intro x y
    by_cases same : x = y
    · simp [same, starDistance]
    simp only [starDistance, if_neg same, add_eq_zero_iff_of_nonneg
      (norm_nonneg x) (norm_nonneg y), norm_eq_zero]
    grind
  · intro x y; simp [starDistance, eq_comm, add_comm]
abbrev ComplexStarMetric := exercise_1_6_17_metric

theorem p070_l77 (z : ℂ) : starDistance z 0 = ‖z‖ := by
  by_cases atZero : z = 0 <;> simp [starDistance, atZero]
abbrev StarRadius := p070_l77

theorem exercise_1_6_17_complete : CompleteFor starDistance := by
  classical
  intro u cauchy
  by_cases stable : ∃ N, ∀ n ≥ N, u n = u N
  · obtain ⟨N, constant⟩ := stable
    exact ⟨u N, fun ε positive => ⟨N, fun n large => by
      rw [constant n large, (exercise_1_6_17_metric.zero _ _).mpr rfl]
      exact positive⟩⟩
  push_neg at stable
  refine ⟨0, fun ε positive => ?_⟩
  obtain ⟨N, near⟩ := cauchy ε positive
  refine ⟨N, fun n large => ?_⟩
  obtain ⟨m, later, different⟩ := stable n
  have small := near m (large.trans later) n large
  rw [starDistance, if_neg different] at small
  rw [p070_l77]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt small
abbrev CompleteComplexStar := exercise_1_6_17_complete

theorem p070_l79 {u : ℕ → ℂ} (cauchy : CauchyIn starDistance u)
    (unstable : ¬∃ N, ∀ n ≥ N, u n = u N) :
    ∃ index : ℕ → ℕ, StrictMono index ∧ Function.Injective (u ∘ index) ∧
      Approaches starDistance (u ∘ index) 0 := by
  push_neg at unstable
  have tends : Approaches starDistance u 0 := by
    intro ε positive
    obtain ⟨N, tail⟩ := cauchy ε positive
    refine ⟨N, fun n large => ?_⟩
    obtain ⟨m, later, ne⟩ := unstable n
    have small := tail m (large.trans later) n large
    rw [starDistance, if_neg ne] at small
    rw [p070_l77]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt small
  have nonzero (N : ℕ) : ∃ n ≥ N, u n ≠ 0 := by
    by_cases atZero : u N = 0
    · obtain ⟨n, large, different⟩ := unstable N
      exact ⟨n, large, by rwa [atZero] at different⟩
    exact ⟨N, le_rfl, atZero⟩
  let active := {n : ℕ // u n ≠ 0}
  have smaller (n : active) : ∃ m : active, n.val < m.val ∧ ‖u m.val‖ < ‖u n.val‖ := by
    obtain ⟨N, bound⟩ := tends _ (norm_pos_iff.mpr n.property)
    obtain ⟨m, large, ne⟩ := nonzero (max N (n.val + 1))
    exact ⟨⟨m, ne⟩, by dsimp; omega,
      by simpa only [p070_l77] using bound m ((le_max_left _ _).trans large)⟩
  choose nextIndex nextSpec using smaller
  obtain ⟨start, _, ne⟩ := nonzero 0
  let path : ℕ → active := fun k => Nat.rec (motive := fun _ => active)
    ⟨start, ne⟩ (fun _ => nextIndex) k
  let index := fun k => (path k).val
  have increasing : StrictMono index := strictMono_nat_of_lt_succ fun k => (nextSpec (path k)).1
  have decreasing : StrictAnti (fun k => ‖u (index k)‖) :=
    strictAnti_nat_of_succ_lt fun k => (nextSpec (path k)).2
  refine ⟨index, increasing, fun i j equal => decreasing.injective (congrArg norm equal), ?_⟩
  intro ε positive
  obtain ⟨N, bound⟩ := tends ε positive
  exact ⟨N, fun n large => bound _ (large.trans (increasing.id_le n))⟩
abbrev DistinctStarSubsequence := @p070_l79

end Vasudeva.MetricSpaces.Chapter01
