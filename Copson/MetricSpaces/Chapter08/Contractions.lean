import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Function Metric Set Topology
open scoped NNReal
namespace Copson.MetricSpaces.Chapter08

variable {X : Type*} [MetricSpace X] {f : X → X} {s : Set X} {a x y : X} {k δ : ℝ}

def p118_l21 (k : ℝ) (s : Set X) (f : X → X) :=
  0 < k ∧ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ k * dist x y
abbrev LipschitzCondition := @p118_l21

theorem p118_l23 (control : LipschitzCondition k s f) : ContinuousOn f s :=
  (LipschitzOnWith.of_dist_le' control.2).continuousOn
abbrev LipschitzImpliesContinuous := @p118_l23

def p118_l18 (k : ℝ) (s : Set X) (f : X → X) := LipschitzCondition k s f ∧ k < 1
abbrev ContractionOn := @p118_l18

theorem p118_l19 (contracts : ContractionOn k s f) (left : x ∈ s) (right : y ∈ s)
    (different : x ≠ y) : dist (f x) (f y) < dist x y :=
  (contracts.1.2 x left y right).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr different) contracts.2)
abbrev ShortensDistinctPairs := @p118_l19

theorem p120_l02 (bound : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ k * dist x y)
    (small : k < 1) (left : x ∈ s) (right : y ∈ s)
    (fixedLeft : f x = x) (fixedRight : f y = y) : x = y := by
  by_contra different
  have short := (bound x left y right).trans_lt
    (mul_lt_of_lt_one_left (dist_pos.mpr different) small)
  rw [fixedLeft, fixedRight] at short
  exact (lt_irrefl _ short)
abbrev LocalFixedPointUnique := @p120_l02

lemma completeInvariant (complete : IsComplete s) (invariant : MapsTo f s s) (start : a ∈ s)
    (nonneg : 0 ≤ k) (small : k < 1)
    (bound : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ k * dist x y) :
    ∃ z ∈ s, f z = z ∧ Tendsto (fun n => f^[n] a) atTop (𝓝 z) := by
  have restricted : ContractingWith ⟨k, nonneg⟩ (invariant.restrict f s s) :=
    ⟨small, LipschitzWith.of_dist_le_mul fun x y => bound x x.property y y.property⟩
  obtain ⟨z, member, fixed, converges, _⟩ :=
    ContractingWith.exists_fixedPoint' complete invariant restricted start (edist_ne_top _ _)
  exact ⟨z, member, fixed, converges⟩

lemma globalFixed [CompleteSpace X] [Nonempty X] (nonneg : 0 ≤ k) (small : k < 1)
    (bound : ∀ x y, dist (f x) (f y) ≤ k * dist x y) : ∃! z, f z = z := by
  have contracts : ContractingWith ⟨k, nonneg⟩ f := ⟨small, LipschitzWith.of_dist_le_mul bound⟩
  exact ⟨_, contracts.fixedPoint_isFixedPt, fun _ fixed => contracts.fixedPoint_unique fixed⟩

theorem p118_l03 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f)
    (member : y ∈ s) (fixed : f y = y) (n : ℕ) :
    dist (f^[n+1] a) y ≤ k * dist (f^[n] a) y := by
  have estimate := contracts.1.2 _ (invariant.iterate n start) _ member
  rw [iterate_succ_apply']
  rwa [fixed] at estimate
abbrev StepTowardsFixedPoint := @p118_l03

lemma iterateBound (invariant : MapsTo f s s) (left : x ∈ s) (right : y ∈ s)
    (nonneg : 0 ≤ k) (control : ∀ u ∈ s, ∀ v ∈ s, dist (f u) (f v) ≤ k * dist u v)
    (n : ℕ) : dist (f^[n] x) (f^[n] y) ≤ k^n * dist x y := by
  induction n with
  | zero => simp
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (control _ (invariant.iterate n left) _ (invariant.iterate n right)).trans
      (mul_le_mul_of_nonneg_left previous nonneg)

theorem p118_l04 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f)
    (member : y ∈ s) (fixed : IsFixedPt f y) (n : ℕ) :
    dist (f^[n] a) y ≤ k^n * dist a y := by
  have estimate := iterateBound invariant start member contracts.1.1.le contracts.1.2 n
  rwa [show f^[n] y = y from fixed.iterate n] at estimate
abbrev GeometricFixedPointError := @p118_l04

theorem p118_l05 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f)
    (member : y ∈ s) (fixed : IsFixedPt f y) :
    Tendsto (fun n => f^[n] a) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (p118_l04 invariant start contracts member fixed)
    (by
      have decay := tendsto_pow_atTop_nhds_zero_of_lt_one contracts.1.1.le contracts.2
      simpa using decay.mul_const (dist a y))
abbrev IterationConvergesToFixedPoint := @p118_l05

theorem p118_l07 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f)
    (n : ℕ) : dist (f^[n] a) (f^[n+1] a) ≤ dist a (f a) * k^n := by
  rw [iterate_succ_apply, mul_comm]
  exact iterateBound invariant start (invariant start) contracts.1.1.le contracts.1.2 n
abbrev SuccessiveStepBound := @p118_l07

theorem p118_l09 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f)
    {n m : ℕ} (ordered : n ≤ m) :
    dist (f^[n] a) (f^[m] a) ≤ ∑ i ∈ Finset.Ico n m, dist a (f a) * k^i := by
  refine (dist_le_Ico_sum_dist (fun j => f^[j] a) ordered).trans ?_
  exact Finset.sum_le_sum fun i _ => p118_l07 invariant start contracts i
abbrev FiniteTailEstimate := @p118_l09

theorem p118_l11_counterexample :
    ContractionOn (1/2) univ (fun _ : ℝ => 0) ∧
    ¬ dist (0 : ℝ) 0 < (1/2)^1 / (1-1/2) * dist (0 : ℝ) 0 := by
  exact ⟨⟨⟨by norm_num, fun x _ y _ => by rw [dist_self]; positivity⟩, by norm_num⟩, by simp⟩
abbrev StationaryOrbitRefutesStrictTail := p118_l11_counterexample

-- `≤` instead of `<` because of Errata Copson-040.
theorem p118_l11_corrected (invariant : MapsTo f s s) (start : a ∈ s)
    (contracts : ContractionOn k s f) {n m : ℕ} (ordered : n ≤ m) :
    dist (f^[n] a) (f^[m] a) ≤ dist a (f a) * (k^n-k^m) / (1-k) := by
  have positive := sub_pos.mpr contracts.2
  rw [le_div_iff₀ positive]
  induction m, ordered using Nat.le_induction with
  | base => simp
  | succ m _ previous =>
    have triangle := dist_triangle (f^[n] a) (f^[m] a) (f^[m+1] a)
    have step := p118_l07 invariant start contracts m
    rw [pow_succ]
    linear_combination previous + (1-k) * triangle + (1-k) * step
abbrev SharpGeometricTail := @p118_l11_corrected

theorem p118_l12 (invariant : MapsTo f s s) (start : a ∈ s) (contracts : ContractionOn k s f) :
    CauchySeq fun n => f^[n] a :=
  cauchySeq_of_le_geometric k (dist a (f a)) contracts.2 (p118_l07 invariant start contracts)
abbrev ContractiveOrbitCauchy := @p118_l12

theorem p119_l05 (f : X → X) (a : X) :
    f^[1] a = f a ∧ ∀ n, f^[n+1] a = f (f^[n] a) :=
  ⟨rfl, fun n => iterate_succ_apply' _ n _⟩
abbrev FirstImageAndRecursion := @p119_l05

theorem p119_l10 (positive : 0 < δ) (ratio : 0 < k)
    (initial : dist a (f a) < δ*(1-k)) : f a ∈ ball a δ := by
  rw [mem_ball, dist_comm]
  nlinarith
abbrev FirstImageInsideBall := @p119_l10

lemma ballInvariant (positive : 0 < δ) (nonneg : 0 ≤ k)
    (control : ∀ u ∈ ball a δ, ∀ v ∈ ball a δ, dist (f u) (f v) ≤ k * dist u v)
    (initial : dist a (f a) < δ*(1-k)) : MapsTo f (ball a δ) (ball a δ) := by
  intro u member
  apply (dist_triangle (f u) (f a) a).trans_lt
  rw [dist_comm (f a)]
  have short := (control u member a (mem_ball_self positive)).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp member).le nonneg)
  linarith

theorem p119_l17 (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k)) (n : ℕ) : f^[n] a ∈ ball a δ :=
  (ballInvariant positive contracts.1.1.le contracts.1.2 initial).iterate n (mem_ball_self positive)
abbrev BallContainsOrbit := @p119_l17

theorem p119_l14 (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k)) (n : ℕ) :
    dist (f^[n] a) (f^[n+1] a) < δ*(1-k)*k^n := by
  have invariant := ballInvariant positive contracts.1.1.le contracts.1.2 initial
  exact (p118_l07 invariant (mem_ball_self positive) contracts n).trans_lt
    (mul_lt_mul_of_pos_right initial (pow_pos contracts.1.1 _))
abbrev OrbitStrictStepBound := @p119_l14

theorem p119_l21 (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k)) {n m : ℕ} (ordered : n ≤ m) :
    dist (f^[n] a) (f^[m] a) < δ*k^n := by
  have invariant := ballInvariant positive contracts.1.1.le contracts.1.2 initial
  apply (p118_l11_corrected invariant (mem_ball_self positive) contracts ordered).trans_lt
  rw [div_lt_iff₀ (sub_pos.mpr contracts.2)]
  have smaller := mul_lt_mul_of_pos_right initial (pow_pos contracts.1.1 n)
  nlinarith [mul_nonneg (dist_nonneg (x := a) (y := f a)) (pow_pos contracts.1.1 m).le]
abbrev UniformBallTail := @p119_l21

theorem p119_l27 (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k))
    (limit : Tendsto (fun n => f^[n] a) atTop (𝓝 x)) :
    dist a x ≤ dist a (f a)/(1-k) ∧ dist a (f a)/(1-k) < δ := by
  have invariant := ballInvariant positive contracts.1.1.le contracts.1.2 initial
  exact ⟨dist_le_of_le_geometric_of_tendsto₀ k _ contracts.2
    (p118_l07 invariant (mem_ball_self positive) contracts) limit,
    (div_lt_iff₀ (sub_pos.mpr contracts.2)).mpr initial⟩
abbrev LimitInsideBallEstimate := @p119_l27

theorem p119_l30 (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k))
    (limit : Tendsto (fun n => f^[n] a) atTop (𝓝 x)) : f x = x := by
  obtain ⟨near, inside⟩ := p119_l27 positive contracts initial limit
  exact isFixedPt_of_tendsto_iterate limit ((p118_l23 contracts.1).continuousAt
    (isOpen_ball.mem_nhds (mem_ball'.mpr (near.trans_lt inside))))
abbrev OrbitLimitFixed := @p119_l30

theorem p118_l27 [CompleteSpace X] (positive : 0 < δ) (contracts : ContractionOn k (ball a δ) f)
    (initial : dist a (f a) < δ*(1-k)) : ∃! z, z ∈ ball a δ ∧ f z = z := by
  have invariant := ballInvariant positive contracts.1.1.le contracts.1.2 initial
  obtain ⟨z, converges⟩ := cauchySeq_tendsto_of_complete
    (p118_l12 invariant (mem_ball_self positive) contracts)
  obtain ⟨near, inside⟩ := p119_l27 positive contracts initial converges
  have member : z ∈ ball a δ := mem_ball'.mpr (near.trans_lt inside)
  have fixed := p119_l30 positive contracts initial converges
  exact ⟨z, ⟨member, fixed⟩, fun y other =>
    p120_l02 contracts.1.2 contracts.2 other.1 member other.2 fixed⟩
abbrev OpenBallFixedPoint := @p118_l27

theorem p120_l02_seed [CompleteSpace X] (positive : 0 < δ)
    (contracts : ContractionOn k (ball a δ) f) (initial : dist a (f a) < δ*(1-k)) :
    ∃ z ∈ ball a δ, f z = z ∧
      ∀ y ∈ ball a δ, Tendsto (fun n => f^[n] y) atTop (𝓝 z) := by
  obtain ⟨z, ⟨member, fixed⟩, _⟩ := p118_l27 positive contracts initial
  have invariant := ballInvariant positive contracts.1.1.le contracts.1.2 initial
  exact ⟨z, member, fixed, fun _ start => p118_l05 invariant start contracts member fixed⟩
abbrev CommonLimitFromEveryBallSeed := @p120_l02_seed

theorem p120_l08 : ∃ g : ℝ × ℝ → ℝ × ℝ, ¬ (∃ k, ContractionOn k univ g) ∧
    ContractionOn (1/2) univ (g^[2]) := by
  refine ⟨fun p => (p.2, 0), ?_, ⟨⟨by norm_num, ?_⟩, by norm_num⟩⟩
  · rintro ⟨k, contracts⟩
    have short := p118_l19 contracts (mem_univ (0, (0 : ℝ))) (mem_univ (0, (1 : ℝ))) (by simp)
    norm_num [Prod.dist_eq, Real.dist_eq] at short
  · intro p _ q _
    change dist ((0,0) : ℝ × ℝ) (0,0) ≤ _
    rw [dist_self]; positivity
abbrev OnlySecondIterateContracts := p120_l08

theorem p120_l14 [CompleteSpace X] {n : ℕ} (positive : 0 < δ)
    (contracts : ContractionOn k (ball a δ) (f^[n]))
    (initial : dist a (f^[n] a) < δ*(1-k)) :
    ∃! z, z ∈ ball a δ ∧ f^[n] z = z :=
  p118_l27 positive contracts initial
abbrev LocalPowerFixedPoint := @p120_l14

theorem p120_l15_counterexample :
    ∃ f : ℝ → ℝ, ContractionOn (1/2) (ball 0 1) (f^[2]) ∧
      dist 0 (f^[2] 0) < 1*(1-1/2) ∧ ∀ x ∈ ball 0 1, f x ≠ x := by
  let f : ℝ → ℝ := fun x => if x = 2 then 0 else 2
  have outside (x : ℝ) (member : x ∈ ball (0 : ℝ) 1) : x ≠ 2 := by
    rintro rfl
    norm_num [mem_ball, Real.dist_eq] at member
  refine ⟨f, ⟨⟨by norm_num, ?_⟩, by norm_num⟩, ?_, ?_⟩
  · intro x hx y hy
    have twice (u : ℝ) (inside : u ∈ ball (0 : ℝ) 1) : f^[2] u = 0 := by
      change f (f u) = 0
      simp [f, outside u inside]
    rw [twice x hx, twice y hy, dist_self]; positivity
  · change dist (0 : ℝ) (f (f 0)) < _
    norm_num [f]
  · intro x member
    simp [f, outside x member, (outside x member).symm]
abbrev IteratedBallCanEscape := p120_l15_counterexample

theorem p120_l19 {n : ℕ} (fixed : f^[n] x = x) : f^[n] (f x) = f x := by
  rw [← iterate_succ_apply, iterate_succ_apply', fixed]
abbrev ImageFixedBySamePower := @p120_l19

-- `stays` added because of Errata Copson-041.
theorem p120_l15_corrected {n : ℕ} (power : ∃! z, z ∈ s ∧ f^[n] z = z)
    (stays : ∀ z ∈ s, f^[n] z = z → f z ∈ s) : ∃! z, z ∈ s ∧ f z = z := by
  obtain ⟨z, ⟨member, fixed⟩, unique⟩ := power
  exact ⟨z, ⟨member, unique _ ⟨stays z member fixed, p120_l19 fixed⟩⟩,
    fun y other => unique y ⟨other.1, IsFixedPt.iterate (show IsFixedPt f y from other.2) n⟩⟩
abbrev UniquePowerFixedPointTransfer := @p120_l15_corrected

end Copson.MetricSpaces.Chapter08
