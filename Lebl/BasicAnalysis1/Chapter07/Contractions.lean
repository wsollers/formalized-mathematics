import Lebl.BasicAnalysis1.Chapter07.Continuity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric Function
open scoped Topology NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → X} {k : ℝ}

def definition_7_6_1 (f : X → Y) := ∃ k : ℝ, k < 1 ∧ Slope f k
abbrev Contraction := @definition_7_6_1 -- 296:14-20 A Lipschitz bound strictly below one may relate two different metric spaces.

abbrev p296_l21 := @Function.IsFixedPt
abbrev FixedPoint := @p296_l21 -- 296:21-21 A self-map fixes a point when its value is the point itself.

theorem toContracting (i : 0 ≤ k) (j : k < 1) (h : Slope f k) :
    ContractingWith ⟨k,i⟩ f := ⟨NNReal.coe_lt_one.mp j,lipschitzWith_iff_dist_le_mul.mpr h⟩

theorem contractionData (h : Contraction f) : ∃ k : ℝ≥0, ContractingWith k f := by
  obtain ⟨k,p,m⟩ := h
  exact ⟨_,toContracting (le_max_right k 0) (max_lt p zero_lt_one)
    (fun x y => (m x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg))⟩

theorem theorem_7_6_2 [Nonempty X] [CompleteSpace X] (h : Contraction f) :
    ∃! x, f x = x := by
  obtain ⟨k,c⟩ := contractionData h
  exact ⟨c.fixedPoint f,c.fixedPoint_isFixedPt,fun _ e => c.fixedPoint_unique e⟩
abbrev BanachFixedPoint := @theorem_7_6_2 -- 296:22-297:16 A self-contraction on a nonempty complete space fixes exactly one point.

theorem p297_l03 (h : Contraction f) : UniformContinuous f := by
  obtain ⟨k,_,a⟩ := h
  exact example_7_5_13 ⟨k,a⟩
abbrev ContractiveContinuity := @p297_l03 -- 297:3-11 A contraction is uniformly continuous and therefore continuous.

theorem p296_l28 (i : 0 ≤ k) (j : k < 1) (h : Slope f k) (x : X) :
    let u := fun n : ℕ => f^[n] x
    (∀ n, u (n+1) = f (u n)) ∧
    (∀ n, dist (u n) (u (n+1)) ≤ dist x (f x)*k^n) ∧
    (∀ n m, n ≤ m → dist (u n) (u m) ≤ dist x (f x)*k^n/(1-k)) ∧ CauchySeq u := by
  intro u
  have a (n) : dist (u n) (u (n+1)) ≤ dist x (f x)*k^n :=
    (toContracting i j h).toLipschitzWith.dist_iterate_succ_le_geometric x n
  have b (n m : ℕ) (l : n ≤ m) :
      dist (u n) (u m) ≤ dist x (f x)*k^n/(1-k) := by
    have t : dist (u n) (u m)*(1-k) ≤ dist x (f x)*(k^n-k^m) := by
      induction m, l using Nat.le_induction with
      | base => simp
      | succ m l ih =>
        rw [pow_succ]
        have e := mul_le_mul_of_nonneg_right (dist_triangle (u n) (u m) (u (m+1))) (sub_pos.mpr j).le
        linarith [mul_le_mul_of_nonneg_right (a m) (sub_pos.mpr j).le]
    exact (le_div_iff₀ (sub_pos.mpr j)).mpr
      (t.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg i _)) dist_nonneg))
  refine ⟨fun n => iterate_succ_apply' f n x,a,b,?_⟩
  exact cauchySeq_of_le_geometric k (dist x (f x)) j a
abbrev IterationTailBound := @p296_l28 -- 296:28-56 Geometric increment decay gives a tail estimate and Cauchy iteration without completeness.

theorem p297_l17 [CompleteSpace X] (h : Contraction f) (x : X) :
    ∃ p, f p = p ∧ SeqLim (fun n => f^[n] x) p := by
  letI : Nonempty X := ⟨x⟩
  obtain ⟨_,c⟩ := contractionData h
  exact ⟨_,c.fixedPoint_isFixedPt,c.tendsto_iterate_fixedPoint x⟩
abbrev ApproximateFromAnySeed := @p297_l17 -- 297:17-21 Iteration from any point tends to the fixed point.

theorem exercise_7_6_8_a (j : k < 1) (h : Slope f k) {p : X} (e : f p = p) (x : X) (n : ℕ) :
    dist p (f^[n] x) ≤ k^n * dist (f x) x / (1-k) := by
  by_cases i : 0 ≤ k
  · have a := (toContracting i j h).dist_le_of_fixedPoint (f^[n] x) (show IsFixedPt f p from e)
    rw [dist_comm,dist_comm (f x),mul_comm]
    rw [← iterate_succ_apply' f n x] at a
    exact a.trans (div_le_div_of_nonneg_right ((p296_l28 i j h x).2.1 n) (sub_pos.mpr j).le)
  · have q : x = p := by
      by_contra w
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge i) (dist_pos.mpr w)).not_ge
        (dist_nonneg.trans (h x p))
    subst x
    have z : f^[n] p = p := (show IsFixedPt f p from e).iterate n
    simp [z,e]
abbrev FixedPointAprioriError := @exercise_7_6_8_a -- 300:17-20 An initial increment bounds the error after any number of steps, also when only a fixed point is assumed.

theorem exercise_7_6_8_b (b : ∀ x y : X, dist x y ≤ 16) (h : Slope f (1/2))
    {p : X} (e : f p = p) (x : X) (n : ℕ) (i : 21 ≤ n) :
    dist p (f^[n] x) ≤ 1/2^16 := by
  refine (exercise_7_6_8_a (by norm_num) h e x n).trans ?_
  have q := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) i
  have t := mul_le_mul q (b (f x) x) dist_nonneg (by positivity)
  norm_num at t ⊢
  linarith
abbrev TwentyOneStepsSuffice := @exercise_7_6_8_b -- 300:21-22 Diameter at most sixteen and factor one half give the requested error by step twenty-one.

theorem exercise_7_6_10_corrected [Nonempty X] (d : DiscreteDistances X) (h : Contraction f) :
    ∃ c, ∀ x, f x = c := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨k,p,m⟩ := h
  refine ⟨f x,fun y => ?_⟩
  by_contra e
  have i := m y x
  rw [d _ _ e,d _ _ (fun w => e (congrArg f w)),mul_one] at i
  exact p.not_ge i
abbrev DiscreteContractionsConstant := @exercise_7_6_10_corrected -- 300:37-39 Two distinct image points would force a slope at least one.

theorem exercise_7_6_10_counterexample : DiscreteDistances Empty ∧ Contraction (id : Empty → Empty) ∧
    ¬∃ c : Empty, ∀ x, id x = c :=
  ⟨(fun x => nomatch x),⟨0,zero_lt_one,(fun x => nomatch x)⟩,fun ⟨x,_⟩ => nomatch x⟩
abbrev EmptyContractionHasNoConstantValue := exercise_7_6_10_counterexample -- 300:37-39 The empty self-map is contractive but its codomain has no element.

theorem exercise_7_6_11 [Nonempty X] [CompleteSpace X] (K : ℕ → ℝ)
    (h : ∀ n, 0 < K n ∧ Slope (f^[n+1]) (K n)) (s : Summable K) :
    ∃! x, f x = x := by
  obtain ⟨n,t⟩ := (s.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  have c := toContracting (h n).1.le t (h n).2
  exact ⟨_,c.isFixedPt_fixedPoint_iterate,fun x e =>
    c.fixedPoint_unique ((show IsFixedPt f x from e).iterate (n+1))⟩
abbrev SummableIterateSlopes := @exercise_7_6_11 -- 300:40-44 Some positive iterate is contracting and its unique fixed point is fixed already by the original map.

end Lebl.BasicAnalysis1.Chapter07
