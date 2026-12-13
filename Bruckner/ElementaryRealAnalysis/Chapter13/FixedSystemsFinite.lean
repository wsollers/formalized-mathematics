import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Bruckner.ElementaryRealAnalysis.Chapter13.FixedSystems
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Closeds

/-! §§13.10–11.1. Index `i : Fin n` represents coordinate `i + 1`.
Use `Rn n` for the Euclidean metric, the ordinary function type for
the maximum metric, and `PiLp 1` for the sum metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Function
open scoped NNReal Topology

variable {n : ℕ}

theorem p895_l06 {k : ℝ≥0} {A : TopologicalSpace.NonemptyCompacts (Rn 2) →
    TopologicalSpace.NonemptyCompacts (Rn 2)} (hk : ContractingWith k A) :
    ∃ K, IsFixedPt A K ∧ (∀ L, IsFixedPt A L → L = K) ∧
      ∀ S, dist S K ≤ dist S (A S) / (1 - (k : ℝ)) :=
  ⟨ContractingWith.fixedPoint A hk, hk.fixedPoint_isFixedPt,
    fun _ h => hk.fixedPoint_unique h, hk.dist_fixedPoint_le⟩

abbrev PlanarHausdorffCollageBound := @p895_l06

def p891_l04 (a : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if j = i then 1 else 0) - a i j

abbrev IdentityMinusSystemMatrix := @p891_l04

def p891_l06 (c : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, c i j * x j) + b i

abbrev FiniteSystemStep {n : ℕ} := @p891_l06 n

theorem example_13_79 (a : Fin n → Fin n → ℝ) (b x : Fin n → ℝ) :
    (∀ i, ∑ j, a i j * x j = b i) ↔ IsFixedPt (FiniteSystemStep (p891_l04 a) b) x := by
  change _ ↔ FiniteSystemStep (p891_l04 a) b x = x
  rw [funext_iff]
  apply forall_congr'
  intro i
  have he : FiniteSystemStep (p891_l04 a) b x i =
      (x i - ∑ j, a i j * x j) + b i := by
    simp [FiniteSystemStep, p891_l06, p891_l04, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [he]
  constructor <;> intro h <;> linarith

abbrev FiniteLinearSystemAsFixedPoint := @example_13_79

def p895_l20 (c : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (x : Rn n) : Rn n :=
  WithLp.toLp 2 (FiniteSystemStep c b (fun i => x i))

abbrev EuclideanSystemStep {n : ℕ} := @p895_l20 n

theorem p895_l14 (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (x : Rn n) :
    (∀ i, ∑ j, a i j * x j = b i) ↔ IsFixedPt (EuclideanSystemStep (p891_l04 a) b) x := by
  rw [example_13_79 a b (fun i => x i)]
  constructor
  · intro h
    change EuclideanSystemStep (p891_l04 a) b x = x
    exact PiLp.ext fun i => congrFun h.eq i
  · intro h
    change FiniteSystemStep (p891_l04 a) b (fun i => x i) = fun i => x i
    exact funext fun i => congrArg (fun z : Rn n => z i) h.eq

abbrev EuclideanSystemAsFixedPoint := @p895_l14

theorem p895_l29 [NeZero n] (x y : Fin n → ℝ) :
    IsGreatest (Set.range fun i => |x i - y i|) (dist x y) := by
  rw [dist_eq_norm]
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using IsGreatest.pi_norm (x - y)

abbrev MaximumMetricOnFiniteCoordinates := @p895_l29

theorem p896_l04 (c : Fin n → Fin n → ℝ) (b x y : Fin n → ℝ) (i : Fin n) :
    FiniteSystemStep c b x i - FiniteSystemStep c b y i = ∑ j, c i j * (x j - y j) := by
  simp only [FiniteSystemStep, p891_l06, add_sub_add_right_eq_sub, mul_sub,
    Finset.sum_sub_distrib]

abbrev FiniteStepDifferenceByRows := @p896_l04

theorem p896_l29 (c : Fin n → Fin n → ℝ) (b x y : Fin n → ℝ) (i : Fin n) :
    dist (FiniteSystemStep c b x i) (FiniteSystemStep c b y i) ≤
      ∑ j, |c i j| * dist (x j) (y j) := by
  rw [Real.dist_eq, p896_l04]
  simpa only [abs_mul, Real.dist_eq] using
    Finset.abs_sum_le_sum_abs (fun j => c i j * (x j - y j)) Finset.univ

abbrev FiniteRowTriangleEstimate := @p896_l29

theorem p896_l48 [NeZero n] (c : Fin n → Fin n → ℝ) (b : Fin n → ℝ) {α : ℝ}
    (hα : α < 1) (h : ∀ i, ∑ j, |c i j| ≤ α) :
    ContractingWith α.toNNReal (FiniteSystemStep c b) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, LipschitzWith.of_dist_le' ?_⟩
  intro x y
  apply dist_pi_le_iff'.mpr
  intro i
  calc
    _ ≤ ∑ j, |c i j| * dist (x j) (y j) := p896_l29 c b x y i
    _ ≤ ∑ j, |c i j| * dist x y := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
    _ = (∑ j, |c i j|) * dist x y := (Finset.sum_mul ..).symm
    _ ≤ α * dist x y := mul_le_mul_of_nonneg_right (h i) dist_nonneg

abbrev RowBoundContractsInTheMaximumMetric := @p896_l48

theorem p896_l52 [NeZero n] (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) {α : ℝ}
    (hα : α < 1) (h : ∀ i, ∑ j, |p891_l04 a i j| ≤ α) :
    ∃! x : Fin n → ℝ, ∀ i, ∑ j, a i j * x j = b i :=
  p893_l13 (example_13_79 a b) (p896_l48 _ b hα h)

abbrev RowBoundGivesUniqueFiniteSolution := @p896_l52

/- The sum of squares of all entries gives a convenient sufficient
condition, without requiring a formula for the Euclidean operator norm. -/
theorem note_352 (c : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (h : (∑ i, ∑ j, (c i j) ^ 2) < 1) :
    ContractingWith (Real.sqrt (∑ i, ∑ j, (c i j) ^ 2)).toNNReal (EuclideanSystemStep c b) := by
  have hn : 0 ≤ ∑ i, ∑ j, (c i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.toNNReal_lt_one.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using h)),
    LipschitzWith.of_dist_le' ?_⟩
  intro x y
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  rw [mul_pow, Real.sq_sqrt hn, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change dist (FiniteSystemStep c b (fun j => x j) i)
    (FiniteSystemStep c b (fun j => y j) i) ^ 2 ≤ _
  rw [Real.dist_eq, p896_l04, sq_abs]
  simpa only [Real.dist_eq, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (c i) (fun j => x j - y j)

abbrev EuclideanContractionBySumOfEntrySquares := @note_352

theorem exercise_13_10_2 (a : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (h : (1 - a 0 0) ^ 2 + (a 0 1) ^ 2 + ((a 1 0) ^ 2 + (1 - a 1 1) ^ 2) < 1) :
    (∃ k : ℝ≥0, ContractingWith k (EuclideanSystemStep (p891_l04 a) b)) ∧
    ∃ z : Rn 2, (a 0 0 * z 0 + a 0 1 * z 1 = b 0 ∧ a 1 0 * z 0 + a 1 1 * z 1 = b 1) ∧
      (∀ y : Rn 2, a 0 0 * y 0 + a 0 1 * y 1 = b 0 →
        a 1 0 * y 0 + a 1 1 * y 1 = b 1 → y = z) ∧
      ∀ x : Rn 2, Tendsto (fun m => (EuclideanSystemStep (p891_l04 a) b)^[m] x) atTop (𝓝 z) := by
  have hk := note_352 (p891_l04 a) b (by
    simpa [Fin.sum_univ_two, p891_l04] using h)
  have eq (x : Rn 2) :
      (a 0 0 * x 0 + a 0 1 * x 1 = b 0 ∧ a 1 0 * x 0 + a 1 1 * x 1 = b 1) ↔
        IsFixedPt (EuclideanSystemStep (p891_l04 a) b) x := by
    rw [← p895_l14]
    simp only [Fin.sum_univ_two]
    constructor
    · rintro ⟨h₀, h₁⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
    · exact fun he => ⟨he 0, he 1⟩
  obtain ⟨z, hz, hu⟩ := p893_l13 eq hk
  exact ⟨⟨_, hk⟩, z, hz, fun y hy₀ hy₁ => hu y ⟨hy₀, hy₁⟩, p894_l08 eq hk hz⟩

abbrev TwoEquationsSolvedByEuclideanIteration := exercise_13_10_2

theorem p895_l28 :
    ∃ c : Fin 2 → Fin 2 → ℝ,
      (∃ k : ℝ≥0, ContractingWith k (EuclideanSystemStep c 0)) ∧
      ¬ ∃ k : ℝ≥0, ContractingWith k (FiniteSystemStep c 0) := by
  let c : Fin 2 → Fin 2 → ℝ := fun i _ => if i = 0 then 3 / 5 else 0
  refine ⟨c, ⟨_, note_352 c 0 (by norm_num [c, Fin.sum_univ_two])⟩, ?_⟩
  rintro ⟨k, hk⟩
  let x : Fin 2 → ℝ := fun _ => 1
  let y : Fin 2 → ℝ := fun _ => 0
  have h := (dist_le_pi_dist (FiniteSystemStep c 0 x) (FiniteSystemStep c 0 y) 0).trans
    (hk.dist_le_mul x y)
  have he : dist x y = 1 := (dist_pi_const (β := Fin 2) (1 : ℝ) 0).trans (by norm_num [Real.dist_eq])
  rw [he] at h
  norm_num [FiniteSystemStep, p891_l06, c, x, y, Fin.sum_univ_two, Real.dist_eq] at h
  linarith [NNReal.coe_lt_one.mpr hk.1]

abbrev SameMatrixContractsInOnlyOneOfTwoMetrics := p895_l28

def p903_l21 (c : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (x : PiLp 1 (fun _ : Fin n => ℝ)) : PiLp 1 (fun _ : Fin n => ℝ) :=
  WithLp.toLp 1 (FiniteSystemStep c b (fun i => x i))

abbrev SumMetricSystemStep {n : ℕ} := @p903_l21 n

theorem note_354 (x y : PiLp 1 (fun _ : Fin n => ℝ)) :
    dist x y = ∑ i, |x i - y i| := by
  simp only [PiLp.dist_eq_of_L1, Real.dist_eq]

abbrev ColumnTestUsesSumOfCoordinateDistances := @note_354

theorem exercise_13_11_1 (c : Fin n → Fin n → ℝ) (b : Fin n → ℝ) {α : ℝ}
    (hα : α < 1) (h : ∀ j, ∑ i, |c i j| ≤ α) :
    ContractingWith α.toNNReal (SumMetricSystemStep c b) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, LipschitzWith.of_dist_le' ?_⟩
  intro x y
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
  calc
    _ ≤ ∑ i, ∑ j, |c i j| * dist (x j) (y j) :=
      Finset.sum_le_sum fun i _ => p896_l29 c b (fun j => x j) (fun j => y j) i
    _ = ∑ j, ∑ i, |c i j| * dist (x j) (y j) := Finset.sum_comm
    _ ≤ ∑ j, α * dist (x j) (y j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h j) dist_nonneg
    _ = _ := (Finset.mul_sum ..).symm

abbrev ColumnBoundContractsInTheSumMetric := @exercise_13_11_1

end Bruckner.ElementaryRealAnalysis.Chapter13
