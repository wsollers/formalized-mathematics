import OSearcoid.MetricSpaces.Chapter01.Norms
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Chapter01
open scoped Topology ENNReal
variable {n : ℕ} {p : ℝ}

def definition_12_11_2 (p : ℝ) (x : Fin n → ℝ) := (∑ i, |x i| ^ p) ^ (1/p)
abbrev PowerNorm {n : ℕ} := @definition_12_11_2 n

theorem theorem_12_11_3_finite (n : ℕ) (lower : 1 ≤ p) :
    IsNorm ℝ (PowerNorm (n := n) p) := p036_l23 n p lower
abbrev MinkowskiAndTheFinitePowerNormLaws := @theorem_12_11_3_finite

theorem theorem_12_11_3_infinity (n : ℕ) : IsNorm ℝ (fun x : Fin n → ℝ => ‖x‖) :=
  standardNorm ℝ _
abbrev SupremumNormOnFiniteRealTuples := theorem_12_11_3_infinity

theorem p240_l21 (lower : 1 ≤ p) {x y : Fin n → ℝ} (unitX : PowerNorm p x = 1)
    (unitY : PowerNorm p y = 1) {t : ℝ} (weight : t ∈ Icc (0 : ℝ) 1) :
    PowerNorm p (t • x + (1-t) • y) ≤ 1 := by
  have laws := theorem_12_11_3_finite n lower
  apply (laws.triangle _ _).trans
  rw [laws.homogeneous, laws.homogeneous, unitX, unitY, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg weight.1, abs_of_nonneg (sub_nonneg.mpr weight.2)]
  linarith
abbrev SegmentsBetweenUnitVectorsStayInTheClosedPowerBall := @p240_l21

theorem p240_l29 (positive : 0 < p) (x : Fin 2 → ℝ) :
    PowerNorm p x < 1 ↔ |x 0| ^ p + |x 1| ^ p < 1 := by
  rw [PowerNorm, definition_12_11_2, Fin.sum_univ_two,
    Real.rpow_lt_one_iff' (by positivity) (by positivity)]
abbrev PlanePowerUnitRegionsAreDefinedByTheSumOfTwoPowers := @p240_l29

theorem p240_l40 (x : Fin 2 → ℝ) : ‖x‖ < 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
  simp [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_two, Real.norm_eq_abs]
abbrev ThePlaneSupremumUnitRegionIsAnOpenSquare := p240_l40

theorem exercise_12_19 {A B : Type*} [MetricSpace A] [MetricSpace B] (lower : 1 ≤ p) :
    IsMetric (fun x y : A × B =>
      (dist x.1 y.1 ^ p + dist x.2 y.2 ^ p) ^ (1 / p)) := by
  let q := ENNReal.ofReal p
  letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal lower⟩
  have value : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  let embed := (WithLp.equiv q (A × B)).symm
  have pulled := pullMetric (metricDist (WithLp q (A × B))) embed embed.injective
  have formula (x y : A × B) : dist (embed x) (embed y) =
      (dist x.1 y.1 ^ p + dist x.2 y.2 ^ p) ^ (1 / p) := by
    rw [WithLp.prod_dist_eq_add (by linarith : 0 < q.toReal), value]
    rfl
  simp only [formula] at pulled
  exact pulled
abbrev PowerCombinationOfTwoMetricDistancesIsAMetric := @exercise_12_19

def axis (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0

theorem p306_l49 (positive : 0 < p) {i j : Fin n} (different : i ≠ j) :
    PowerNorm p (axis i) = 1 ∧ PowerNorm p (axis j) = 1 ∧
      PowerNorm p (axis i + axis j) = (2 : ℝ) ^ (1/p) := by
  have single (k : Fin n) : PowerNorm p (axis k) = 1 := by
    simp [PowerNorm, definition_12_11_2, axis, apply_ite (fun x : ℝ => |x| ^ p),
      Real.zero_rpow positive.ne']
  refine ⟨single i, single j, ?_⟩
  have terms (k : Fin n) : |(axis i + axis j) k| ^ p = axis i k + axis j k := by
    by_cases first : k = i
    · subst k; simp [axis, different]
    by_cases second : k = j
    · subst k; simp [axis, Ne.symm different]
    simp [axis, first, second, Real.zero_rpow positive.ne']
  simp only [PowerNorm, definition_12_11_2, terms, Finset.sum_add_distrib,
    show ∀ k : Fin n, ∑ l, axis k l = 1 by intro k; simp [axis], one_add_one_eq_two]
abbrev TwoCoordinateAxesHavePowerSumTwo := @p306_l49

theorem exercise_12_20 (dimension : 1 < n) (size : p ∈ Ioo (0 : ℝ) 1) :
    ¬ IsNorm ℝ (PowerNorm (n := n) p) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, dimension⟩
  obtain ⟨first, second, combined⟩ := p306_l49 size.1 (show i ≠ j by simp [i, j])
  intro laws
  have triangle := laws.triangle (axis i) (axis j)
  rw [first, second, combined] at triangle
  have greater := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (show 1 < 1/p by rw [lt_div_iff₀ size.1, one_mul]; exact size.2)
  rw [Real.rpow_one] at greater
  linarith
abbrev SubunitExponentsViolateTheTriangleInequalityInAtLeastTwoDimensions := @exercise_12_20

theorem p239_l51 : ¬ Convex ℝ {x : Fin 2 → ℝ | PowerNorm (1/2) x < 1} := by
  let a : Fin 2 → ℝ := ![1/2, 0]
  let b : Fin 2 → ℝ := ![0, 1/2]
  have normFormula (x : Fin 2 → ℝ) :
      PowerNorm (1/2) x = (Real.sqrt |x 0| + Real.sqrt |x 1|)^2 := by
    simp only [PowerNorm, definition_12_11_2, Fin.sum_univ_two, Real.sqrt_eq_rpow]
    norm_num
  intro convex
  have insideA : PowerNorm (1/2) a < 1 := by
    rw [normFormula]; norm_num [a, Real.sq_sqrt]
  have insideB : PowerNorm (1/2) b < 1 := by
    rw [normFormula]; norm_num [b, Real.sq_sqrt]
  have outside : PowerNorm (1/2) ((1/2 : ℝ) • a + (1/2 : ℝ) • b) < 1 :=
    convex insideA insideB (by norm_num) (by norm_num) (by norm_num)
  rw [normFormula] at outside
  have sqrtFour : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (by norm_num)
  norm_num [a, b, Real.sqrt_div, sqrtFour] at outside
abbrev ThePlaneHalfPowerOpenUnitRegionIsNotConvex := p239_l51

theorem powerBounds {x : Fin n → ℝ} (positive : 0 < p) :
    ‖x‖ ≤ PowerNorm p x ∧ PowerNorm p x ≤ (n : ℝ) ^ (1/p) * ‖x‖ := by
  unfold PowerNorm definition_12_11_2
  have nonnegative (i : Fin n) : 0 ≤ |x i| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have nonnegativeSum := Finset.sum_nonneg (s := Finset.univ) fun i _ => nonnegative i
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg nonnegativeSum _)).mpr
    intro i
    rw [Real.norm_eq_abs, one_div, Real.le_rpow_inv_iff_of_pos
      (abs_nonneg _) nonnegativeSum positive]
    exact Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)
  have bound : (∑ i, |x i| ^ p) ≤ ∑ _ : Fin n, ‖x‖ ^ p := by
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa using norm_le_pi_norm x i) positive.le
  apply (Real.rpow_le_rpow nonnegativeSum bound (by positivity : 0 ≤ 1/p)).trans_eq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity), one_div,
    Real.rpow_rpow_inv (norm_nonneg _) positive.ne']

theorem exercise_12_21 {r s : ℝ} (first : 1 ≤ r) (second : 1 ≤ s)
    {x : Fin n → ℝ} (nonzero : x ≠ 0) :
    (n : ℝ) ^ (-(1/s)) ≤ PowerNorm r x / PowerNorm s x ∧
      PowerNorm r x / PowerNorm s x ≤ (n : ℝ) ^ (1/r) := by
  obtain ⟨minR, maxR⟩ := powerBounds (x := x) (zero_lt_one.trans_le first)
  obtain ⟨minS, maxS⟩ := powerBounds (x := x) (zero_lt_one.trans_le second)
  have positive := (norm_pos_iff.mpr nonzero).trans_le minS
  have nonempty : 0 < n := by
    by_contra! zero
    exact nonzero (funext fun i => False.elim (by have := i.isLt; omega))
  rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div, div_le_div_iff₀
    (by positivity) positive, div_le_iff₀ positive, one_mul, mul_comm (PowerNorm r x)]
  exact ⟨maxS.trans (mul_le_mul_of_nonneg_left minR (by positivity)),
    maxR.trans (mul_le_mul_of_nonneg_left minS (by positivity))⟩
abbrev DimensionDependentTwoSidedComparisonOfPowerNorms := @exercise_12_21

theorem exercise_12_22 [NeZero n] (x : Fin n → ℝ) :
    Tendsto (fun p : ℝ => PowerNorm p x) atTop (𝓝 ‖x‖) := by
  have exponent : Tendsto (fun p : ℝ => 1 / p) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  have limit : Tendsto (fun p : ℝ => (n : ℝ) ^ (1 / p) * ‖x‖) atTop (𝓝 ‖x‖) := by
    simpa using ((tendsto_const_nhds (x := (n : ℝ))).rpow exponent
      (.inl (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mul (tendsto_const_nhds (x := ‖x‖))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    ((eventually_gt_atTop 0).mono fun _ positive => (powerBounds positive).1)
    ((eventually_gt_atTop 0).mono fun _ positive => (powerBounds positive).2)
abbrev PowerNormsConvergeToTheMaximumNormAtInfinity := @exercise_12_22

end OSearcoid.MetricSpaces.Chapter12
