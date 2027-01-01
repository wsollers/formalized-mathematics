import Vasudeva.MetricSpaces.Chapter01.Weighted
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Filter Topology Set
open scoped ENNReal

variable {p : ℝ}

theorem exercise_1_6_1 {a b : ℝ} (left : 0 ≤ a) (right : 0 ≤ b)
    (positive : 0 < p) (small : p < 1) : (a+b)^p ≤ a^p + b^p := by
  exact Real.rpow_add_le_add_rpow left right positive.le small.le
abbrev ConcavePowerTriangle := @exercise_1_6_1

def ratio (p x : ℝ) := (1+x)^p / (1+x^p)

theorem p065_l08 (positive : 0 < p) (small : p < 1) {x : ℝ} (large : 1 < x) :
    let slope := p * (1+x)^(p-1) * (1-x^(p-1)) / (1+x^p)^2
    HasDerivAt (ratio p) slope x ∧ 0 < slope := by
  have xpos : 0 < x := by linarith
  have shifted : 0 < 1+x := by positivity
  have less : x^(p-1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt large (show p-1 < 0 by linarith)
  constructor
  · have numerator := ((hasDerivAt_id' x).const_add 1).rpow_const
      (Or.inl shifted.ne' : 1+x ≠ 0 ∨ 1 ≤ p)
    have denominator := ((hasDerivAt_id' x).rpow_const
      (Or.inl xpos.ne' : x ≠ 0 ∨ 1 ≤ p)).const_add 1
    have expand (t : ℝ) (pos : 0 < t) : t^(p-1) * t = t^p := by
      simpa using (Real.rpow_add pos (p-1) 1).symm
    have factor : 1 * p * (1+x)^(p-1) * (1+x^p) - (1+x)^p * (1 * p * x^(p-1)) =
        p * (1+x)^(p-1) * (1-x^(p-1)) := by
      rw [← expand x xpos, ← expand (1+x) shifted]
      ring
    have quotient := numerator.fun_div denominator (by positivity : 1 + x^p ≠ 0)
    rw [factor] at quotient
    exact quotient
  · exact div_pos (mul_pos (mul_pos positive (Real.rpow_pos_of_pos shifted _))
      (sub_pos.mpr less)) (by positivity)
abbrev RatioDerivative := @p065_l08

theorem p065_l12 (positive : 0 < p) (small : p < 1) :
    StrictMonoOn (ratio p) (Ici 1) ∧ Tendsto (ratio p) atTop (𝓝 1) ∧
    ∀ x ≥ 1, ratio p x ≤ 1 := by
  have upper (x : ℝ) (large : 1 ≤ x) : ratio p x ≤ 1 := by
    have xpos : 0 < x := by linarith
    apply (div_le_iff₀ (by positivity : 0 < 1+x^p)).mpr
    simpa using exercise_1_6_1 zero_le_one xpos.le positive small
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_, ?_, upper⟩
  · intro x large
    have xpos : 0 < x := zero_lt_one.trans_le large
    unfold ratio
    fun_prop (disch := positivity)
  · rw [interior_Ici]
    intro x large
    exact (p065_l08 positive small large).1.deriv.symm ▸ (p065_l08 positive small large).2
  · have limit := (tendsto_rpow_atTop positive).inv_tendsto_atTop
    have lower : Tendsto (fun x : ℝ => 1 - (x^p)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub limit
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
      ((eventually_ge_atTop 1).mono fun x large => upper x large)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x xpos
    have power := Real.rpow_pos_of_pos xpos p
    have estimate := Real.rpow_le_rpow xpos.le (show x ≤ 1+x by linarith) positive.le
    apply (le_div_iff₀ (by positivity : 0 < 1+x^p)).mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left estimate power.le]
abbrev RatioMonotonicityAndLimit := @p065_l12

def rooted (p : ℝ) {n : ℕ} (x y : Fin n → ℂ) :=
  (∑ i, ‖x i - y i‖^p)^(1/p)

-- `n ≤ 1` is an exception because of Errata Vasudeva-012.
theorem exercise_1_6_2 (positive : 0 < p) (small : p < 1) (n : ℕ) :
    definition_1_2_1 (rooted p (n := n)) ↔ n ≤ 1 := by
  cases n with
  | zero =>
    have formula : rooted p (n := 0) = dist := by
      funext x y
      rw [Subsingleton.elim x y, dist_self]
      simp [rooted, Real.zero_rpow (inv_ne_zero positive.ne')]
    rw [formula]
    exact iff_of_true (metricDist _) (by decide)
  | succ n =>
    cases n with
    | zero =>
      have formula : rooted p (n := 1) = dist := by
        funext x y
        have iso : dist x y = dist (x 0) (y 0) := by
          have fixed (v : Fin 1 → ℂ) : v = fun _ => v 0 :=
            funext fun i => congrArg v (Subsingleton.elim i 0)
          exact (congrArg₂ dist (fixed x) (fixed y)).trans (dist_pi_const _ _)
        rw [iso, dist_eq_norm]
        simp [rooted, ← Real.rpow_mul (norm_nonneg _), positive.ne']
      rw [formula]
      exact iff_of_true (metricDist _) (by decide)
    | succ n =>
      have larger : 2 < (2 : ℝ)^(p⁻¹) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          ((one_lt_div positive).mpr small)
      let x : Fin (n+2) → ℂ := Fin.cons 1 (Fin.cons 1 (fun _ => 0))
      let y : Fin (n+2) → ℂ := Fin.cons 0 (Fin.cons 1 (fun _ => 0))
      refine iff_of_false (fun laws => ?_) (by omega)
      have bad := laws.triangle x y 0
      norm_num [rooted, x, y, Fin.sum_univ_succ, Real.zero_rpow positive.ne'] at bad
      exact larger.not_ge bad
abbrev RootedSubunitDimensionTest := @exercise_1_6_2

theorem p065_l25_counterexample (positive : 0 < p) (small : p < 1) :
    definition_1_2_1 (rooted p (n := 1)) := (exercise_1_6_2 positive small 1).mpr le_rfl
abbrev SingleCoordinateException := @p065_l25_counterexample

variable {E : Type*} [NormedAddCommGroup E]

abbrev SummablePoints (E : Type*) [NormedAddCommGroup E] (p : ℝ) :=
  {x : ℕ → E // Summable fun i => ‖x i‖^p}

lemma summableDifference (positive : 0 < p) (small : p < 1) (x y : SummablePoints E p) :
    Summable fun i => ‖x.val i - y.val i‖^p :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) positive.le).trans
      (exercise_1_6_1 (norm_nonneg _) (norm_nonneg _) positive small)) (x.property.add y.property)

theorem p065_l41 (positive : 0 < p) (small : p < 1) (x y z : SummablePoints E p) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖x.val i - z.val i‖^p) ≤
      (∑ i ∈ Finset.range n, ‖x.val i - y.val i‖^p) +
      (∑ i ∈ Finset.range n, ‖y.val i - z.val i‖^p) ∧
    (∑ i ∈ Finset.range n, ‖x.val i - y.val i‖^p) +
      (∑ i ∈ Finset.range n, ‖y.val i - z.val i‖^p) ≤
      (∑' i, ‖x.val i - y.val i‖^p) + (∑' i, ‖y.val i - z.val i‖^p) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      (Real.rpow_le_rpow (norm_nonneg _) (p030_l24 _ _ (y.val i)) positive.le).trans
        (exercise_1_6_1 (norm_nonneg _) (norm_nonneg _) positive small)
  · exact add_le_add
      ((summableDifference positive small x y).sum_le_tsum _ (fun _ _ => by positivity))
      ((summableDifference positive small y z).sum_le_tsum _ (fun _ _ => by positivity))
abbrev PartialFractionalPowerTriangle := @p065_l41

theorem exercise_1_6_3 (E : Type*) [NormedAddCommGroup E] (positive : 0 < p) (small : p < 1) :
    definition_1_2_1 (fun x y : SummablePoints E p => ∑' i, ‖x.val i - y.val i‖^p) := by
  have finite (x y : SummablePoints E p) : Summable fun i => ‖x.val i - y.val i‖^p :=
    summableDifference positive small x y
  refine ⟨⟨⟨fun _ => 0, by simp [Real.zero_rpow positive.ne']⟩⟩,
    fun _ _ => tsum_nonneg fun _ => by positivity, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro zero
      refine Subtype.ext (funext fun i => sub_eq_zero.mp (norm_eq_zero.mp ?_))
      have vanishes := le_antisymm (((finite x y).le_tsum i (fun _ _ => by positivity)).trans_eq
        zero) (by positivity)
      exact ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp vanishes).1
    · rintro rfl; simp [Real.zero_rpow positive.ne']
  · intro x y; exact tsum_congr fun i => by rw [norm_sub_rev]
  · intro x y z
    rw [← (finite x y).tsum_add (finite y z)]
    exact (finite x z).tsum_le_tsum (fun i =>
      (Real.rpow_le_rpow (norm_nonneg _) (p030_l24 _ _ (y.val i)) positive.le).trans
        (exercise_1_6_1 (norm_nonneg _) (norm_nonneg _) positive small))
      ((finite x y).add (finite y z))
abbrev UnrootedSequenceMetric := @exercise_1_6_3

theorem exercise_1_6_5 : definition_1_2_1 (fun x y : ℝ => Real.sqrt |x - y|) := by
  refine ⟨inferInstance, fun _ _ => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · intro x y; rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero]
  · intro x y; rw [abs_sub_comm]
  · intro x y z
    simp only [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le x y z) (by norm_num)).trans
      (exercise_1_6_1 (abs_nonneg _) (abs_nonneg _) (by norm_num) (by norm_num))
abbrev SquareRootMetric := exercise_1_6_5

theorem exercise_1_6_12 :
    ∃ x : PowerSpace ℝ 2, (∀ i, x i = 1 / ((i : ℝ)+1)) ∧
      Tendsto (fun n => cutoff (n+1) x) atTop (𝓝 x) := by
  have member : Memℓp (fun i : ℕ => 1 / ((i : ℝ)+1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have series : Summable (fun i : ℕ => (1 : ℝ) / ((i : ℝ)+1)^2) := inverseSquaresSummable
    simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs, div_pow] using series
  let x : PowerSpace ℝ 2 := ⟨_, member⟩
  exact ⟨x, fun _ => rfl, ((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    x).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)⟩
abbrev HarmonicVectorConvergence := exercise_1_6_12

theorem p069_l36 (x : PowerSpace ℝ 2) (entries : ∀ i, x i = 1 / ((i : ℝ)+1)) (n : ℕ) :
    dist (cutoff (n+1) x) x =
      Real.sqrt (∑' i, if i < n+1 then 0 else inverseSquares i) := by
  have expansion (i : ℕ) : cutoff (n+1) x i = if i < n+1 then x i else 0 := by
    rw [cutoff, lp.coeFn_sum, Finset.sum_apply]
    split
    · rename_i inside
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr inside)]
      · exact lp.single_apply_self _ _ _
      · exact fun j _ different => lp.single_apply_ne _ _ _ different.symm
    · rename_i outside
      apply Finset.sum_eq_zero
      intro j member
      exact lp.single_apply_ne _ _ _ (ne_of_gt ((Finset.mem_range.mp member).trans_le
        (le_of_not_gt outside)))
  rw [(example_1_2_2_vii (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (cutoff (n+1) x) x).2,
    Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
  congr 1
  apply tsum_congr
  intro i
  rw [expansion]
  split <;> simp [Real.rpow_two, Real.norm_eq_abs, entries, inverseSquares, div_pow]
abbrev HarmonicVectorTailDistance := p069_l36

end Vasudeva.MetricSpaces.Chapter01
