import Vasudeva.MetricSpaces.Chapter03.UniformLimits
import Vasudeva.MetricSpaces.Chapter03.Jumps
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Real
variable {X : Type*}

def partialSum (terms : ℕ → X → ℝ) (n : ℕ) (x : X) := ∑ k ∈ Finset.range (n+1), terms k x

-- 134:33-135:4 Pointwise ordered convergence of function series.
def definition_3_6_7 (terms : ℕ → X → ℝ) (f : X → ℝ) :=
  definition_3_6_1 (partialSum terms) f
abbrev PointwiseSeries := @definition_3_6_7

-- 135:5-19 Sum of positive powers on the open symmetric interval.
theorem example_3_6_8 {x : ℝ} (inside : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => x^(n+1)) (x/(1-x)) := by
  simpa [pow_succ, div_eq_mul_inv, mul_comm] using
    (hasSum_geometric_of_abs_lt_one (abs_lt.mpr inside)).mul_right x
abbrev PositivePowerSum := @example_3_6_8

lemma termsVanish {a : ℕ → ℝ} {s : ℝ}
    (limit : Tendsto (fun n => ∑ k ∈ Finset.range (n+1), a k) atTop (𝓝 s)) :
    Tendsto a atTop (𝓝 0) := by
  have before : Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 s) :=
    (tendsto_add_atTop_iff_nat 1).mp limit
  simpa [Finset.sum_range_succ] using limit.sub before

-- 135:20-22 At either endpoint even the ordered partial sums diverge.
theorem p135_l20 {x : ℝ} (boundary : |x| = 1) :
    ¬∃ s, Tendsto (fun n => ∑ k ∈ Finset.range (n+1), x^(k+1)) atTop (𝓝 s) := by
  rintro ⟨s, limit⟩
  have vanishes := (termsVanish (a := fun k => x^(k+1)) limit).abs
  simpa [abs_pow, boundary] using vanishes
abbrev GeometricEndpointDivergence := @p135_l20

-- 135:25-38 Uniform convergence of ordered partial sums.
def definition_3_6_9 (terms : ℕ → X → ℝ) (f : X → ℝ) :=
  TendstoUniformly (partialSum terms) f atTop
abbrev UniformSeries := @definition_3_6_9

-- 135:39-47 Continuous terms and uniform convergence imply continuity of the sum.
theorem corollary_3_6_10 [MetricSpace X] {terms : ℕ → X → ℝ} {f : X → ℝ}
    (regular : ∀ k, Continuous (terms k)) (uniform : definition_3_6_9 terms f) :
    Continuous f := theorem_3_6_5 (fun n => continuous_finsetSum _ fun k _ => regular k) uniform
abbrev ContinuousSeriesLimit := @corollary_3_6_10

-- 135:48-136:2 The geometric boundary jump gives a nonuniform series starting at zero.
theorem example_3_6_11 :
    let terms := fun n : ℕ => fun x : ℝ => x*(1-x)^n
    let target := fun x : ℝ => if x = 0 then (0 : ℝ) else 1
    (∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun n => terms n x) (target x)) ∧
    ¬TendstoUniformlyOn (partialSum terms) target atTop (Icc 0 1) := by
  intro terms target
  constructor
  · intro x inside
    rcases inside.1.eq_or_lt with rfl | positive
    · simp [target, terms]
    have small : |1-x| < 1 := by rw [abs_of_nonneg (sub_nonneg.mpr inside.2)]; linarith
    simpa [terms, target, positive.ne', mul_inv_cancel₀] using
      (hasSum_geometric_of_abs_lt_one small).mul_left x
  intro uniform
  have regular := uniform.continuousOn (Frequently.of_forall fun n => by
    unfold partialSum terms; fun_prop)
  have limit : Tendsto target (𝓝[Ioo 0 1] 0) (𝓝 (target 0)) :=
    (regular 0 (by simp)).mono Ioo_subset_Icc_self
  haveI : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  have other : Tendsto target (𝓝[Ioo 0 1] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x inside =>
      (if_neg inside.1.ne').symm)
  simpa [target] using tendsto_nhds_unique limit other
abbrev GeometricJumpSeries := example_3_6_11

-- 136:5-34 The summable majorant test gives a uniform series and absolute convergence.
theorem theorem_3_6_12 {terms : ℕ → X → ℝ} {M : ℕ → ℝ} (finite : Summable M)
    (bound : ∀ n x, |terms n x| ≤ M n) :
    definition_3_6_9 terms (fun x => ∑' n, terms n x) ∧ ∀ x, Summable (fun n => terms n x) := by
  have control : ∀ n x, ‖terms n x‖ ≤ M n := by simpa [Real.norm_eq_abs]
  exact ⟨fun V member => (tendsto_add_atTop_nat 1).eventually
    (tendstoUniformly_tsum_nat finite control V member),
    fun x => finite.of_norm_bounded (fun n => control n x)⟩
abbrev WeierstrassMajorant := @theorem_3_6_12

-- 136:35-58 The sine series with power decay above one has a continuous uniform sum.
theorem example_3_6_13_i {p : ℝ} (large : 1 < p) :
    let terms := fun n : ℕ => fun x : ℝ => sin ((n+1 : ℝ)*x) / (n+1 : ℝ)^p
    ∃ f, definition_3_6_9 terms f ∧ Continuous f := by
  intro terms
  have finite : Summable (fun n : ℕ => 1/(n+1 : ℝ)^p) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr large)
  have control (n : ℕ) (x : ℝ) : |terms n x| ≤ 1/(n+1 : ℝ)^p := by
    unfold terms
    rw [abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ)^p)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
  have uniform := (theorem_3_6_12 finite control).1
  exact ⟨_, uniform, corollary_3_6_10 (fun n => by unfold terms; fun_prop) uniform⟩
abbrev SinePowerDecay := @example_3_6_13_i

def translated (r : ℕ → ℝ) (n m : ℕ) (x : ℝ) := mass m * spike n (x - r m)
def forest (r : ℕ → ℝ) (n : ℕ) (x : ℝ) := ∑' m, translated r n m x

lemma translatedBounds (r : ℕ → ℝ) (n m : ℕ) (x : ℝ) : translated r n m x ∈ Icc 0 (mass m) :=
  ⟨mul_nonneg (massPositive _).le ((figure_3_2 n).2.1 _).1,
    mul_le_of_le_one_right (massPositive _).le ((figure_3_2 n).2.1 _).2⟩

-- 136:59-89 Each geometrically weighted superposition of translated triangles is continuous.
theorem example_3_6_13_ii_sum (r : ℕ → ℝ) (n : ℕ) :
    definition_3_6_9 (translated r n) (forest r n) ∧ Continuous (forest r n) ∧
      ∀ x, Summable (fun m => translated r n m x) := by
  have bound (m : ℕ) (x : ℝ) : |translated r n m x| ≤ mass m :=
    by rw [abs_of_nonneg (translatedBounds r n m x).1]; exact (translatedBounds r n m x).2
  obtain ⟨uniform, sums⟩ := theorem_3_6_12 massSum bound
  exact ⟨uniform, corollary_3_6_10 (fun m => continuous_const.mul
    ((figure_3_2 n).1.comp (continuous_id.sub continuous_const))) uniform, sums⟩
abbrev TranslatedTriangleSums := example_3_6_13_ii_sum

-- 136:88-137:13 The superpositions converge pointwise by domination.
theorem example_3_6_13_ii_limit (r : ℕ → ℝ) : definition_3_6_1 (forest r) (fun _ => 0) := by
  intro x
  have tends (m : ℕ) : Tendsto (fun n => translated r n m x) atTop (𝓝 0) := by
    simpa [translated] using (example_3_6_2_i.1 (x-r m)).const_mul (mass m)
  simpa [forest] using tendsto_tsum_of_dominated_convergence
    (f := fun n m => translated r n m x) (g := fun _ => 0) massSum tends
    (Eventually.of_forall fun n m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (translatedBounds r n m x).1]
      exact (translatedBounds r n m x).2)
abbrev PointwiseForestLimit := example_3_6_13_ii_limit

-- 137:14-14 Singleton intervals have uniform convergence.
theorem p137_l14_counterexample (r : ℕ → ℝ) (x : ℝ) :
    TendstoUniformlyOn (forest r) (fun _ => 0) atTop (Icc x x) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  filter_upwards [Metric.tendsto_nhds.mp (example_3_6_13_ii_limit r x) ε positive] with n small y inside
  rw [le_antisymm inside.2 inside.1, dist_comm]
  exact small
abbrev SingletonForestUniform := p137_l14_counterexample

-- 137:14-25 Every nonempty open interval has moving peaks of a fixed positive height.
-- `a < b` added because of Errata Vasudeva-009.
theorem example_3_6_13_ii {r : ℕ → ℝ} (dense : DenseRange r) {a b : ℝ} (order : a < b) :
    ¬TendstoUniformlyOn (forest r) (fun _ => 0) atTop (Ioo a b) := by
  intro uniform
  obtain ⟨_, ⟨m, rfl⟩, inside⟩ := (show Dense (range r) from dense).exists_between order
  have tends : Tendsto (fun n : ℕ => r m + 1/(n+1 : ℝ)) atTop (𝓝 (r m)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (r m)
  obtain ⟨n, bound, member⟩ := ((Metric.tendstoUniformlyOn_iff.mp uniform _
    (massPositive m)).and (tends.eventually (Ioo_mem_nhds inside.1 inside.2))).exists
  let t := r m + 1/(n+1 : ℝ)
  have single : translated r n m t = mass m := by
    simp only [translated, t, add_sub_cancel_left, (figure_3_2 n).2.2.1, mul_one]
  have lower : mass m ≤ forest r n t := single.ge.trans
    (((example_3_6_13_ii_sum r n).2.2 t).le_tsum m fun k _ => (translatedBounds r n k t).1)
  have small := bound t member
  rw [Real.dist_eq, zero_sub, abs_neg] at small
  exact small.not_ge (lower.trans (le_abs_self _))
abbrev NoLocalUniformForest := @example_3_6_13_ii

end Vasudeva.MetricSpaces.Chapter03
