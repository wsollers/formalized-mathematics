import Lebl.BasicAnalysis2.Chapter09.Leibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Real intervalIntegral Lebl.BasicAnalysis1.Chapter05
open scoped Topology

def spike (x y : ℝ) := x*y^3/(x^2+y^2)^2
def spikeD (x y : ℝ) := x*y^2*(3*x^2-y^2)/(x^2+y^2)^3

theorem exercise_9_1_6_a :
    (∀ y, Has (fun x => spike x y) 0 1 (y/(2*(y^2+1)))) ∧
    (∀ y, HasDerivAt (SliceIntegral 0 1 spike) ((1-y^2)/(2*(y^2+1)^2)) y) ∧
    Continuous (fun y : ℝ => (1-y^2)/(2*(y^2+1)^2)) := by
  have h (y : ℝ) : Has (fun x => spike x y) 0 1 (y/(2*(y^2+1))) := by
    by_cases hy : y = 0
    · subst y; simpa [spike] using (example_5_1_11 (show (0:ℝ) ≤ 1 by norm_num) 0)
    have p (x : ℝ) : 0 < x^2+y^2 := by positivity
    have c : Continuous (fun x => spike x y) :=
      Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero _ (p x).ne'
    refine ⟨lemma_5_2_7 zero_le_one c.continuousOn,?_⟩
    rw [everywhere (F := fun x => -y^3/(2*(x^2+y^2))) c ?_]
    · have : 0 < y^2+1 := by positivity
      norm_num; field_simp; ring
    intro t
    convert! (hasDerivAt_const t (-y^3)).div ((((hasDerivAt_id' t).pow 2).add_const (y^2)).const_mul 2)
      (mul_ne_zero two_ne_zero (p t).ne') using 1
    unfold spike; simp only [Pi.pow_apply]; field_simp [(p t).ne']; ring
  refine ⟨h,?_,Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity⟩
  rw [show SliceIntegral 0 1 spike = fun y => y/(2*(y^2+1)) from funext fun y => (h y).2]
  intro y
  have : 0 < y^2+1 := by positivity
  convert! (hasDerivAt_id' y).div ((((hasDerivAt_id' y).pow 2).add_const 1).const_mul 2)
    (show 2*(y^2+1) ≠ 0 by positivity) using 1
  simp only [Pi.pow_apply]
  field_simp; ring
abbrev RationalSpikeIntegral := exercise_9_1_6_a -- 69:3-30 Evaluate every section by a rational primitive and differentiate its smooth integral.

theorem exercise_9_1_6_b (x y : ℝ) : HasDerivAt (spike x) (spikeD x y) y := by
  by_cases hx : x = 0
  · subst x; unfold spike; simpa [spikeD] using hasDerivAt_const y (0:ℝ)
  have p : 0 < x^2+y^2 := by positivity
  convert! (((hasDerivAt_id' y).pow 3).const_mul x).div
    ((((hasDerivAt_id' y).pow 2).const_add (x^2)).pow 2) (pow_ne_zero _ p.ne') using 1
  unfold spikeD; simp only [Pi.pow_apply]; field_simp; ring
abbrev RationalSpikePartial := exercise_9_1_6_b -- 69:31-32 The zero section and the quotient rule give a partial even at the singularity.

theorem exercise_9_1_6_c :
    (∀ y, RI (fun x => spikeD x y) 0 1) ∧
    deriv (SliceIntegral 0 1 spike) 0 ≠ SliceIntegral 0 1 spikeD 0 := by
  constructor
  · intro y
    apply lemma_5_2_7 zero_le_one
    by_cases h : y = 0
    · simp [h,spikeD,continuousOn_const]
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun x => pow_ne_zero 3 (show x^2+y^2 ≠ 0 by positivity))).continuousOn
  · rw [(exercise_9_1_6_a.2.1 0).deriv]
    norm_num [SliceIntegral,p065_l07,spikeD,(example_5_1_11 (show (0:ℝ) ≤ 1 by norm_num) 0).2]
abbrev IntegrableButNotInterchangeable := exercise_9_1_6_c -- 69:33-45 Every partial section integrates, but at zero the integral is zero and the derivative is one half.

theorem p065_l24 : ∃ f g : ℝ → ℝ → ℝ, (∀ y, RI (fun x => f x y) 0 1) ∧
    (∀ x y, HasDerivAt (f x) (g x y) y) ∧ (∀ y, RI (fun x => g x y) 0 1) ∧
    DifferentiableAt ℝ (SliceIntegral 0 1 f) 0 ∧
    deriv (SliceIntegral 0 1 f) 0 ≠ SliceIntegral 0 1 g 0 :=
  ⟨spike,spikeD,fun y => (exercise_9_1_6_a.1 y).1,exercise_9_1_6_b,exercise_9_1_6_c.1,
    (exercise_9_1_6_a.2.1 0).differentiableAt,exercise_9_1_6_c.2⟩
abbrev FailureOfLeibniz := p065_l24 -- 65:15-30 Existence of both integrals and the derivative does not imply commutation.

def wave (x y : ℝ) := x*sin (y/(x^2+y^2))
def waveD (x y : ℝ) := x*cos (y/(x^2+y^2))*(x^2-y^2)/(x^2+y^2)^2

theorem exercise_9_1_7_a : Continuous (Function.uncurry wave) ∧
    ∀ y, RI (fun x => wave x y) 0 1 := by
  suffices c : Continuous (Function.uncurry wave) from
    ⟨c,fun _ => lemma_5_2_7 zero_le_one (c.comp (continuous_id.prodMk continuous_const)).continuousOn⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε,he,fun z hz => ?_⟩
    simp only [Function.uncurry,wave,zero_mul,Real.dist_eq,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_lt
      (by simpa [Real.dist_eq] using (le_max_left (dist z.1 0) (dist z.2 y)).trans_lt hz)
  unfold Function.uncurry wave
  fun_prop (disch := dsimp <;> positivity)
abbrev ContinuousOscillatoryKernel := exercise_9_1_7_a -- 69:46-62 The first coordinate bounds the oscillatory kernel near its singular point.

private theorem axisValue (x : ℝ) : waveD x 0 = x⁻¹ := by
  by_cases h : x = 0
  · simp [h,waveD]
  simp [waveD]; field_simp

theorem exercise_9_1_7_b : (∀ x y, HasDerivAt (wave x) (waveD x y) y) ∧
    ¬ContinuousAt (Function.uncurry waveD) (0,0) := by
  constructor
  · intro x y
    by_cases h : x = 0
    · subst x; unfold wave; simpa [waveD] using hasDerivAt_const y (0:ℝ)
    have p : 0 < x^2+y^2 := by positivity
    convert! ((hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_add (x^2))
      p.ne').sin.const_mul x using 1
    unfold waveD; simp only [Pi.div_apply,Pi.pow_apply]; ring
  · intro h
    have k : ContinuousAt (fun x : ℝ => waveD x 0) 0 :=
      h.comp (f := fun x : ℝ => (x,0)) (continuousAt_id.prodMk continuousAt_const)
    simp only [axisValue] at k
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero _
      (k.tendsto.mono_left nhdsWithin_le_nhds)
abbrev DiscontinuousOscillatoryPartial := exercise_9_1_7_b -- 69:63-64 The everywhere existing partial restricts to the reciprocal on the punctured horizontal axis.

theorem exercise_9_1_7_c : ¬RI (fun x => waveD x 0) 0 1 ∧
    Tendsto (fun h => area (fun x => waveD x 0) h 1) (𝓝[>] 0) atTop := by
  simp only [axisValue]
  constructor
  · intro i
    obtain ⟨_,B,H⟩ := i.2.1
    obtain ⟨x,hx,h1,hB⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).and
        (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop B)))).exists
    exact hB.not_ge (H x ⟨le_of_lt hx,le_of_lt h1⟩).2
  · apply (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hp hi
    have e : 0 < h := hp
    rw [continuousBridge (le_of_lt hi) (show ContinuousOn (fun t : ℝ => t⁻¹) (Icc h 1) from continuousOn_id.inv₀ fun t ht => (e.trans_le ht.1).ne'),
      integral_inv_of_pos e zero_lt_one]
    simp
abbrev DivergentPartialIntegral := exercise_9_1_7_c -- 69:65-76 The reciprocal is unbounded and even the right-truncated integrals diverge to infinity.

end Lebl.BasicAnalysis2.Chapter09
