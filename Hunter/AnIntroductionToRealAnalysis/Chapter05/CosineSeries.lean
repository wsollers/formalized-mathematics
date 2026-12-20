import Hunter.AnIntroductionToRealAnalysis.Chapter05.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set
open scoped Real

def mode (k : ℕ) (x : ℝ) := (1 / 2 : ℝ) ^ k * Real.cos (3 ^ k * x)
def highMode (k : ℕ) := mode (k + 1)

theorem p072_l31 :
    (∀ i x, |highMode i x| ≤ 1 / 2 ^ (i + 1 : ℕ)) ∧
    Tendsto (scalarPrefixes (fun i => 1 / 2 ^ (i + 1))) atTop (𝓝 1) := by
  constructor
  · intro i x
    rw [highMode, mode, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (i + 1)),
      div_pow, one_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).tendsto_sum_nat
    have h' := (h.comp (tendsto_add_atTop_nat 1)).sub_const 1
    norm_num [Function.comp_def, Finset.sum_range_succ', div_pow] at h'
    unfold scalarPrefixes
    simpa [one_div] using h'

abbrev LacunaryMajorant := p072_l31

lemma highModeSum : ∃ f, uniformSum highMode f univ :=
  theorem_5_22 (M := fun i => 1 / 2 ^ (i + 1)) (fun i => by positivity)
    (fun i x _ => p072_l31.1 i x) ⟨_, p072_l31.2⟩

def tailWave := highModeSum.choose
def fullWave (x : ℝ) := Real.cos x + tailWave x

theorem example_5_24 : uniformSum highMode tailWave univ ∧ Continuous tailWave := by
  have hu : uniformSum highMode tailWave univ := highModeSum.choose_spec
  refine ⟨hu, continuousOn_univ.mp (theorem_5_16 ?_ hu)⟩
  intro n
  unfold Prefix p069_l33 highMode mode
  exact (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn

abbrev ContinuousCosineSeriesLimit := example_5_24

theorem p072_l51 :
    (∀ i x, HasDerivAt (highMode i)
      (-((3 / 2 : ℝ) ^ (i + 1)) * Real.sin (3 ^ (i + 1) * x)) x) ∧
    Tendsto (fun i : ℕ => (3 / 2 : ℝ) ^ (i + 1)) atTop atTop := by
  refine ⟨fun i x => ?_, (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3/2)).comp
    (tendsto_add_atTop_nat 1)⟩
  apply ((((hasDerivAt_id' x).const_mul ((3 : ℝ) ^ (i + 1))).cos).const_mul
    ((1 / 2 : ℝ) ^ (i + 1))).congr_deriv
  rw [div_pow, div_pow, one_pow]
  ring

abbrev FormalDerivativeModes := p072_l51

lemma mode_shift (n : ℕ) (x : ℝ) :
    Prefix mode (n + 1) x = Prefix highMode n x + Real.cos x := by
  simp only [Prefix, p069_l33, Finset.sum_range_succ', highMode, mode, pow_zero, one_mul]

theorem p072_l21 :
    uniformSum mode fullWave univ ∧ Continuous fullWave ∧
    Function.Periodic fullWave (2 * π) ∧ ∀ x, fullWave x = Real.cos x + tailWave x := by
  have hu : uniformSum mode fullWave univ := by
    apply (definition_5_19 _ _ _).2.mpr
    apply uniform_errors.mpr
    intro ε he
    filter_upwards [uniform_errors.mp example_5_24.1 ε he] with n hn x hx
    rw [mode_shift, fullWave, add_comm (Real.cos x), add_sub_add_right_eq_sub]
    exact hn x hx
  refine ⟨hu, Real.continuous_cos.add example_5_24.2, fun x => ?_, fun _ => rfl⟩
  have e (k : ℕ) : mode k (x + 2 * π) = mode k x := by
    rw [mode, mode, mul_add]
    have h := Real.cos_add_nat_mul_two_pi (3 ^ k * x) (3 ^ k)
    push_cast at h
    rw [h]
  have hp := hu.tendsto_at (mem_univ x)
  apply tendsto_nhds_unique (hu.tendsto_at (mem_univ (x + 2 * π)))
  exact hp.congr fun n => by simp only [Prefix, p069_l33, e]

abbrev PeriodicFullCosineSeries := p072_l21

theorem p073_l34 (x : ℝ) :
    tailWave x = 1 / 2 * fullWave (3 * x) ∧
    fullWave x = Real.cos x + 1 / 2 * fullWave (3 * x) := by
  have e (k : ℕ) : highMode k x = 1 / 2 * mode k (3 * x) := by
    rw [highMode, mode, mode, pow_succ, pow_succ, mul_assoc ((3 : ℝ) ^ k)]
    ring
  have h : tailWave x = 1 / 2 * fullWave (3 * x) := by
    apply tendsto_nhds_unique (example_5_24.1.tendsto_at (mem_univ x))
    apply ((p072_l21.1.tendsto_at (mem_univ (3 * x))).const_mul (1 / 2 : ℝ)).congr
    intro n
    simp only [Prefix, p069_l33, e, Finset.mul_sum]
  exact ⟨h, congrArg (Real.cos x + ·) h⟩

abbrev ExactLacunaryScaling := p073_l34

end Hunter.AnIntroductionToRealAnalysis.Chapter05
