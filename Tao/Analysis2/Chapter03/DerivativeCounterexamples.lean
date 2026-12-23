import Tao.Analysis2.Chapter03.SupNorm
import Tao.Analysis2.Chapter03.UniformIntegration
import Tao.Analysis1.Chapter10.Differentiation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §3.7. Uniform convergence alone gives neither derivative conclusion (PDF 69). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter10

abbrev fullPeriod := Icc 0 (2 * Real.pi)
def sineWave (n : ℕ) (x : ℝ) := (Real.sqrt n)⁻¹ * Real.sin (n*x)
def waveDerivative (n : ℕ) (x : ℝ) := Real.sqrt n * Real.cos (n*x)

theorem sineWaveBound (n : ℕ) (x : ℝ) : |sineWave n x| ≤ (Real.sqrt n)⁻¹ := by
  rw [sineWave,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem p069_l23 (n : ℕ) :
    BoundedRangeIn RealDistance (fun x : fullPeriod => sineWave n x) ∧
    SupNorm (fun x : fullPeriod => sineWave n x) ≤ (Real.sqrt n)⁻¹ :=
  ⟨boundedByConstant (M := (Real.sqrt n)⁻¹) (by positivity) fun x => sineWaveBound n x,
    supNormLe (by positivity) fun x => sineWaveBound n x⟩

abbrev SineWaveUniformBound := p069_l23

theorem p069_l25 : UniformOnSet fullPeriod sineWave (fun _ => 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨N+1,by omega,fun n hn x => ?_⟩
  change |sineWave n x - 0| < ε
  rw [sub_zero]
  exact (sineWaveBound n x).trans_lt (hN n (by omega))

abbrev SineWavesVanishUniformly := p069_l25

theorem p069_l26 (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (sineWave n) (waveDerivative n x) x := by
  have h : HasDerivAt (fun y : ℝ => n*y) (n : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
  apply (h.sin.const_mul (Real.sqrt n)⁻¹).congr_deriv
  rw [waveDerivative]
  have hp : 0 < Real.sqrt (n : ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]

abbrev SineWaveDerivative := p069_l26

theorem p069_l28 :
    (∀ n, |waveDerivative n 0 - 0| = Real.sqrt n) ∧
    (¬ PointwiseIn RealDistance (fun n (x : fullPeriod) => waveDerivative n x) (fun _ => 0)) ∧
    (¬ UniformOnSet fullPeriod waveDerivative (fun _ => 0)) ∧
    (∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x) := by
  have h (n) : |waveDerivative n 0 - 0| = Real.sqrt n := by
    simp [waveDerivative,abs_of_nonneg (Real.sqrt_nonneg _)]
  have bad : ¬ PointwiseIn RealDistance (fun n (x : fullPeriod) => waveDerivative n x)
      (fun _ => 0) := by
    intro hc
    obtain ⟨N,hN,hb⟩ := hc ⟨0,le_rfl,by positivity⟩ (1/2) (by norm_num)
    have he : |waveDerivative N 0 - 0| ≤ 1/2 := hb N le_rfl
    rw [h] at he
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),Real.sqrt_nonneg (N : ℝ)]
  exact ⟨h,bad,fun hu => bad (exercise_3_2_2_a example_1_1_4 hu),
    fun x => hasDerivAt_const x 0⟩

abbrev DerivativesFailEvenAtZero := p069_l28

def roundedCorner (n : ℕ) (x : ℝ) := Real.sqrt (1/(n : ℝ)^2 + x^2)

theorem p069_l38 (n : ℕ) (hn : 0 < n) : Differentiable ℝ (roundedCorner n) := by
  apply (differentiable_const _ |>.add (differentiable_id.pow 2)).sqrt
  intro x
  change 1/(n : ℝ)^2 + x^2 ≠ 0
  positivity

abbrev RoundedCornerDifferentiable := p069_l38

theorem p069_l44 (n : ℕ) (x : ℝ) :
    |x| ≤ roundedCorner n x ∧ roundedCorner n x ≤ |x| + 1 / n := by
  have hs := Real.sq_sqrt (show 0 ≤ 1/(n : ℝ)^2 + x^2 by positivity)
  have hp : 0 ≤ Real.sqrt (1/(n : ℝ)^2 + x^2) := Real.sqrt_nonneg _
  have he : 1/(n : ℝ)^2 = (1/(n : ℝ))^2 := by rw [div_pow,one_pow]
  unfold roundedCorner
  constructor
  · nlinarith [sq_abs x,sq_nonneg (1 / (n : ℝ))]
  · nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) (show 0 ≤ 1/(n : ℝ) by positivity),
      abs_nonneg x,show 0 ≤ 1/(n : ℝ) by positivity]

abbrev RoundedCornerBounds := p069_l44

theorem p069_l46 :
    UniformOnSet (Icc (-1) 1) roundedCorner (fun x => |x|) ∧
    ¬ DifferentiableHere (Icc (-1) 1) (fun x => |x|) 0 := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N+1,by omega,fun n hn x => ?_⟩
    change |roundedCorner n x - abs (x : ℝ)| < ε
    obtain ⟨hl,hu⟩ := p069_l44 n x
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_le_iff_le_add'.mpr hu).trans_lt (hN n (by omega))
  · rintro ⟨L,hL⟩
    exact example_10_1_6 ⟨L,wholeD.mpr ((withinD hL).hasDerivAt (Icc_mem_nhds
      (by norm_num) (by norm_num)))⟩

abbrev UniformLimitWithCorner := p069_l46

end

end Tao.Analysis2.Chapter03
