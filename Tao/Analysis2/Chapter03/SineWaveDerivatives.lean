import Tao.Analysis2.Chapter03.SupNorm
import Tao.Analysis2.Chapter03.UniformIntegralBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §3.7. The sine waves converge uniformly while their derivatives fail even at zero (PDF 69). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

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
  have inner : HasDerivAt (fun y : ℝ => n*y) (n : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
  have root : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have coefficient : (Real.sqrt (n : ℝ))⁻¹ * n = Real.sqrt (n : ℝ) := by
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  apply (inner.sin.const_mul (Real.sqrt n)⁻¹).congr_deriv
  rw [waveDerivative, mul_comm (Real.cos _), ← mul_assoc, coefficient]

/-- Restrict the derivative to the given period, including its endpoints. -/
lemma sineWaveDerivativeOnPeriod (n : ℕ) (hn : 0 < n) (x : fullPeriod) :
    HasDerivWithinAt (sineWave n) (waveDerivative n x) fullPeriod x :=
  (p069_l26 n hn x).hasDerivWithinAt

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

end

end Tao.Analysis2.Chapter03
