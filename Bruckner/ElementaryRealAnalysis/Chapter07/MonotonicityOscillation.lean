import Bruckner.ElementaryRealAnalysis.Chapter07.Monotonicity
import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Tactic.NormNum

/-! Exercise 7.7.4. Positive slope at the center does not control nearby slopes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

def p459_l22 (x : ℝ) : ℝ := x / 2 + QuadraticSineWave x
abbrev TiltedQuadraticSineWave := p459_l22

theorem p459_l28 (x : ℝ) :
    QuadraticSineWave x = x ^ 2 * Real.sin x⁻¹ ∧
    TiltedQuadraticSineWave x = if x ≠ 0 then x / 2 + x ^ 2 * Real.sin x⁻¹ else 0 := by
  have he : QuadraticSineWave x = x ^ 2 * Real.sin x⁻¹ := by
    rw [QuadraticSineWave, example_7_17_function, one_div]
  refine ⟨he, ?_⟩
  rw [TiltedQuadraticSineWave, p459_l22, he]
  by_cases hx : x = 0 <;> simp [hx]

abbrev ReciprocalSineWaveAndTiltedWaveCases := p459_l28

theorem exercise_7_7_4_a :
    QuadraticSineWave 0 = 0 ∧ Differentiable ℝ QuadraticSineWave ∧
      HasDerivAt QuadraticSineWave 0 0 :=
  ⟨p443_l24.1, example_7_17.1, p443_l24.2.2⟩

abbrev QuadraticSineWaveDerivatives := exercise_7_7_4_a

theorem exercise_7_7_4_b :
    ¬ ContinuousAt (deriv QuadraticSineWave) 0 ∧
      ∀ U ∈ 𝓝 (0 : ℝ), (∃ x ∈ U, 0 < x ∧ deriv QuadraticSineWave x = 1) ∧
        ∃ y ∈ U, 0 < y ∧ deriv QuadraticSineWave y = -1 := by
  refine ⟨fun hc => (example_7_17.2 0).mp hc rfl, ?_⟩
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (p444_l06.1.eventually_mem (mem_nhdsWithin_of_mem_nhds hU))
  have hp (n : ℕ) : 0 < ReciprocalPiSample n :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) Real.pi_pos)
  refine ⟨⟨ReciprocalPiSample (2 * N), hN (2 * N) (by omega), hp _, ?_⟩,
    ReciprocalPiSample (2 * N + 1), hN (2 * N + 1) (by omega), hp _, ?_⟩
  · rw [(p444_l06.2 (2 * N)).2, pow_succ, pow_mul]
    norm_num [one_pow]
  · rw [(p444_l06.2 (2 * N + 1)).2, show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]
    norm_num [one_pow]

abbrev OppositeUnitSlopesArbitrarilyNearZero := exercise_7_7_4_b

private theorem tiltedSlope (x : ℝ) :
    HasDerivAt TiltedQuadraticSineWave (1 / 2 + deriv QuadraticSineWave x) x :=
  ((hasDerivAt_id' x).div_const 2).fun_add (exercise_7_7_4_a.2.1 x).hasDerivAt

theorem exercise_7_7_4_c (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) :
    (∃ x ∈ U, 0 < x ∧ 0 < deriv TiltedQuadraticSineWave x) ∧
    (∃ y ∈ U, 0 < y ∧ deriv TiltedQuadraticSineWave y < 0) := by
  obtain ⟨⟨x, hx, hx', he⟩, y, hy, hy', he'⟩ := exercise_7_7_4_b.2 U hU
  refine ⟨⟨x, hx, hx', ?_⟩, y, hy, hy', ?_⟩
  · rw [(tiltedSlope x).deriv, he]
    norm_num
  · rw [(tiltedSlope y).deriv, he']
    norm_num

abbrev BothDerivativeSignsInEveryNeighborhood := exercise_7_7_4_c

theorem exercise_7_7_4_d :
    TiltedQuadraticSineWave 0 = 0 ∧ HasDerivAt TiltedQuadraticSineWave (1 / 2) 0 ∧
      0 < deriv TiltedQuadraticSineWave 0 ∧
      ∀ U ∈ 𝓝 (0 : ℝ), ¬ StrictMonoOn TiltedQuadraticSineWave U := by
  have hd : HasDerivAt TiltedQuadraticSineWave (1 / 2) 0 := by
    simpa only [exercise_7_7_4_a.2.2.deriv, add_zero] using tiltedSlope 0
  refine ⟨by simp [TiltedQuadraticSineWave, p459_l22, exercise_7_7_4_a.1],
    hd, by rw [hd.deriv]; norm_num, ?_⟩
  intro U hU hm
  obtain ⟨y, hy, _, hn⟩ := (exercise_7_7_4_c (interior U) (interior_mem_nhds.mpr hU)).2
  have hp : 0 ≤ derivWithin TiltedQuadraticSineWave U y := hm.monotoneOn.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)] at hp
  exact hn.not_ge hp

abbrev PositiveHalfSlopeWithoutLocalIncrease := exercise_7_7_4_d

theorem p459_l19 :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ 0 < deriv f 0 ∧
      ∀ U ∈ 𝓝 (0 : ℝ), ¬ StrictMonoOn f U :=
  ⟨TiltedQuadraticSineWave, fun x => (tiltedSlope x).differentiableAt, exercise_7_7_4_d.2.2⟩

abbrev EverywhereDifferentiableCounterexampleToLocalIncrease := p459_l19

theorem exercise_7_7_4_e {F : ℝ → ℝ} {U : Set ℝ} {x₀ : ℝ} (hU : U ∈ 𝓝 x₀)
    (hd : DifferentiableOn ℝ F U) (hp : 0 < deriv F x₀) (hc : ContinuousAt (deriv F) x₀) :
    ∃ V ∈ 𝓝 x₀, StrictMonoOn F V := by
  have h : {x | 0 < deriv F x} ∈ 𝓝 x₀ :=
    hc.tendsto.eventually (eventually_gt_nhds hp)
  obtain ⟨a, b, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU h)
  refine ⟨Ioo a b, Ioo_mem_nhds hx.1 hx.2, strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (hd.continuousOn.mono fun _ ht => (hsub ht).1) ?_⟩
  exact fun _ ht => (hsub (interior_subset ht)).2

abbrev PositiveContinuousDerivativeGivesLocalIncrease := @exercise_7_7_4_e

theorem exercise_7_7_4_f :
    Differentiable ℝ TiltedQuadraticSineWave ∧ ¬ ContinuousAt (deriv TiltedQuadraticSineWave) 0 := by
  have hd : Differentiable ℝ TiltedQuadraticSineWave := fun x => (tiltedSlope x).differentiableAt
  refine ⟨hd, fun hc => ?_⟩
  obtain ⟨V, hV, hm⟩ := exercise_7_7_4_e univ_mem hd.differentiableOn exercise_7_7_4_d.2.2.1 hc
  exact exercise_7_7_4_d.2.2.2 V hV hm

abbrev TiltedWaveFailsDerivativeContinuity := exercise_7_7_4_f

end

end Bruckner.ElementaryRealAnalysis.Chapter07
