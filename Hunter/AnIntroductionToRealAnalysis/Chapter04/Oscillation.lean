import Hunter.AnIntroductionToRealAnalysis.Chapter04.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology Chapter02 Chapter03
open scoped Real

lemma cubeStrict : StrictMono (fun x : ℝ => x ^ 3) :=
  (show Odd 3 from ⟨1, rfl⟩).strictMono_pow

lemma cubeOnto : Function.Surjective (fun x : ℝ => x ^ 3) := by
  intro y
  let t := |y| + 1
  have ht : 1 ≤ t := by unfold t; linarith [abs_nonneg y]
  have hu : t ≤ t ^ 3 := by
    have := pow_le_pow_right₀ ht (show 1 ≤ (3 : ℕ) by decide)
    simpa using this
  have h : y ∈ Icc ((-t) ^ 3) (t ^ 3) := by
    have hv : |y| ≤ t ^ 3 := by dsimp [t] at *; linarith
    rw [show (-t) ^ 3 = -(t ^ 3) by ring]
    exact abs_le.mp hv
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -t ≤ t by linarith)
    (f := fun x : ℝ => x ^ 3) (continuous_id.pow 3).continuousOn h
  exact ⟨x, hx⟩

def cubeIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ cubeStrict cubeOnto
def cubeRoot (y : ℝ) : ℝ := cubeIso.symm y

lemma cube_root (y : ℝ) : cubeRoot y ^ 3 = y := cubeIso.apply_symm_apply _
lemma root_cube (x : ℝ) : cubeRoot (x ^ 3) = x := cubeIso.symm_apply_apply _
lemma root_zero : cubeRoot 0 = 0 := by simpa using root_cube 0
lemma root_continuous : Continuous cubeRoot := cubeIso.symm.continuous

theorem p045_l80 (u v : ℝ) :
    u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring

abbrev FactorCubicDifference := p045_l80

theorem example_4_7 :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt cubeRoot (1 / (3 * cubeRoot x ^ 2)) x) ∧
    ¬ DifferentiableAt ℝ cubeRoot 0 ∧
    Tendsto (quotient cubeRoot 0) (𝓝[≠] 0) atTop := by
  have hn (x : ℝ) (hx : x ≠ 0) : cubeRoot x ≠ 0 := by
    intro h
    exact hx (by simpa [h] using (cube_root x).symm)
  have hq : Tendsto (quotient cubeRoot 0) (𝓝[≠] 0) atTop := by
    have hs : Tendsto cubeRoot (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall hn⟩
      simpa [root_zero] using (root_continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have ht := example_2_14.1
    rw [punctured_line] at ht
    apply (ht.comp hs).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := hx
    simp only [Function.comp_apply, quotient, zero_add, root_zero, sub_zero]
    rw [div_eq_div_iff (pow_ne_zero 2 (hn x h)) h]
    calc
      1 * x = cubeRoot x ^ 3 := by rw [one_mul, cube_root]
      _ = cubeRoot x * cubeRoot x ^ 2 := by ring
  refine ⟨?_, fun h => not_tendsto_nhds_of_tendsto_atTop hq _
    ((definition_4_1 _ _ _).mp h.hasDerivAt), hq⟩
  intro x hx
  have hd : HasDerivAt (fun y : ℝ => y ^ 3) (3 * cubeRoot x ^ 2) (cubeRoot x) := by
    simpa using hasDerivAt_pow 3 (cubeRoot x)
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse root_continuous.continuousAt hd
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hn x hx))) (Eventually.of_forall cube_root)

abbrev SignedCubeRootDerivative := example_4_7

lemma waveDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt wave (Real.cos (1 / x) * (-1 / x ^ 2)) x :=
  (example_4_4.1 x hx).sin

theorem example_4_8 :
    (∀ x : ℝ, x ≠ 0 →
      HasDerivAt dampedWave (Real.sin (1 / x) - 1 / x * Real.cos (1 / x)) x) ∧
    ¬ DifferentiableAt ℝ dampedWave 0 := by
  constructor
  · intro x hx
    apply ((hasDerivAt_id' x).mul (waveDeriv hx)).congr_deriv
    unfold wave
    field_simp
    <;> ring
  · intro h
    have ht := (definition_4_1 _ _ _).mp h.hasDerivAt
    apply example_2_8
    rw [punctured_line]
    refine ⟨_, ht.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [quotient, dampedWave, show x ≠ 0 from hx]

abbrev FirstOrderOscillation := example_4_8

def ripple (x : ℝ) := x ^ 2 * wave x

theorem p046_l35 (x : ℝ) : -x ^ 2 ≤ ripple x ∧ ripple x ≤ x ^ 2 := by
  rw [← abs_le, ripple, abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

abbrev ParabolicEnvelope := p046_l35

theorem example_4_9 :
    HasDerivAt ripple 0 0 ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt ripple
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x) ∧ Differentiable ℝ ripple := by
  have hz : HasDerivAt ripple 0 0 := by
    rw [definition_4_1]
    have h0 := example_3_12.2.2.tendsto 0
    rw [example_3_12.1] at h0
    have ht : Tendsto dampedWave (𝓝[≠] 0) (𝓝 0) := h0.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h ≠ 0 := hh
    simp [dampedWave, quotient, ripple]
    <;> field_simp
    <;> ring
  have hd (x : ℝ) (hx : x ≠ 0) : HasDerivAt ripple
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    apply ((example_4_2 x).mul (waveDeriv hx)).congr_deriv
    unfold wave
    field_simp
    <;> ring
  refine ⟨hz, hd, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x; exact hz.differentiableAt
  · exact (hd x hx).differentiableAt

abbrev SecondOrderOscillation := example_4_9

lemma rippleSample {θ : ℝ} (hθ : 0 ≤ θ) (hs : Real.sin θ = 0) (i : ℕ) :
    deriv ripple (sample θ i) = -Real.cos θ := by
  have hx : sample θ i ≠ 0 := ((p018_l04 hθ).1.1 i).2
  have hc : Real.cos (1 / sample θ i) = Real.cos θ := by
    have he : phase θ i = θ + ((i + 1 : ℕ) : ℝ) * (2 * π) := by
      rw [phase, Chapter01.counting, Nat.cast_add, Nat.cast_one, mul_comm (2 * π)]
    simp only [sample, one_div, inv_inv, he, Real.cos_add_nat_mul_two_pi]
  rw [(example_4_9.2.1 _ hx).deriv, hc]
  change 2 * _ * wave _ - _ = _
  rw [wave_sample, hs, mul_zero, zero_sub]

theorem p047_l23 :
    (¬ ∃ L, Tendsto (deriv ripple) (𝓝[≠] 0) (𝓝 L)) ∧ ¬ ContinuousAt (deriv ripple) 0 := by
  have h : ¬ ∃ L, Tendsto (deriv ripple) (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have eq (θ : ℝ) (hθ : 0 ≤ θ) (hs : Real.sin θ = 0) : L = -Real.cos θ :=
      tendsto_nhds_unique
        (hL.comp ((sample_tendsto θ).mono_right (nhdsGT_le_nhdsNE 0)))
        (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (rippleSample hθ hs i).symm))
    have := (eq 0 le_rfl Real.sin_zero).symm.trans (eq π Real.pi_pos.le Real.sin_pi)
    norm_num at this
  exact ⟨h, fun hc => h ⟨_, hc.continuousWithinAt⟩⟩

abbrev DerivativeWithoutPuncturedLimit := p047_l23

end Hunter.AnIntroductionToRealAnalysis.Chapter04
