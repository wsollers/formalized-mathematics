import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Example 1.2.12 (PDF 27–28). All approaches to zero are punctured
unless a side is specified. Negative powers are reciprocals of natural powers. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Real
open scoped Topology

theorem example_1_2_12_rule (a L : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x)
    (hne : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hf0 : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg0 : Tendsto g (𝓝[≠] a) (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 L) :=
  HasDerivAt.lhopital_zero_nhdsNE hf hg hne hf0 hg0 hr

abbrev LHopitalZeroOverZero := example_1_2_12_rule

private theorem approach : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
  continuousWithinAt_id.tendsto

theorem example_1_2_12_affine :
    Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => 1 + x) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ Tendsto (fun x : ℝ => 1 + x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => x / (1 + x)) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => t) 1 x ∧ HasDerivAt (fun t : ℝ => 1 + t) 1 x) ∧
    Tendsto (fun x : ℝ => deriv (fun t : ℝ => t) x / deriv (fun t : ℝ => 1 + t) x)
      (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 + x) (𝓝[≠] 0) (𝓝 1) := by
    simpa using approach.const_add 1
  refine ⟨approach, h, fun h0 => one_ne_zero (tendsto_nhds_unique h h0), ?_,
    fun x => ⟨hasDerivAt_id' x, (hasDerivAt_id' x).const_add 1⟩, ?_⟩
  · simpa using! approach.div h one_ne_zero
  · apply tendsto_const_nhds.congr
    intro x
    rw [(hasDerivAt_id' x).deriv, ((hasDerivAt_id' x).const_add 1).deriv, div_one]

abbrev AffineDenominatorDoesNotVanish := example_1_2_12_affine

def example_1_2_12_numerator (x : ℝ) := x ^ 2 * sin ((x ^ 4)⁻¹)

abbrev OscillatoryNumerator := example_1_2_12_numerator

theorem example_1_2_12_derivative (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt example_1_2_12_numerator
      (2 * x * sin ((x ^ 4)⁻¹) - 4 * (x ^ 3)⁻¹ * cos ((x ^ 4)⁻¹)) x := by
  unfold example_1_2_12_numerator
  apply ((hasDerivAt_pow 2 x).fun_mul
    ((hasDerivAt_pow 4 x).fun_inv (pow_ne_zero _ hx)).sin).congr_deriv
  norm_num <;> field_simp <;> ring

abbrev OscillatoryNumeratorDerivative := example_1_2_12_derivative

private theorem squeezed (f : ℝ → ℝ) (hf : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun x => f x * sin ((x ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ hf
  intro x
  change |f x * sin ((x ^ 4)⁻¹)| ≤ |f x|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem example_1_2_12_squeeze :
    (∀ x : ℝ, - (2 * |x|) ≤ 2 * x * sin ((x ^ 4)⁻¹) ∧
      2 * x * sin ((x ^ 4)⁻¹) ≤ 2 * |x|) ∧
    Tendsto (fun x : ℝ => 2 * x * sin ((x ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto example_1_2_12_numerator (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨?_, squeezed _ (by simpa using approach.const_mul 2),
    squeezed (fun x => x ^ 2) (by simpa using approach.pow 2), approach⟩
  intro x
  apply abs_le.mp
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

abbrev SqueezedOscillatoryFactors := example_1_2_12_squeeze

theorem p027_l61_corrected :
    Tendsto (fun x : ℝ => (x ^ 3)⁻¹) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => (x ^ 3)⁻¹) (𝓝[<] 0) atBot ∧
    ¬ Tendsto (fun x : ℝ => (x ^ 3)⁻¹) (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun x : ℝ => x ^ 3) atTop atTop := tendsto_pow_atTop (by decide)
  have hr : Tendsto (fun x : ℝ => (x ^ 3)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, inv_pow] using h.comp tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun x : ℝ => (x ^ 3)⁻¹) (𝓝[<] 0) atBot := by
    have e := tendsto_neg_atTop_atBot.comp
      (h.comp (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero))
    apply e.congr
    intro x
    simp only [Function.comp_apply, ← inv_pow]
    ring
  exact ⟨hr, hl, fun h' => hl.not_tendsto disjoint_atBot_atTop
    (h'.mono_left (nhdsLT_le_nhdsNE 0))⟩

abbrev InverseCubeHasOppositeOneSidedLimits := p027_l61_corrected

theorem example_1_2_12_cos :
    ¬ Tendsto (fun x : ℝ => cos ((x ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
  intro h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hs := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht)
  have h0 := h.comp ((tendsto_inv_atTop_nhdsGT_zero.comp hs).mono_right
    (nhdsGT_le_nhdsNE 0))
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    apply h0.congr
    intro n
    have he : (√(√((n : ℝ) * (2 * π)))) ^ 4 = n * (2 * π) := by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    simp only [Function.comp_apply, inv_pow, inv_inv, he, Real.cos_nat_mul_two_pi]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

abbrev OscillatoryCosineDoesNotVanish := example_1_2_12_cos

theorem example_1_2_12_divergence (n : ℕ) (hn : 0 < n) (L : ℝ) :
    ¬ Tendsto (fun x : ℝ => 4 * (x ^ n)⁻¹ * cos ((x ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 L) ∧
    ¬ Tendsto (fun x : ℝ =>
      (2 * x * sin ((x ^ 4)⁻¹) - 4 * (x ^ n)⁻¹ * cos ((x ^ 4)⁻¹)) / 1)
      (𝓝[≠] 0) (𝓝 L) := by
  have bad (a : ℝ)
      (h : Tendsto (fun x : ℝ => 4 * (x ^ n)⁻¹ * cos ((x ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 a)) :
      False := by
    have hz := ((approach.pow n).div_const 4).mul h
    rw [zero_pow hn.ne', zero_div, zero_mul] at hz
    apply example_1_2_12_cos
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    field_simp <;> ring
  refine ⟨bad L, ?_⟩
  intro h
  apply bad (0 - L)
  simpa only [div_one, sub_sub_cancel] using example_1_2_12_squeeze.2.1.sub h

abbrev SingularTermAndDerivativeExpressionDiverge := example_1_2_12_divergence

theorem p027_l64_counterexample :
    deriv example_1_2_12_numerator 2 ≠
      2 * 2 * sin (((2 : ℝ) ^ 4)⁻¹) - 4 * ((2 : ℝ) ^ 2)⁻¹ * cos ((2 ^ 4)⁻¹) := by
  rw [(example_1_2_12_derivative 2 (by norm_num)).deriv]
  have hp : 0 < cos (((2 : ℝ) ^ 4)⁻¹) :=
    Real.cos_pos_of_mem_Ioo ⟨by norm_num <;> linarith [Real.pi_gt_three],
      by norm_num <;> linarith [Real.pi_gt_three]⟩
  norm_num at hp ⊢
  intro h
  linarith

abbrev InverseSquareIsNotTheDerivativeTerm := p027_l64_counterexample

theorem example_1_2_12 :
    (∀ᶠ x in 𝓝[≠] (0 : ℝ), example_1_2_12_numerator x / x = x * sin ((x ^ 4)⁻¹)) ∧
    Tendsto (fun x => example_1_2_12_numerator x / x) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ L : ℝ, ¬ Tendsto (fun x =>
      deriv example_1_2_12_numerator x / deriv (fun t : ℝ => t) x) (𝓝[≠] 0) (𝓝 L)) ∧
    (∀ L : ℝ, ¬ Tendsto (fun x : ℝ =>
      (2 * x * sin ((x ^ 4)⁻¹) - 4 * (x ^ 2)⁻¹ * cos ((x ^ 4)⁻¹)) / 1)
      (𝓝[≠] 0) (𝓝 L)) := by
  have e : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      example_1_2_12_numerator x / x = x * sin ((x ^ 4)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    unfold example_1_2_12_numerator
    field_simp <;> ring
  refine ⟨e, (squeezed _ approach).congr' (EventuallyEq.symm e), ?_,
    fun L => (example_1_2_12_divergence 2 (by decide) L).2⟩
  intro L h
  apply (example_1_2_12_divergence 3 (by decide) L).2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(example_1_2_12_derivative x hx).deriv, (hasDerivAt_id' x).deriv]

abbrev QuotientConvergesDespiteDerivativeRatioDivergence := example_1_2_12

end

end Tao.Analysis1.Chapter01
