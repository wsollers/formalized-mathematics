import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobal
import Bruckner.ElementaryRealAnalysis.Chapter07.DiniCore
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-! Examples 7.25, 7.28 and Exercises 7.8.1(b,c). Exact recurring phases
give sharp bounds on each side. The modulus in Example 7.28 also creates
corners at the nonzero roots of the cosine, contrary to PDF 463:11. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real
open scoped Topology

noncomputable section

def example_7_25_function (x : ℝ) : ℝ := |x| * |cos x⁻¹|
abbrev DiniCosineWave := example_7_25_function

theorem figure_7_9 (x : ℝ) :
    DiniCosineWave x = |x * cos x⁻¹| ∧ DiniCosineWave x ∈ Icc (0 : ℝ) |x| := by
  exact ⟨(abs_mul _ _).symm, mul_nonneg (abs_nonneg _) (abs_nonneg _),
    mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)⟩

abbrev AbsoluteCosineWaveAndItsEnvelope := figure_7_9

theorem p460_l50 :
    (∀ x : ℝ, |cos x⁻¹| ≤ 1) ∧ DiniCosineWave 0 = 0 ∧
    Tendsto DiniCosineWave (𝓝[≠] 0) (𝓝 0) ∧ Continuous DiniCosineWave := by
  have h₀ : DiniCosineWave 0 = 0 := by simp [DiniCosineWave, example_7_25_function]
  have hc : Continuous DiniCosineWave := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine Chapter05.exercise_5_4_25 (f := abs) (g := fun y => |cos y⁻¹|)
        abs_zero continuous_id.abs.continuousAt ?_
      exact ⟨univ, univ_mem, 1, fun y _ => by simpa only [abs_abs] using abs_cos_le_one y⁻¹⟩
    · have hi : ContinuousAt (fun y : ℝ => y⁻¹) x := continuousAt_id.inv₀ hx
      exact continuous_id.abs.continuousAt.mul (continuous_cos.continuousAt.comp' hi).abs
  refine ⟨fun _ => abs_cos_le_one _, h₀, ?_, hc⟩
  simpa only [h₀] using (hc.continuousAt (x := 0)).tendsto.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

abbrev CosineEnvelopeGivesGlobalContinuity := p460_l50

namespace DiniCore

private theorem phases (θ : ℝ) :
    (∃ᶠ y in 𝓝[>] (0 : ℝ), sin y⁻¹ = sin θ ∧ cos y⁻¹ = cos θ) ∧
    (∃ᶠ y in 𝓝[<] (0 : ℝ), sin y⁻¹ = sin θ ∧ cos y⁻¹ = cos θ) := by
  have hn : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h (a : ℝ) : Tendsto (fun n : ℕ => a + n * (2 * π)) atTop atTop :=
    tendsto_atTop_add_const_left _ a (hn.atTop_mul_const (mul_pos zero_lt_two pi_pos))
  constructor
  · apply (tendsto_inv_atTop_nhdsGT_zero.comp (h θ)).frequently
    exact Frequently.of_forall fun n => by
      constructor <;> simp only [Function.comp_apply, inv_inv, sin_add_nat_mul_two_pi,
        cos_add_nat_mul_two_pi]
  · have hl : Tendsto (fun n : ℕ => -(-θ + n * (2 * π))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (h (-θ))
    apply (tendsto_inv_atBot_nhdsLT_zero.comp hl).frequently
    exact Frequently.of_forall fun n => by
      constructor <;> simp only [Function.comp_apply, inv_inv, sin_neg, cos_neg,
        sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, neg_neg]

private theorem boundsFromHits {l : Filter ℝ} {q : ℝ → ℝ} {a b : ℝ}
    (hb : ∀ᶠ y in l, q y ∈ Icc a b)
    (h₁ : ∃ᶠ y in l, q y = b) (h₂ : ∃ᶠ y in l, q y = a) :
    limsup (fun y => (q y : EReal)) l = (b : EReal) ∧
    liminf (fun y => (q y : EReal)) l = (a : EReal) := by
  refine ⟨le_antisymm (limsup_le_of_le (h := hb.mono fun _ h => EReal.coe_le_coe_iff.mpr h.2))
      (le_limsup_of_frequently_le' ?_),
    le_antisymm (liminf_le_of_frequently_le' ?_)
      (le_liminf_of_le (h := hb.mono fun _ h => EReal.coe_le_coe_iff.mpr h.1))⟩
  · exact h₁.mono fun _ h => EReal.coe_le_coe_iff.mpr h.ge
  · exact h₂.mono fun _ h => EReal.coe_le_coe_iff.mpr h.le

end DiniCore

open DiniCore

theorem p461_l05 :
    ((∃ᶠ y in 𝓝[>] (0 : ℝ), |cos y⁻¹| = 1) ∧ (∃ᶠ y in 𝓝[<] (0 : ℝ), |cos y⁻¹| = 1)) ∧
    ((∃ᶠ y in 𝓝[>] (0 : ℝ), |cos y⁻¹| = 0) ∧ (∃ᶠ y in 𝓝[<] (0 : ℝ), |cos y⁻¹| = 0)) := by
  have h (θ : ℝ) :
      (∃ᶠ y in 𝓝[>] (0 : ℝ), |cos y⁻¹| = |cos θ|) ∧
      (∃ᶠ y in 𝓝[<] (0 : ℝ), |cos y⁻¹| = |cos θ|) :=
    ⟨(phases θ).1.mono fun _ hy => congrArg abs hy.2,
      (phases θ).2.mono fun _ hy => congrArg abs hy.2⟩
  exact ⟨by simpa only [cos_zero, abs_one] using h 0,
    by simpa only [cos_pi_div_two, abs_zero] using h (π / 2)⟩

abbrev BothExtremeCosineLevelsAccumulateOnBothSides := p461_l05

theorem p461_l23 :
    ((∃ᶠ y in 𝓝[>] (0 : ℝ), DiniCosineWave y = |y|) ∧
      (∃ᶠ y in 𝓝[<] (0 : ℝ), DiniCosineWave y = |y|)) ∧
    ((∃ᶠ y in 𝓝[>] (0 : ℝ), DiniCosineWave y = 0) ∧
      (∃ᶠ y in 𝓝[<] (0 : ℝ), DiniCosineWave y = 0)) := by
  have h₁ (y : ℝ) (h : |cos y⁻¹| = 1) : DiniCosineWave y = |y| := by
    rw [DiniCosineWave, example_7_25_function, h, mul_one]
  have h₀ (y : ℝ) (h : |cos y⁻¹| = 0) : DiniCosineWave y = 0 := by
    rw [DiniCosineWave, example_7_25_function, h, mul_zero]
  obtain ⟨⟨hr, hl⟩, hr', hl'⟩ := p461_l05
  exact ⟨⟨hr.mono h₁, hl.mono h₁⟩, hr'.mono h₀, hl'.mono h₀⟩

abbrev WaveHitsBothEnvelopesFromEitherSide := p461_l23

theorem example_7_28 :
    UpperRightDini DiniCosineWave 0 = 1 ∧ LowerRightDini DiniCosineWave 0 = 0 ∧
    UpperLeftDini DiniCosineWave 0 = 0 ∧ LowerLeftDini DiniCosineWave 0 = -1 := by
  have hr : ∀ᶠ y in 𝓝[>] (0 : ℝ), slope DiniCosineWave 0 y = |cos y⁻¹| := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hp := mem_Ioi.mp hy
    rw [slope_def_field, p460_l50.2.1, sub_zero, sub_zero, DiniCosineWave,
      example_7_25_function, abs_of_pos hp]
    exact (div_eq_iff hp.ne').mpr (mul_comm _ _)
  have hl : ∀ᶠ y in 𝓝[<] (0 : ℝ), slope DiniCosineWave 0 y = -|cos y⁻¹| := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn := mem_Iio.mp hy
    rw [slope_def_field, p460_l50.2.1, sub_zero, sub_zero, DiniCosineWave,
      example_7_25_function, abs_of_neg hn]
    exact (div_eq_iff hn.ne).mpr (by ring)
  obtain ⟨⟨hr₁, hl₁⟩, hr₀, hl₀⟩ := p461_l05
  have br : ∀ᶠ y in 𝓝[>] (0 : ℝ), slope DiniCosineWave 0 y ∈ Icc (0 : ℝ) 1 :=
    hr.mono fun y hy => by rw [hy]; exact ⟨abs_nonneg _, abs_cos_le_one _⟩
  have bl : ∀ᶠ y in 𝓝[<] (0 : ℝ), slope DiniCosineWave 0 y ∈ Icc (-1 : ℝ) 0 :=
    hl.mono fun y hy => by
      rw [hy]
      exact ⟨neg_le_neg (abs_cos_le_one _), neg_nonpos.mpr (abs_nonneg _)⟩
  have r := boundsFromHits br ((hr₁.and_eventually hr).mono fun _ h => h.2.trans h.1)
    ((hr₀.and_eventually hr).mono fun _ h => h.2.trans h.1)
  have l := boundsFromHits bl ((hl₀.and_eventually hl).mono fun _ h => by rw [h.2, h.1, neg_zero])
    ((hl₁.and_eventually hl).mono fun _ h => by rw [h.2, h.1])
  exact ⟨r.1, r.2, l.1, by simpa only [EReal.coe_neg, EReal.coe_one] using l.2⟩

abbrev CosineWaveDiniValuesAtZero := example_7_28

theorem p461_l27 :
    limsup (fun y => (↑((DiniCosineWave y - DiniCosineWave 0) / (y - 0)) : EReal))
        (𝓝[>] 0) = 1 ∧
    liminf (fun y => (↑((DiniCosineWave y - DiniCosineWave 0) / (y - 0)) : EReal))
        (𝓝[>] 0) = 0 := by
  have h := definition_7_27 DiniCosineWave 0
  exact ⟨h.1.symm.trans example_7_28.1, h.2.1.symm.trans example_7_28.2.1⟩

abbrev SharpRightDifferenceQuotientBoundsAtZero := p461_l27

theorem example_7_25 :
    Continuous DiniCosineWave ∧
    (¬ ∃ d : EReal, HasRightDerivativeOn DiniCosineWave d univ 0) ∧
    (¬ ∃ d : EReal, HasLeftDerivativeOn DiniCosineWave d univ 0) ∧
    (¬ ∃ d : EReal, HasExtendedDerivativeWithin DiniCosineWave d univ 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := example_7_28
  exact ⟨p460_l50.2.2.2, noDerivative (by rw [h₁, h₂]; exact one_ne_zero)
    (by rw [h₃, h₄]; exact (EReal.neg_lt_zero.mpr zero_lt_one).ne')⟩

abbrev ContinuousCosineWaveWithoutEitherSideDerivative := example_7_25

theorem p460_l36 :
    ∃ f : ℝ → ℝ, Continuous f ∧ (¬ ∃ d : EReal, HasRightDerivativeOn f d univ 0) ∧
      (¬ ∃ d : EReal, HasLeftDerivativeOn f d univ 0) :=
  ⟨DiniCosineWave, example_7_25.1, example_7_25.2.1, example_7_25.2.2.1⟩

abbrev ContinuousExampleWithNeitherOneSidedDerivative := p460_l36

theorem p463_l11_corrected {x : ℝ} (hx : x ≠ 0) (hc : cos x⁻¹ ≠ 0) :
    DifferentiableAt ℝ DiniCosineWave x ∧
    UpperRightDini DiniCosineWave x = deriv DiniCosineWave x ∧
    LowerRightDini DiniCosineWave x = deriv DiniCosineWave x ∧
    UpperLeftDini DiniCosineWave x = deriv DiniCosineWave x ∧
    LowerLeftDini DiniCosineWave x = deriv DiniCosineWave x := by
  have hd : DifferentiableAt ℝ DiniCosineWave x :=
    (differentiableAt_abs hx).mul ((hasDerivAt_inv hx).cos.differentiableAt.abs hc)
  exact ⟨hd, (exercise_7_8_2_finite _ _ _).mp hd.hasDerivAt⟩

abbrev CosineWaveHasCommonDerivativeAwayFromZeros := @p463_l11_corrected

theorem p463_l11_corners {x : ℝ} (hx : x ≠ 0) (hc : cos x⁻¹ = 0) :
    UpperRightDini DiniCosineWave x = (↑|x⁻¹| : EReal) ∧
    LowerRightDini DiniCosineWave x = (↑|x⁻¹| : EReal) ∧
    UpperLeftDini DiniCosineWave x = (↑(-|x⁻¹|) : EReal) ∧
    LowerLeftDini DiniCosineWave x = (↑(-|x⁻¹|) : EReal) ∧
    ¬ ∃ d : EReal, HasExtendedDerivativeWithin DiniCosineWave d univ x := by
  let g := fun y : ℝ => y * cos y⁻¹
  have hg : g x = 0 := by simp [g, hc]
  have hd : HasDerivAt g (sin x⁻¹ / x) x := by
    refine ((hasDerivAt_id' x).fun_mul (hasDerivAt_inv hx).cos).congr_deriv ?_
    change 1 * cos x⁻¹ + x * (-sin x⁻¹ * -(x ^ 2)⁻¹) = sin x⁻¹ / x
    rw [hc]
    field_simp
    <;> ring
  have hsin : |sin x⁻¹ / x| = |x⁻¹| := by
    rcases cos_eq_zero_iff_sin_eq.mp hc with h | h <;> simp [h, abs_div, one_div]
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hr' : Tendsto (slope DiniCosineWave x) (𝓝[>] x) (𝓝 |x⁻¹|) := by
    rw [← hsin]
    apply hr.abs.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change |slope g x y| = slope DiniCosineWave x y
    rw [slope_def_field, slope_def_field, (figure_7_9 y).1, (figure_7_9 x).1]
    change |(g y - g x) / (y - x)| = (|g y| - |g x|) / (y - x)
    rw [hg, abs_zero, sub_zero, sub_zero, abs_div, abs_of_pos (sub_pos.mpr (mem_Ioi.mp hy))]
  have hl' : Tendsto (slope DiniCosineWave x) (𝓝[<] x) (𝓝 (-|x⁻¹|)) := by
    rw [← hsin]
    apply hl.abs.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change -|slope g x y| = slope DiniCosineWave x y
    rw [slope_def_field, slope_def_field, (figure_7_9 y).1, (figure_7_9 x).1]
    change -|(g y - g x) / (y - x)| = (|g y| - |g x|) / (y - x)
    rw [hg, abs_zero, sub_zero, sub_zero, abs_div, abs_of_neg (sub_neg.mpr (mem_Iio.mp hy)),
      div_neg, neg_neg]
  have er := EReal.tendsto_coe.mpr hr'
  have el := EReal.tendsto_coe.mpr hl'
  refine ⟨er.limsup_eq, er.liminf_eq, el.limsup_eq, el.liminf_eq, ?_⟩
  intro h
  have he := ((p463_l24 _ _).mp h).2.1
  have he' := EReal.coe_injective (er.liminf_eq.symm.trans (he.trans el.limsup_eq))
  exact (neg_lt_self (abs_pos.mpr (inv_ne_zero hx))).ne he'.symm

abbrev OppositeFiniteSlopesAtEveryNonzeroCosineCorner := @p463_l11_corners

theorem p463_l11_counterexample :
    (π / 2 : ℝ)⁻¹ ≠ 0 ∧
    ¬ ∃ d : EReal, HasExtendedDerivativeWithin DiniCosineWave d univ (π / 2)⁻¹ := by
  have hx : (π / 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (half_pos pi_pos).ne'
  exact ⟨hx, (p463_l11_corners hx (by rw [inv_inv, cos_pi_div_two])).2.2.2.2⟩

abbrev ReciprocalHalfPiRefutesEverywhereElseDifferentiability := p463_l11_counterexample

theorem exercise_7_8_1_b :
    let h := fun x : ℝ => x * sin x⁻¹
    h 0 = 0 ∧ UpperRightDini h 0 = 1 ∧ LowerRightDini h 0 = -1 ∧
      UpperLeftDini h 0 = 1 ∧ LowerLeftDini h 0 = -1 := by
  intro h
  have he : ∀ᶠ y in 𝓝[≠] (0 : ℝ), slope h 0 y = sin y⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    rw [slope_def_field, show h 0 = 0 from zero_mul _, sub_zero, sub_zero]
    exact (div_eq_iff hn).mpr (mul_comm _ _)
  have both (l : Filter ℝ) (hl : l ≤ 𝓝[≠] 0)
      (hp : ∃ᶠ y in l, sin y⁻¹ = 1) (hn : ∃ᶠ y in l, sin y⁻¹ = -1) :
      limsup (fun y => (slope h 0 y : EReal)) l = 1 ∧
      liminf (fun y => (slope h 0 y : EReal)) l = -1 := by
    have hs := he.filter_mono hl
    have hb : ∀ᶠ y in l, slope h 0 y ∈ Icc (-1 : ℝ) 1 :=
      hs.mono fun y hy => by rw [hy]; exact ⟨neg_one_le_sin _, sin_le_one _⟩
    simpa only [EReal.coe_one, EReal.coe_neg] using boundsFromHits hb
      ((hp.and_eventually hs).mono fun _ h => h.2.trans h.1)
      ((hn.and_eventually hs).mono fun _ h => h.2.trans h.1)
  have hp := phases (π / 2)
  have hn := phases (-(π / 2))
  simp only [sin_neg, sin_pi_div_two] at hp hn
  have r := both _ (nhdsGT_le_nhdsNE 0) (hp.1.mono fun _ h => h.1) (hn.1.mono fun _ h => h.1)
  exact ⟨zero_mul _, r.1, r.2, both _ (nhdsLT_le_nhdsNE 0)
    (hp.2.mono fun _ h => h.1) (hn.2.mono fun _ h => h.1)⟩

abbrev ReciprocalSineProductDiniValuesAtZero := exercise_7_8_1_b

theorem exercise_7_8_1_c :
    let f := fun x : ℝ => if x = 0 then (5 : ℝ) else x * sin x⁻¹
    f 0 = 5 ∧ UpperRightDini f 0 = ⊥ ∧ LowerRightDini f 0 = ⊥ ∧
      UpperLeftDini f 0 = ⊤ ∧ LowerLeftDini f 0 = ⊤ := by
  intro f
  have h : Tendsto (fun y : ℝ => y * sin y⁻¹ - 5) (𝓝 0) (𝓝 (-5)) := by
    have ht := Chapter05.exercise_5_4_25_application.2.tendsto
    simpa only [one_div, zero_mul, zero_sub] using ht.sub_const 5
  have he : (fun y : ℝ => (y * sin y⁻¹ - 5) * y⁻¹) =ᶠ[𝓝[≠] 0] slope f 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [slope_def_field, f, show y ≠ 0 from hy, div_eq_mul_inv]
  have hr : Tendsto (slope f 0) (𝓝[>] 0) atBot :=
    ((h.mono_left nhdsWithin_le_nhds).neg_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr'
      (he.filter_mono (nhdsGT_le_nhdsNE 0))
  have hl : Tendsto (slope f 0) (𝓝[<] 0) atTop :=
    ((h.mono_left nhdsWithin_le_nhds).neg_mul_atBot (by norm_num) tendsto_inv_nhdsLT_zero).congr'
      (he.filter_mono (nhdsLT_le_nhdsNE 0))
  have er := EReal.tendsto_coe_nhds_bot_iff.mpr hr
  have el := EReal.tendsto_coe_nhds_top_iff.mpr hl
  exact ⟨by simp [f], er.limsup_eq, er.liminf_eq, el.limsup_eq, el.liminf_eq⟩

abbrev RaisedSineProductHasOppositeInfiniteSideSlopes := exercise_7_8_1_c

end
end Bruckner.ElementaryRealAnalysis.Chapter07
