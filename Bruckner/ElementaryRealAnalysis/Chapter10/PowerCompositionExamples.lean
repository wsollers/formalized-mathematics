import Bruckner.ElementaryRealAnalysis.Chapter10.PowerComposition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum

/-! §10.7, PDF 650 and Exercises 10.7.2–3. The printed denominators
3 and 5 in the sine series should be factorials. The spurious cubic
in the exponential is exactly what substituting `-1/3` would give. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open Chapter03 (OrderedSum)
open scoped Topology

def compositionExpCoeff (k : ℕ) : ℝ := 1 / (k.factorial : ℝ)

def compositionTaylorCoeff (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k g 0 / k.factorial

theorem p650_l08 (x : ℝ) :
    HasSum (fun k => compositionExpCoeff k * x ^ k) (Real.exp x) ∧
    compositionExpCoeff 0 = 1 ∧ compositionExpCoeff 1 = 1 ∧
    compositionExpCoeff 2 = 1 / 2 ∧ compositionExpCoeff 3 = 1 / 6 := by
  constructor
  · rw [Real.exp_eq_exp_ℝ]
    simpa only [compositionExpCoeff, div_eq_mul_inv, mul_one, one_mul, mul_comm] using
      NormedSpace.expSeries_div_hasSum_exp x
  · norm_num [compositionExpCoeff, Nat.factorial]

abbrev ExponentialSeriesThroughCubic := p650_l08

private theorem exponentialAtOrigin :
    HasFPowerSeriesAt Real.exp (ofScalars ℝ compositionExpCoeff) 0 := by
  rw [hasFPowerSeriesAt_iff']
  exact Eventually.of_forall fun x => by
    simpa only [sub_zero, coeff_ofScalars, smul_eq_mul, mul_comm] using (p650_l08 x).1

theorem p650_l12_corrected :
    HasFPowerSeriesAt Real.sin (ofScalars ℝ (compositionTaylorCoeff Real.sin)) 0 ∧
    compositionTaylorCoeff Real.sin 0 = 0 ∧ compositionTaylorCoeff Real.sin 1 = 1 ∧
    compositionTaylorCoeff Real.sin 2 = 0 ∧ compositionTaylorCoeff Real.sin 3 = -(1 / 6) ∧
    compositionTaylorCoeff Real.sin 4 = 0 ∧ compositionTaylorCoeff Real.sin 5 = 1 / 120 := by
  have he (n : ℕ) : compositionTaylorCoeff Real.sin (2 * n) = 0 := by
    rw [compositionTaylorCoeff, Real.iteratedDeriv_even_sin]
    simp
  have ho (n : ℕ) : compositionTaylorCoeff Real.sin (2 * n + 1) =
      (-1 : ℝ) ^ n / (2 * n + 1).factorial := by
    rw [compositionTaylorCoeff, Real.iteratedDeriv_odd_sin]
    simp [Pi.pow_apply]
  refine ⟨Real.analyticAt_sin.hasFPowerSeriesAt, he 0, ?_, he 1, ?_, he 2, ?_⟩
  · simpa using ho 0
  · convert ho 1 using 1 <;> norm_num [Nat.factorial]
  · convert ho 2 using 1 <;> norm_num [Nat.factorial]

abbrev SineCoefficientsThroughDegreeFive := p650_l12_corrected

private theorem uniqueLocalCoefficients {a b : ℕ → ℝ} {U : Set ℝ} {g : ℝ → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ)) (ha : RepresentsOn a 0 g U)
    (hb : HasFPowerSeriesAt g (ofScalars ℝ b) 0) : a = b :=
  ofScalars_series_injective ℝ ℝ ((substitutionInput hU ha).eq_formalMultilinearSeries hb)

theorem p650_l12_obstruction {a : ℕ → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (h : RepresentsOn a 0 Real.sin U) :
    a 3 ≠ -(1 / 3) ∧ a 5 ≠ 1 / 5 := by
  obtain ⟨hs, _, _, _, h₃, _, h₅⟩ := p650_l12_corrected
  rw [uniqueLocalCoefficients hU h hs, h₃, h₅]
  norm_num

abbrev PrintedSineCoefficientsAreImpossible := @p650_l12_obstruction

theorem p650_l15_obstruction {a : ℕ → ℝ} (h₃ : a 3 = -(1 / 3)) :
    ¬ ∀ᶠ x in 𝓝 (0 : ℝ), ∃ s : ℝ,
      OrderedSum (fun j => a j * x ^ j) s ∧
      OrderedSum (fun k => compositionExpCoeff k * s ^ k) (Real.exp (Real.sin x)) := by
  intro h
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine (p650_l12_obstruction (a := a) (Metric.ball_mem_nhds _ hr) ?_).1 h₃
  intro x hx
  obtain ⟨s, hi, ho⟩ := hs x hx
  have he : s = Real.sin x :=
    Real.exp_injective (Chapter03.theorem_3_7 (p650_l08 s).1.tendsto_sum_nat ho)
  change OrderedSum (fun j => a j * (x - 0) ^ j) (Real.sin x)
  rwa [sub_zero, ← he]

abbrev PrintedInnerSeriesCannotGiveTheNestedExponential := @p650_l15_obstruction

theorem p650_l15_corrected (x : ℝ) :
    HasSum (fun j : ℕ => (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1).factorial)
      (Real.sin x) ∧
    HasSum (fun k => compositionExpCoeff k *
      (∑' j : ℕ, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1).factorial) ^ k)
      (Real.exp (Real.sin x)) := by
  refine ⟨Real.hasSum_sin x, ?_⟩
  rw [(Real.hasSum_sin x).tsum_eq]
  exact (p650_l08 _).1

abbrev NestedExponentialOfTheCorrectSineSeries := p650_l15_corrected

private theorem firstTwoSubstitutions {a : ℕ → ℝ} (h₁ : a 1 = 1)
    (n : ℕ) (hn : n ≤ 1) : substitutionCoeff compositionExpCoeff a n = compositionExpCoeff n := by
  have h : ({Composition.ones n} : Finset (Composition n)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [composition_card, Nat.sub_eq_zero_of_le hn])
  unfold substitutionCoeff
  rw [← h, Finset.sum_singleton]
  simp [h₁]

/-- Up to degree three every mixed decomposition contains a part of
size two. Only the singleton and the all-ones decomposition survive. -/
private theorem lowSubstitutions {a : ℕ → ℝ} (h₁ : a 1 = 1) (h₂ : a 2 = 0)
    (n : ℕ) (hn : 1 < n) (hn' : n ≤ 3) :
    substitutionCoeff compositionExpCoeff a n = a n + compositionExpCoeff n := by
  have hp : 0 < n := zero_lt_one.trans hn
  have hne : Composition.single n hp ≠ Composition.ones n := by
    rw [Ne, Composition.eq_ones_iff_length, Composition.single_length]
    exact hn.ne
  unfold substitutionCoeff
  rw [← Finset.sum_subset
    (Finset.subset_univ ({Composition.single n hp, Composition.ones n} : Finset (Composition n)))]
  · rw [Finset.sum_insert (mt Finset.mem_singleton.mp hne), Finset.sum_singleton]
    simp [h₁, (p650_l08 0).2.2.1]
  · intro d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    obtain ⟨k, hk, hgt⟩ := Composition.ne_ones_iff.mp hd.2
    rw [← d.ofFn_blocksFun, List.mem_ofFn' d.blocksFun, Set.mem_range] at hk
    obtain ⟨i, rfl⟩ := hk
    have hlt := (Composition.ne_single_iff hp).mp hd.1 i
    have hi : d.blocksFun i = 2 := by omega
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, h₂]

private theorem expSubstitutionThroughThree {a : ℕ → ℝ} (h₁ : a 1 = 1) (h₂ : a 2 = 0) :
    substitutionCoeff compositionExpCoeff a 0 = 1 ∧
    substitutionCoeff compositionExpCoeff a 1 = 1 ∧
    substitutionCoeff compositionExpCoeff a 2 = 1 / 2 ∧
    substitutionCoeff compositionExpCoeff a 3 = a 3 + 1 / 6 := by
  rw [firstTwoSubstitutions h₁ 0 (by decide), firstTwoSubstitutions h₁ 1 le_rfl,
    lowSubstitutions h₁ h₂ 2 (by decide) (by decide), lowSubstitutions h₁ h₂ 3 (by decide) le_rfl,
    h₂]
  norm_num [compositionExpCoeff, Nat.factorial]

theorem p650_l38_corrected :
    let c := substitutionCoeff compositionExpCoeff (compositionTaylorCoeff Real.sin)
    HasFPowerSeriesAt (Real.exp ∘ Real.sin) (ofScalars ℝ c) 0 ∧
    0 < SeriesRadius c ∧ (∃ r > 0, RepresentsOn c 0 (Real.exp ∘ Real.sin) (Metric.ball 0 r)) ∧
    c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 / 2 ∧ c 3 = 0 := by
  obtain ⟨hs, _, h₁, h₂, h₃, _, _⟩ := p650_l12_corrected
  have hc := p650_l44 hs (b := compositionExpCoeff) (f := Real.exp)
    (by rw [Real.sin_zero]; exact exponentialAtOrigin)
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := expSubstitutionThroughThree h₁ h₂
  refine ⟨hc, hc.radius_pos, substitutionInterval hc, hc₀, hc₁, hc₂, ?_⟩
  rw [hc₃, h₃, neg_add_cancel]

abbrev ExponentialOfSineByFormalSubstitution := p650_l38_corrected

theorem p650_l38_obstruction {a : ℕ → ℝ} (h₁ : a 1 = 1) (h₂ : a 2 = 0)
    (h₃ : a 3 = -(1 / 3)) :
    substitutionCoeff compositionExpCoeff a 3 = -(1 / 6) ∧
    ∀ (b : ℕ → ℝ) (U : Set ℝ), U ∈ 𝓝 (0 : ℝ) →
      RepresentsOn b 0 (Real.exp ∘ Real.sin) U → b 3 ≠ -(1 / 6) := by
  constructor
  · rw [(expSubstitutionThroughThree h₁ h₂).2.2.2, h₃]
    norm_num
  · intro b U hU hb
    obtain ⟨hc, _, _, _, _, _, hc₃⟩ := p650_l38_corrected
    rw [uniqueLocalCoefficients hU hb hc, hc₃]
    norm_num

abbrev PrintedCubicComesFromTheWrongSineSeries := @p650_l38_obstruction

/-- Differentiate `y' = y cos` repeatedly instead of expanding the
composition. The product rule gives a triangular recurrence at zero. -/
theorem exercise_10_7_2 :
    let c := compositionTaylorCoeff (Real.exp ∘ Real.sin)
    0 < SeriesRadius c ∧ (∃ r > 0, RepresentsOn c 0 (Real.exp ∘ Real.sin) (Metric.ball 0 r)) ∧
    c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 / 2 ∧ c 3 = 0 ∧ c 4 = -(1 / 8) ∧ c 5 = -(1 / 15) := by
  let y := Real.exp ∘ Real.sin
  have ha : AnalyticAt ℝ y 0 := Real.analyticAt_sin.rexp
  have h₀ : y 0 = 1 := by simp [y]
  have hd : deriv y = y * Real.cos := funext fun x => (Real.hasDerivAt_sin x).exp.deriv
  have nextDeriv (n : ℕ) : iteratedDeriv (n + 1) y 0 =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDeriv i y 0 * iteratedDeriv (n - i) Real.cos 0 := by
    rw [iteratedDeriv_succ', hd]
    exact iteratedDeriv_mul ha.contDiffAt Real.contDiff_cos.contDiffAt
  have hc₂ : iteratedDeriv 2 Real.cos 0 = -1 := by
    rw [show 2 = 2 * 1 from rfl, Real.iteratedDeriv_even_cos]
    norm_num [Pi.pow_apply]
  have hc₃ : iteratedDeriv 3 Real.cos 0 = 0 := by
    rw [show 3 = 2 * 1 + 1 from rfl, Real.iteratedDeriv_odd_cos]
    norm_num [Pi.pow_apply]
  have hc₄ : iteratedDeriv 4 Real.cos 0 = 1 := by
    rw [show 4 = 2 * 2 from rfl, Real.iteratedDeriv_even_cos]
    norm_num [Pi.pow_apply]
  have h₂ : iteratedDeriv 2 y 0 = 1 := by
    rw [show 2 = 1 + 1 from rfl, nextDeriv, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [Nat.choose, hd, h₀]
  have h₃ : iteratedDeriv 3 y 0 = 0 := by
    rw [show 3 = 2 + 1 from rfl, nextDeriv, Finset.sum_range_succ _ 2,
      Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [Nat.choose, hd, h₀, h₂, hc₂]
  have h₄ : iteratedDeriv 4 y 0 = -3 := by
    rw [show 4 = 3 + 1 from rfl, nextDeriv, Finset.sum_range_succ _ 3,
      Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [Nat.choose, hd, h₀, h₂, h₃, hc₂, hc₃]
  have h₅ : iteratedDeriv 5 y 0 = -8 := by
    rw [show 5 = 4 + 1 from rfl, nextDeriv, Finset.sum_range_succ _ 4,
      Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1,
      Finset.sum_range_one]
    norm_num [Nat.choose, hd, h₀, h₂, h₃, h₄, hc₂, hc₃, hc₄]
  have hs : HasFPowerSeriesAt y (ofScalars ℝ (compositionTaylorCoeff y)) 0 :=
    ha.hasFPowerSeriesAt
  refine ⟨hs.radius_pos, substitutionInterval hs, ?_⟩
  change compositionTaylorCoeff y 0 = 1 ∧ compositionTaylorCoeff y 1 = 1 ∧
    compositionTaylorCoeff y 2 = 1 / 2 ∧ compositionTaylorCoeff y 3 = 0 ∧
    compositionTaylorCoeff y 4 = -(1 / 8) ∧ compositionTaylorCoeff y 5 = -(1 / 15)
  norm_num [compositionTaylorCoeff, Nat.factorial, hd, h₀, h₂, h₃, h₄, h₅]

abbrev ExponentialOfSineByDifferentiation := exercise_10_7_2

private theorem tangentAtOrigin :
    HasFPowerSeriesAt Real.tan (ofScalars ℝ (compositionTaylorCoeff Real.tan)) 0 ∧
    compositionTaylorCoeff Real.tan 1 = 1 ∧ compositionTaylorCoeff Real.tan 2 = 0 ∧
    compositionTaylorCoeff Real.tan 3 = 1 / 3 := by
  have h₀ : Real.cos 0 ≠ 0 := by simp
  have ha : AnalyticAt ℝ Real.tan 0 := by
    rw [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.analyticAt_sin.div Real.analyticAt_cos h₀
  have d (x : ℝ) (hx : Real.cos x ≠ 0) : HasDerivAt Real.tan (1 + Real.tan x ^ 2) x := by
    apply (Real.hasDerivAt_tan hx).congr_deriv
    rw [one_div, ← Real.inv_one_add_tan_sq hx, inv_inv]
  have hn := Real.continuous_cos.continuousAt.eventually_ne h₀
  have h₁ : deriv Real.tan =ᶠ[𝓝 (0 : ℝ)] fun x => 1 + Real.tan x ^ 2 :=
    hn.mono fun x hx => (d x hx).deriv
  have h₂ : deriv (deriv Real.tan) =ᶠ[𝓝 (0 : ℝ)]
      fun x => 2 * Real.tan x * (1 + Real.tan x ^ 2) := by
    filter_upwards [h₁.deriv, hn] with x hx hne
    rw [hx]
    simpa using (((d x hne).fun_pow 2).const_add 1).deriv
  have h₂₀ : iteratedDeriv 2 Real.tan 0 = 0 := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₂.eq_of_nhds]
    simp
  have h₃₀ : iteratedDeriv 3 Real.tan 0 = 2 := by
    rw [show 3 = 2 + 1 from rfl, iteratedDeriv_succ, show 2 = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one, h₂.deriv_eq]
    have dt := d 0 h₀
    rw [((dt.const_mul 2).fun_mul ((dt.fun_pow 2).const_add 1)).deriv]
    norm_num
  refine ⟨ha.hasFPowerSeriesAt, ?_⟩
  norm_num [compositionTaylorCoeff, Nat.factorial, h₂₀, h₃₀]

/-- Substitute the *convergent* tangent series, restricting to a ball
on which the cosine does not vanish. Its cubic contributes `1/3` and
the cube of its linear term contributes another `1/6`. -/
theorem exercise_10_7_3 :
    let a := compositionTaylorCoeff Real.tan
    let c := substitutionCoeff compositionExpCoeff a
    0 < SeriesRadius c ∧
    (∃ r > 0, (∀ x ∈ Metric.ball (0 : ℝ) r, Real.cos x ≠ 0) ∧
      RepresentsOn a 0 Real.tan (Metric.ball 0 r) ∧
      RepresentsOn c 0 (Real.exp ∘ Real.tan) (Metric.ball 0 r)) ∧
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 0 ∧ a 3 = 1 / 3 ∧
    c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 / 2 ∧ c 3 = 1 / 2 := by
  obtain ⟨ht, h₁, h₂, h₃⟩ := tangentAtOrigin
  have hc := p650_l44 ht (f := Real.exp) (b := compositionExpCoeff)
    (by rw [Real.tan_zero]; exact exponentialAtOrigin)
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := expSubstitutionThroughThree h₁ h₂
  have hn : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne (by simp)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp
    (hn.and ((substitutionSums ht).and (substitutionSums hc)))
  refine ⟨hc.radius_pos, ⟨r, hr, fun x hx => (H x hx).1,
    fun x hx => (H x hx).2.1.tendsto_sum_nat, fun x hx => (H x hx).2.2.tendsto_sum_nat⟩,
    ?_, h₁, h₂, h₃, hc₀, hc₁, hc₂, ?_⟩
  · simp [compositionTaylorCoeff]
  · rw [hc₃, h₃]
    norm_num

abbrev ExponentialOfTangentByFormalSubstitution := exercise_10_7_3

end Bruckner.ElementaryRealAnalysis.Chapter10
