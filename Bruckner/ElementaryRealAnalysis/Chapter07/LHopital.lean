import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §7.11 through §7.11.2. The functions in the zero-over-zero rule need
not have their limiting values, or derivatives, at the missing point.
The target filter can be a real neighborhood, `atTop` or `atBot`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {a b A B : ℝ} {f g f' g' : ℝ → ℝ} {K : Filter ℝ}

theorem p476_l36 (hf : Tendsto f (𝓝[≠] a) (𝓝 A)) (hg : Tendsto g (𝓝[≠] a) (𝓝 B))
    (hB : B ≠ 0) :
    (∀ᶠ x in 𝓝[≠] a, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 (A / B)) :=
  ⟨hg.eventually_ne hB, hf.div hg hB⟩

abbrev OrdinaryDeletedQuotientLimit := @p476_l36

private theorem noFiniteRatio {J : Filter ℝ} [J.NeBot] (hf : Tendsto f J (𝓝 A)) (hA : A ≠ 0)
    (hg : Tendsto g J (𝓝 0)) (hn : ∀ᶠ x in J, g x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun x => f x / g x) J (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h : Tendsto f J (𝓝 (L * 0)) :=
    (hL.mul hg).congr' (hn.mono fun x hx => div_mul_cancel₀ (f x) hx)
  exact hA ((tendsto_nhds_unique hf h).trans (mul_zero L))

theorem p477_l12 (hf : Tendsto f (𝓝[≠] a) (𝓝 A)) (hA : A ≠ 0)
    (hg : Tendsto g (𝓝[≠] a) (𝓝 0)) (hn : ∀ᶠ x in 𝓝[≠] a, g x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 L) :=
  noFiniteRatio hf hA hg hn

abbrev NonzeroOverVanishingHasNoFiniteLimit := @p477_l12

-- If zeros accumulate, use the quotient's actual domain instead of the
-- values of totalized division at those zeros.
theorem p477_l12_domain (hf : Tendsto f (𝓝[≠] a) (𝓝 A)) (hA : A ≠ 0)
    (hg : Tendsto g (𝓝[≠] a) (𝓝 0)) (hD : (𝓝[{x | x ≠ a ∧ g x ≠ 0}] a).NeBot) :
    ¬ ∃ L : ℝ, Tendsto (fun x => f x / g x) (𝓝[{x | x ≠ a ∧ g x ≠ 0}] a) (𝓝 L) := by
  have hsub : 𝓝[{x | x ≠ a ∧ g x ≠ 0}] a ≤ 𝓝[≠] a :=
    nhdsWithin_mono _ fun _ hx => hx.1
  letI := hD
  exact noFiniteRatio (hf.mono_left hsub) hA (hg.mono_left hsub)
    (eventually_nhdsWithin_of_forall fun _ hx => hx.2)

abbrev NoFiniteLimitEvenOnNaturalQuotientDomain := @p477_l12_domain

theorem p477_l13 (L : ℝ) :
    Tendsto (fun x : ℝ => L * x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => L * x / x) (𝓝[≠] 0) (𝓝 L) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨by simpa using hi.const_mul L, hi, tendsto_nhds_of_eventually_eq ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_div_cancel_right₀ _ (show x ≠ 0 from hx)

abbrev VanishingPairsCanHaveAnyFiniteRatio := p477_l13

theorem example_7_36 :
    (∀ x : ℝ, 6 * x = 2 * (3 * x)) ∧
    Tendsto (fun x : ℝ => 6 * x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => 3 * x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => 6 * x / (3 * x)) (𝓝[≠] 0) (𝓝 2) := by
  refine ⟨fun x => by ring, (p477_l13 6).1, (p477_l13 3).1, tendsto_nhds_of_eventually_eq ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_div_mul_right _ _ (show x ≠ 0 from hx)]
  norm_num

abbrev DoubleHeightLinearRatio := example_7_36

theorem example_7_37 :
    (∀ x : ℝ, x ≠ 0 → 3 * x + 5 * x ^ 3 ≠ 0 ∧
      (6 * x + x ^ 2) / (3 * x + 5 * x ^ 3) = (6 + x) / (3 + 5 * x ^ 2)) ∧
    Tendsto (fun x : ℝ => (6 + x) / (3 + 5 * x ^ 2)) (𝓝[≠] 0) (𝓝 2) ∧
    Tendsto (fun x : ℝ => (6 * x + x ^ 2) / (3 * x + 5 * x ^ 3)) (𝓝[≠] 0) (𝓝 2) := by
  have he (x : ℝ) (hx : x ≠ 0) : 3 * x + 5 * x ^ 3 ≠ 0 ∧
      (6 * x + x ^ 2) / (3 * x + 5 * x ^ 3) = (6 + x) / (3 + 5 * x ^ 2) := by
    rw [show 3 * x + 5 * x ^ 3 = (3 + 5 * x ^ 2) * x by ring,
      show 6 * x + x ^ 2 = (6 + x) * x by ring]
    exact ⟨mul_ne_zero (by positivity) hx, mul_div_mul_right _ _ hx⟩
  have hi := (p477_l13 1).2.1
  have ht : Tendsto (fun x : ℝ => (6 + x) / (3 + 5 * x ^ 2)) (𝓝[≠] 0) (𝓝 2) := by
    have h := (hi.const_add 6).div (((hi.pow 2).const_mul 5).const_add 3) (by norm_num)
    norm_num at h
    exact h
  refine ⟨he, ht, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (he x hx).2.symm

abbrev PolynomialRatioByCancellingTheVariable := example_7_37

theorem p478_l14 (x : ℝ) :
    HasDerivAt (fun t : ℝ => 6 * t + t ^ 2) (6 + 2 * x) x := by
  exact (((hasDerivAt_id' x).const_mul 6).fun_add ((hasDerivAt_id' x).fun_pow 2)).congr_deriv
    (by norm_num)

abbrev LinearQuadraticNumeratorDerivative := p478_l14

-- The derivative printed in the second row drops the exponent factor 3.
theorem p478_l16_corrected (x : ℝ) :
    HasDerivAt (fun t : ℝ => 3 * t + 5 * t ^ 3) (3 + 15 * x ^ 2) x := by
  exact (((hasDerivAt_id' x).const_mul 3).fun_add
    (((hasDerivAt_id' x).fun_pow 3).const_mul 5)).congr_deriv (by norm_num <;> ring)

abbrev LinearCubicDenominatorDerivative := p478_l16_corrected

theorem p478_l16_counterexample :
    ¬ HasDerivAt (fun t : ℝ => 3 * t + 5 * t ^ 3) (3 + 5 * (1 : ℝ) ^ 2) 1 := by
  intro h
  have hbad := h.unique (p478_l16_corrected 1)
  norm_num at hbad

abbrev PrintedCubicDerivativeFailsAtOne := p478_l16_counterexample

theorem p478_l15 :
    HasDerivAt (fun x : ℝ => 6 * x + x ^ 2) 6 0 ∧
    HasDerivAt (fun x : ℝ => 3 * x + 5 * x ^ 3) 3 0 := by
  exact ⟨by simpa using p478_l14 0, by simpa using p478_l16_corrected 0⟩

abbrev PolynomialRatesAtZero := p478_l15

theorem p477_l39 :
    Tendsto (fun x : ℝ => (6 * x + x ^ 2) / x) (𝓝[≠] 0) (𝓝 6) ∧
    Tendsto (fun x : ℝ => (3 * x + 5 * x ^ 3) / x) (𝓝[≠] 0) (𝓝 3) := by
  constructor
  · simpa using (p419_l15 _ _ _).mp p478_l15.1
  · simpa using (p419_l15 _ _ _).mp p478_l15.2

abbrev PolynomialFirstOrderRates := p477_l39

theorem p478_l22 (hf : ∀ᶠ x in 𝓝 a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝 a, HasDerivAt g (g' x) x) (hf₀ : f a = 0) (hg₀ : g a = 0)
    (hn : ∀ᶠ x in 𝓝 a, g' x ≠ 0) (hc : ContinuousAt (fun x => f' x / g' x) a) :
    (∀ᶠ x in 𝓝[≠] a, g x ≠ 0 ∧ g x ≠ g a ∧
      f x / g x = ((f x - f a) / (x - a)) / ((g x - g a) / (x - a))) ∧
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 (f' a / g' a)) ∧
    Tendsto (fun x => f' x / g' x) (𝓝[≠] a) (𝓝 (f' a / g' a)) := by
  have hga : HasDerivAt g (g' a) a := hg.self_of_nhds
  have hne : g' a ≠ 0 := hn.self_of_nhds
  have h₁ : ∀ᶠ x in 𝓝[≠] a, g x ≠ g a := hga.eventually_ne hne
  have he : ∀ᶠ x in 𝓝[≠] a, g x ≠ 0 ∧ g x ≠ g a ∧
      f x / g x = ((f x - f a) / (x - a)) / ((g x - g a) / (x - a)) := by
    filter_upwards [self_mem_nhdsWithin, h₁] with x hx h
    refine ⟨hg₀ ▸ h, h, ?_⟩
    rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr (show x ≠ a from hx)), hf₀, hg₀,
      sub_zero, sub_zero]
  refine ⟨he, ?_, hc.tendsto.mono_left nhdsWithin_le_nhds⟩
  exact (((p419_l15 f a _).mp hf.self_of_nhds).div ((p419_l15 g a _).mp hga) hne).congr'
    (he.mono fun _ h => h.2.2.symm)

abbrev RudimentaryRuleByDifferenceQuotients := @p478_l22

theorem theorem_7_38 (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hf₀ : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg₀ : Tendsto g (𝓝[≠] a) (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[≠] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) K :=
  HasDerivAt.lhopital_zero_nhdsNE hf hg hn hf₀ hg₀ hr

abbrev LHopitalZeroOverZero := @theorem_7_38

theorem p480_l22 (hf₀ : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg₀ : Tendsto g (𝓝[≠] a) (𝓝 0)) :
    ContinuousAt (Function.update f a 0) a ∧ ContinuousAt (Function.update g a 0) a :=
  ⟨continuousAt_update_same.mpr hf₀, continuousAt_update_same.mpr hg₀⟩

abbrev FillBothMissingValuesContinuously := @p480_l22

theorem p480_l37 (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0) (hg₀ : Tendsto g (𝓝[≠] a) (𝓝 0)) :
    ∀ᶠ x in 𝓝[≠] a, g x ≠ 0 := by
  have h : Tendsto (fun x => g x / g x) (𝓝[≠] a) (𝓝 1) :=
    theorem_7_38 hg hg hn hg₀ hg₀ (tendsto_nhds_of_eventually_eq
      (hn.mono fun _ hx => div_self hx))
  filter_upwards [h.eventually_ne one_ne_zero] with x hx
  intro hz
  exact hx (by simp [hz])

abbrev VanishingDenominatorIsEventuallyNonzero := @p480_l37

theorem p480_l26 (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hf₀ : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg₀ : Tendsto g (𝓝[≠] a) (𝓝 0)) :
    ∀ᶠ x in 𝓝[≠] a, ∃ c ∈ Ioo (min a x) (max a x), g x ≠ 0 ∧ g' c ≠ 0 ∧
      f x * g' c = g x * f' c ∧ f x / g x = f' c / g' c := by
  have hne := p480_l37 hg hn hg₀
  have hd := hf.and (hg.and hn)
  have hratio (x c : ℝ) (hx : g x ≠ 0) (hc : g' c ≠ 0)
      (he : f x * g' c = g x * f' c) : f x / g x = f' c / g' c :=
    (div_eq_div_iff hx hc).mpr (he.trans (mul_comm _ _))
  simp only [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup, eventually_sup] at hd hne hf₀ hg₀ ⊢
  constructor
  · obtain ⟨b, hb, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hd.1
    filter_upwards [Ioo_mem_nhdsLT hb, hne.1] with x hx hx₀
    have hs := Ioo_subset_Ioo hx.1.le (le_refl a)
    obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' g g' hx.2 f f'
      (fun _ ht => (h (hs ht)).2.1) (fun _ ht => (h (hs ht)).1)
      ((h hx).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((h hx).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hg₀.1 hf₀.1
    simp only [zero_sub, neg_mul, neg_inj] at he
    rw [min_eq_right hx.2.le, max_eq_left hx.2.le]
    exact ⟨c, hc, hx₀, (h (hs hc)).2.2, he, hratio x c hx₀ (h (hs hc)).2.2 he⟩
  · obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd.2
    filter_upwards [Ioo_mem_nhdsGT hb, hne.2] with x hx hx₀
    have hs := Ioo_subset_Ioo (le_refl a) hx.2.le
    obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' g g' hx.1 f f'
      (fun _ ht => (h (hs ht)).2.1) (fun _ ht => (h (hs ht)).1) hg₀.2 hf₀.2
      ((h hx).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((h hx).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [sub_zero] at he
    rw [min_eq_left hx.1.le, max_eq_right hx.1.le]
    exact ⟨c, hc, hx₀, (h (hs hc)).2.2, he, hratio x c hx₀ (h (hs hc)).2.2 he⟩

abbrev IntermediateDerivativeRatioOnBothSides := @p480_l26

theorem p481_l07 {c : ℝ → ℝ} (hc : ∀ᶠ x in 𝓝[≠] a, c x ∈ Ioo (min a x) (max a x)) :
    Tendsto c (𝓝[≠] a) (𝓝[≠] a) := by
  have hi : Tendsto (fun x => x) (𝓝[≠] a) (𝓝 a) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨hi.min_right.squeeze' hi.max_right
    (hc.mono fun _ h => h.1.le) (hc.mono fun _ h => h.2.le), ?_⟩
  filter_upwards [hc] with x hx
  change c x ≠ a
  rcases le_total a x with h | h
  · exact ((min_eq_left h).symm.trans_lt hx.1).ne'
  · exact (hx.2.trans_eq (max_eq_left h)).ne

abbrev IntermediatePointsApproachWithoutHittingTheCenter := @p481_l07

theorem p481_l20 :
    ∃ f g : ℝ → ℝ, (∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt f (deriv f x) x ∧
      HasDerivAt g (deriv g x) x ∧ deriv g x ≠ 0) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ Tendsto g (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun x => f x / g x) (𝓝[≠] 0) (𝓝 0) ∧
      (¬ ∃ L : ℝ, Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] 0) (𝓝 L)) ∧
      ¬ Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] 0) atTop ∧
      ¬ Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] 0) atBot := by
  have hs (n : ℕ) : |deriv QuadraticSineWave (ReciprocalPiSample n)| = 1 := by
    rw [(p444_l06.2 n).2, abs_neg, abs_pow, abs_neg, abs_one, one_pow]
  refine ⟨QuadraticSineWave, id, Eventually.of_forall fun x => ?_, ?_, (p477_l13 1).2.1, ?_, ?_⟩
  · rw [(hasDerivAt_id x).deriv]
    exact ⟨(example_7_17.1 x).hasDerivAt, hasDerivAt_id x, one_ne_zero⟩
  · simpa only [p443_l24.1] using
      (p443_l24.2.2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  · simpa only [p443_l24.1, sub_zero, id_eq] using (p419_l15 _ _ _).mp p443_l24.2.2
  simp only [deriv_id, div_one]
  refine ⟨exercise_7_4_1.2, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := ((h.comp p444_l06.1).eventually_gt_atTop 1).exists
    exact (not_lt_of_ge (le_abs_self _)) ((hs n).trans_lt hn)
  · obtain ⟨n, hn⟩ := ((h.comp p444_l06.1).eventually_lt_atBot (-1)).exists
    exact (not_lt_of_ge (neg_abs_le _)) (hn.trans_eq (congrArg Neg.neg (hs n)).symm)

abbrev LHopitalConverseFails := p481_l20

theorem example_7_39 :
    Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hi := (p477_l13 1).2.1
  have ha : Tendsto (fun x : ℝ => 1 + x) (𝓝[≠] 0) (𝓝 1) := by simpa using hi.const_add 1
  refine theorem_7_38 (f' := fun x => 1 / (1 + x)) (g' := fun _ => 1) ?_
    (Eventually.of_forall fun x => hasDerivAt_id' x) (Eventually.of_forall fun _ => one_ne_zero)
    (by simpa using ha.log one_ne_zero) hi ?_
  · filter_upwards [ha.eventually_ne one_ne_zero] with x hx
    exact ((hasDerivAt_id' x).const_add 1).log hx
  · simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div ha one_ne_zero

abbrev LogOnePlusOverArgument := example_7_39

theorem p481_l48_right (hf : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[>] a, g' x ≠ 0)
    (hf₀ : Tendsto f (𝓝[>] a) (𝓝 0)) (hg₀ : Tendsto g (𝓝[>] a) (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[>] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[>] a) K :=
  HasDerivAt.lhopital_zero_nhdsGT hf hg hn hf₀ hg₀ hr

abbrev LHopitalZeroOverZeroFromRight := @p481_l48_right

theorem p481_l48_left (hf : ∀ᶠ x in 𝓝[<] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[<] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[<] a, g' x ≠ 0)
    (hf₀ : Tendsto f (𝓝[<] a) (𝓝 0)) (hg₀ : Tendsto g (𝓝[<] a) (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[<] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[<] a) K :=
  HasDerivAt.lhopital_zero_nhdsLT hf hg hn hf₀ hg₀ hr

abbrev LHopitalZeroOverZeroFromLeft := @p481_l48_left

theorem p482_l07 :
    Tendsto (fun x : ℝ => 1 + x) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => 2 / x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 2 / x) (𝓝[<] 0) atBot := by
  refine ⟨by simpa using (p477_l13 1).2.1.const_add 1, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  · simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsLT_zero.const_mul_atBot (show (0 : ℝ) < 2 by norm_num)

abbrev UnitBaseAndOppositeInfiniteExponents := p482_l07

theorem example_7_40 :
    Tendsto (fun x : ℝ => Real.log ((1 + x) ^ (2 / x))) (𝓝[≠] 0) (𝓝 2) ∧
    Tendsto (fun x : ℝ => (1 + x) ^ (2 / x)) (𝓝[≠] 0) (𝓝 (Real.exp 2)) := by
  have hpos := (tendsto_order.mp p482_l07.1).1 0 zero_lt_one
  have hz : Tendsto (fun x : ℝ => 2 * (Real.log (1 + x) / x)) (𝓝[≠] 0) (𝓝 2) := by
    simpa only [mul_one] using example_7_39.const_mul 2
  constructor
  · refine hz.congr' ?_
    filter_upwards [hpos] with x hx
    rw [Real.log_rpow hx]
    ring
  · refine hz.rexp.congr' ?_
    filter_upwards [hpos] with x hx
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring

abbrev UnitBaseInfinitePowerLimit := example_7_40

theorem theorem_7_41 (hf : ∀ x ∈ Iio b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Iio b, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Iio b, g' x ≠ 0)
    (hf₀ : Tendsto f atBot (𝓝 0)) (hg₀ : Tendsto g atBot (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) atBot K) :
    Tendsto (fun x => f x / g x) atBot K :=
  HasDerivAt.lhopital_zero_atBot_on_Iio hf hg hn hf₀ hg₀ hr

abbrev LHopitalZeroOverZeroAtNegativeInfinity := @theorem_7_41

theorem theorem_7_41_atTop (hf : ∀ x ∈ Ioi b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Ioi b, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Ioi b, g' x ≠ 0)
    (hf₀ : Tendsto f atTop (𝓝 0)) (hg₀ : Tendsto g atTop (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) atTop K) :
    Tendsto (fun x => f x / g x) atTop K :=
  HasDerivAt.lhopital_zero_atTop_on_Ioi hf hg hn hf₀ hg₀ hr

abbrev LHopitalZeroOverZeroAtPositiveInfinity := @theorem_7_41_atTop

theorem p483_l22 (hf : ∀ x ∈ Iio b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Iio b, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Iio b, g' x ≠ 0)
    (hf₀ : Tendsto f atBot (𝓝 0)) (hg₀ : Tendsto g atBot (𝓝 0))
    (hr : Tendsto (fun x => f' x / g' x) atBot K) :
    let u := fun t : ℝ => -t⁻¹
    Tendsto u (𝓝[>] 0) atBot ∧ Tendsto u atBot (𝓝[>] 0) ∧
    Tendsto (f ∘ u) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (g ∘ u) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), deriv (g ∘ u) t ≠ 0) ∧
    Tendsto (fun t => deriv (f ∘ u) t / deriv (g ∘ u) t) (𝓝[>] 0) K ∧
    Tendsto (fun t => f (u t) / g (u t)) (𝓝[>] 0) K := by
  intro u
  have hu : Tendsto u (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  have hv : Tendsto u atBot (𝓝[>] 0) := by
    have h : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, inv_neg] using tendsto_inv_atTop_nhdsGT_zero.comp h
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt u ((t ^ 2)⁻¹) t ∧
      (t ^ 2)⁻¹ ≠ 0 ∧ u t < b := by
    filter_upwards [self_mem_nhdsWithin, hu.eventually_lt_atBot b] with t ht hb
    have ht₀ := (show 0 < t from ht).ne'
    exact ⟨(hasDerivAt_inv ht₀).neg.congr_deriv (neg_neg _), inv_ne_zero (pow_ne_zero _ ht₀), hb⟩
  refine ⟨hu, hv, hf₀.comp hu, hg₀.comp hu, ?_, (hr.comp hu).congr' ?_,
    (theorem_7_41 hf hg hn hf₀ hg₀ hr).comp hu⟩
  · filter_upwards [hd] with t ht
    rw [((hg _ ht.2.2).comp t ht.1).deriv]
    exact mul_ne_zero (hn _ ht.2.2) ht.2.1
  · filter_upwards [hd] with t ht
    change f' (u t) / g' (u t) = deriv (f ∘ u) t / deriv (g ∘ u) t
    rw [((hf _ ht.2.2).comp t ht.1).deriv, ((hg _ ht.2.2).comp t ht.1).deriv,
      mul_div_mul_right _ _ ht.2.1]

abbrev NegativeReciprocalTransfersDerivativeRatios := @p483_l22

end Bruckner.ElementaryRealAnalysis.Chapter07
