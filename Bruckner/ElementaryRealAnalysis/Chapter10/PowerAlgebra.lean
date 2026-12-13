import Bruckner.ElementaryRealAnalysis.Chapter10.PowerGerms
import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProductExercises
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! §10.6. Multiply ordered sums on their common open interval. Formal division
uses only earlier coefficients; existence of an analytic quotient is a separate step. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open Chapter03 (FormalProduct OrderedSum PowerSeriesTerms)
open scoped Topology ENNReal

variable {a b c : ℕ → ℝ} {f g : ℝ → ℝ} {r s x : ℝ}

namespace PowerAlgebra

theorem zeroSeries {D : Set ℝ} :
    RepresentsOn a 0 f D ↔ ∀ y ∈ D, OrderedSum (fun k => a k * y ^ k) (f y) := by
  simp only [RepresentsOn, p627_l17, Chapter09.definition_9_3_iff, CenteredTerms,
    definition_10_1, PowerSeriesTerms, Chapter03.p193_l22, sub_zero]

theorem absoluteInterior (hf : RepresentsOn a x f (Ioo (-r) r)) {y : ℝ}
    (hy : y ∈ Ioo (-r) r) : Chapter03.PowerAbsolutely a (y - x) := by
  obtain ⟨z, hz, he⟩ : ∃ z ∈ Ioo (-r) r, |y - x| < |z - x| := by
    rcases le_total x y with h | h
    · obtain ⟨z, hz, hz'⟩ := exists_between hy.2
      refine ⟨z, ⟨hy.1.trans hz, hz'⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans hz.le))]
      exact sub_lt_sub_right hz _
    · obtain ⟨z, hz, hz'⟩ := exists_between hy.1
      refine ⟨z, ⟨hz, hz'.trans hy.2⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hz'.le.trans h))]
      exact neg_lt_neg (sub_lt_sub_right hz' _)
  exact Chapter03.exercise_3_6_25_b (x₀ := z - x) ⟨_, hf z hz⟩ he

theorem restrictInterval (hf : RepresentsOn a x f (Ioo (-r) r)) (h : s ≤ r) :
    RepresentsOn a x f (Ioo (-s) s) :=
  fun y hy => hf y ⟨(neg_le_neg h).trans_lt hy.1, hy.2.trans_le h⟩

theorem centeredGerm (hx : x ∈ Ioo (-r) r) (hf : RepresentsOn a x f (Ioo (-r) r)) :
    HasFPowerSeriesAt f (ofScalars ℝ a) x :=
  substitutionInput (Ioo_mem_nhds hx.1 hx.2) hf

theorem germ (hr : 0 < r) (hf : RepresentsOn a 0 f (Ioo (-r) r)) :
    HasFPowerSeriesAt f (ofScalars ℝ a) 0 :=
  centeredGerm ⟨neg_neg_of_pos hr, hr⟩ hf

theorem coefficients (hx : x ∈ Ioo (-r) r) (hf : RepresentsOn a x f (Ioo (-r) r)) :
    a = fun k => iteratedDeriv k f x / (k.factorial : ℝ) := by
  have hp := centeredGerm hx hf
  exact ofScalars_series_injective ℝ ℝ
    (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)

end PowerAlgebra

open PowerAlgebra

/-- The printed intervals need not be centered at the expansion point. -/
theorem p645_l31 (hf : RepresentsOn a x f (Ioo (-r) r))
    (hg : RepresentsOn b x g (Ioo (-s) s)) :
    RepresentsOn (FormalProduct a b) x (fun y => f y * g y) (Ioo (-(min r s)) (min r s)) := by
  intro y hy
  have h₁ := restrictInterval hf (min_le_left r s)
  have h₂ := restrictInterval hg (min_le_right r s)
  change OrderedSum (fun k => FormalProduct a b k * (y - x) ^ k) (f y * g y)
  rw [← Chapter03.p205_l76]
  exact Chapter03.p208_l18 (h₁ y hy) (h₂ y hy)
    (Or.inl (Summable.of_abs (absoluteInterior h₁ hy)))

abbrev ProductOnCommonOpenInterval := @p645_l31

theorem p646_l11 (hf : RepresentsOn a x f (Ioo (-r) r))
    (hg : RepresentsOn b x g (Ioo (-s) s)) (hx : x ∈ Ioo (-(min r s)) (min r s)) :
    FormalProduct a b = fun k => iteratedDeriv k (fun y => f y * g y) x / (k.factorial : ℝ) :=
  coefficients hx (p645_l31 hf hg)

abbrev ProductDerivativesRecoverTheConvolution := @p646_l11

theorem example_10_30 (h : OrderedSum (fun k => a k * x ^ k) (f x)) :
    (OrderedSum (fun k : ℕ => x ^ k) (1 / (1 - x)) ∧
     OrderedSum (fun k => (∑ j ∈ Finset.range (k + 1), a j) * x ^ k) (f x / (1 - x))) ↔
        |x| < 1 := by
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using Chapter03.exercise_3_8_1 h

abbrev GeometricFactorFormsPartialSums := @example_10_30

theorem example_10_30_extension {t : ℝ} (hx : x ≠ 1)
    (h : OrderedSum (fun k => a k * x ^ k) (f x))
    (ht : OrderedSum (fun k => (∑ j ∈ Finset.range (k + 1), a j) * x ^ k) t) :
    t = f x / (1 - x) := by
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using Chapter03.exercise_3_8_1_general hx h ht

abbrev PrefixExpansionBeyondTheGeometricInterval := @example_10_30_extension

theorem p647_l34 (hr : 0 < r) (hg : RepresentsOn b 0 g (Ioo (-r) r)) :
    g 0 = b 0 ∧ (g 0 ≠ 0 ↔ b 0 ≠ 0) := by
  have he := Chapter03.theorem_3_7 (hg 0 ⟨neg_neg_of_pos hr, hr⟩) (p616_l28 b 0).1
  exact ⟨he, by rw [he]⟩

abbrev DenominatorAtZeroIsLeadingCoefficient := @p647_l34

theorem p647_l46 {D : Set ℝ} (hne : ∀ y ∈ D, g y ≠ 0) :
    RepresentsOn c 0 (fun y => f y / g y) D ↔
      ∃ q : ℝ → ℝ, RepresentsOn c 0 q D ∧ ∀ y ∈ D, g y * q y = f y := by
  constructor
  · intro h
    exact ⟨_, h, fun y hy => mul_div_cancel₀ (f y) (hne y hy)⟩
  · rintro ⟨q, h, he⟩ y hy
    have hq : q y = f y / g y := (eq_div_iff (hne y hy)).mpr
      ((mul_comm _ _).trans (he y hy))
    change OrderedSum (fun k => CenteredTerms c 0 k y) (f y / g y)
    rw [← hq]
    exact h y hy

abbrev DivisionMeansMultiplicationOffZeros := @p647_l46

namespace PowerAlgebra

theorem smallInterval {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝 (0 : ℝ), P y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo (-δ) δ, P y := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (show {y | P y} ∈ 𝓝 (0 : ℝ) from h)
  refine ⟨δ, hδ, fun y hy => hsub ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]

theorem expansion (hf : AnalyticAt ℝ f x) :
    ∃ δ : ℝ, 0 < δ ∧ RepresentsOn (fun k => iteratedDeriv k f x / (k.factorial : ℝ)) 0
      (fun y => f (x + y)) (Ioo (-δ) δ) := by
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨δ, hδ, hsub⟩ := smallInterval (P := fun y => y ∈ Metric.eball (0 : ℝ) R)
    (Metric.eball_mem_nhds _ hR.r_pos)
  refine ⟨δ, hδ, zeroSeries.mpr fun y hy => ?_⟩
  have h := hR.hasSum (hsub y hy)
  rw [ofScalars_apply_eq'] at h
  exact h.tendsto_sum_nat

end PowerAlgebra

theorem p647_l36 (hr : 0 < r) (hf : RepresentsOn a 0 f (Ioo (-r) r))
    (hg : RepresentsOn b 0 g (Ioo (-r) r)) (hb : b 0 ≠ 0)
    (hq : RepresentsOn c 0 (fun y => f y / g y) (Ioo (-r) r)) :
    FormalProduct b c = a := by
  have hm := p645_l31 hg hq
  rw [min_self] at hm
  have hn := (germ hr hg).analyticAt.continuousAt.eventually_ne ((p647_l34 hr hg).2.mpr hb)
  have he := (germ hr hm).eq_formalMultilinearSeries_of_eventually (germ hr hf)
    (by filter_upwards [hn] with y hy using mul_div_cancel₀ (f y) hy)
  exact ofScalars_series_injective ℝ ℝ he

abbrev QuotientForcesConvolutionEquations := @p647_l36

theorem p647_l64 (h : FormalProduct b c = a) :
    b 0 * c 0 = a 0 ∧ b 0 * c 1 + b 1 * c 0 = a 1 ∧
    b 0 * c 2 + b 1 * c 1 + b 2 * c 0 = a 2 ∧
    ∀ k, (∑ j ∈ Finset.range (k + 1), b j * c (k - j)) = a k := by
  refine ⟨?_, ?_, ?_, fun k => congrFun h k⟩
  · simpa [FormalProduct, Chapter03.definition_3_51] using congrFun h 0
  · simpa [FormalProduct, Chapter03.definition_3_51, Finset.sum_range_succ] using congrFun h 1
  · simpa [FormalProduct, Chapter03.definition_3_51, Finset.sum_range_succ] using congrFun h 2

abbrev FirstAndGeneralDivisionEquations := @p647_l64

/-- The `Fin k` index keeps every recursive call strictly below degree `k`. -/
def p648_l08 (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (a k - ∑ j : Fin k, p648_l08 a b j.val * b (k - j.val)) / b 0
termination_by k
decreasing_by exact j.isLt

abbrev LongDivision := p648_l08

theorem p648_l10 (a b : ℕ → ℝ) (k : ℕ) :
    LongDivision a b k =
      (a k - ∑ j ∈ Finset.range k, LongDivision a b j * b (k - j)) / b 0 := by
  unfold LongDivision
  rw [p648_l08, ← Fin.sum_univ_eq_sum_range]

abbrev DivideBySubtractingEarlierTerms := p648_l10

theorem p648_l15 (hb : b 0 ≠ 0) :
    FormalProduct b c = a ↔ c = LongDivision a b := by
  rw [Chapter03.SeriesProduct.comm]
  constructor
  · intro h
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have he := congrFun h k
      change (∑ j ∈ Finset.range (k + 1), c j * b (k - j)) = a k at he
      rw [Finset.sum_range_succ, Nat.sub_self] at he
      have hsum : (∑ j ∈ Finset.range k, c j * b (k - j)) =
          ∑ j ∈ Finset.range k, LongDivision a b j * b (k - j) :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
      rw [p648_l10, eq_div_iff hb, ← hsum, ← he, add_sub_cancel_left]
  · rintro rfl
    funext k
    change (∑ j ∈ Finset.range (k + 1), LongDivision a b j * b (k - j)) = a k
    rw [Finset.sum_range_succ, Nat.sub_self, p648_l10 a b k, div_mul_cancel₀ _ hb,
      add_sub_cancel]

abbrev LongDivisionIsTheUniqueFormalQuotient := @p648_l15

/-- No analyticity theorem for quotients is needed if the candidate series has
independently been shown to converge. Even conditional convergence suffices. -/
theorem p648_l17 (hf : RepresentsOn a 0 f (Ioo (-r) r))
    (hg : RepresentsOn b 0 g (Ioo (-r) r)) (hb : b 0 ≠ 0)
    (hx : x ∈ Ioo (-r) r) (hne : g x ≠ 0) {t : ℝ}
    (ht : OrderedSum (fun k => LongDivision a b k * x ^ k) t) :
    t = f x / g x := by
  have hab := absoluteInterior hg hx
  rw [sub_zero] at hab
  have h := Chapter03.p208_l18 (zeroSeries.mp hg x hx) ht (Or.inl (Summable.of_abs hab))
  rw [Chapter03.p205_l76, (p648_l15 (a := a) hb).mpr rfl] at h
  rw [eq_div_iff hne, mul_comm]
  exact Chapter03.theorem_3_7 h (zeroSeries.mp hf x hx)

abbrev ConvergenceJustifiesFormalDivision := @p648_l17

theorem p648_l18 (hr : 0 < r) (hf : RepresentsOn a 0 f (Ioo (-r) r))
    (hg : RepresentsOn b 0 g (Ioo (-r) r)) (hb : b 0 ≠ 0)
    (hR : 0 < SeriesRadius (LongDivision a b)) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ y ∈ Ioo (-δ) δ, g y ≠ 0) ∧
      RepresentsOn (LongDivision a b) 0 (fun t => f t / g t) (Ioo (-δ) δ) := by
  have hn := (germ hr hg).analyticAt.continuousAt.eventually_ne ((p647_l34 hr hg).2.mpr hb)
  have hi : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Ioo (-r) r := Ioo_mem_nhds (neg_neg_of_pos hr) hr
  have he : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Metric.eball (0 : ℝ) (SeriesRadius (LongDivision a b)) :=
    Metric.eball_mem_nhds _ hR
  obtain ⟨δ, hδ, h⟩ := smallInterval (hn.and (hi.and he))
  refine ⟨δ, hδ, fun y hy => (h y hy).1, zeroSeries.mpr fun y hy => ?_⟩
  obtain ⟨hne, hm, hrad⟩ := h y hy
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero] at hrad
  obtain ⟨t, ht⟩ := Chapter03.PowerAbsolutely.converges
    (Chapter03.powerAbsoluteInside (a := LongDivision a b) (x := y) hrad)
  change OrderedSum (fun k => LongDivision a b k * y ^ k) (f y / g y)
  rw [← p648_l17 hf hg hb hm hne ht]
  exact ht

abbrev PositiveRadiusOfDivisionSuffices := @p648_l18

theorem theorem_10_32 (hr : 0 < r) (hf : RepresentsOn a 0 f (Ioo (-r) r))
    (hg : RepresentsOn b 0 g (Ioo (-r) r)) (hb : b 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      (∀ y ∈ Ioo (-δ) δ, g y ≠ 0 ∧ AnalyticAt ℝ (fun t => f t / g t) y) ∧
      RepresentsOn (LongDivision a b) 0 (fun t => f t / g t) (Ioo (-δ) δ) := by
  have h₀ := (p647_l34 hr hg).2.mpr hb
  have hga := (germ hr hg).analyticAt
  have hq : AnalyticAt ℝ (fun t => f t / g t) 0 := (germ hr hf).analyticAt.div hga h₀
  obtain ⟨s, hs, hrep⟩ := expansion hq
  simp only [zero_add] at hrep
  obtain ⟨u, hu, hne⟩ := smallInterval
    ((hga.continuousAt.eventually_ne h₀).and hq.eventually_analyticAt)
  let δ := min r (min s u)
  have hd : 0 < δ := lt_min hr (lt_min hs hu)
  have hdr : δ ≤ r := min_le_left _ _
  have hds : δ ≤ s := (min_le_right r (min s u)).trans (min_le_left s u)
  have hdu : δ ≤ u := (min_le_right r (min s u)).trans (min_le_right s u)
  have ht := restrictInterval hrep hds
  have he := (p648_l15 hb).mp
    (p647_l36 hd (restrictInterval hf hdr) (restrictInterval hg hdr) hb ht)
  refine ⟨δ, hd, hdr, fun y hy => hne y ⟨(neg_le_neg hdu).trans_lt hy.1,
    hy.2.trans_le hdu⟩, ?_⟩
  rw [← he]
  exact ht

abbrev AnalyticQuotientWithLongDivisionSeries := @theorem_10_32

theorem p648_l32 {F G : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ F z)
    (hg : AnalyticAt ℂ G z) (hne : G z ≠ 0) : AnalyticAt ℂ (fun t => F t / G t) z :=
  hf.div hg hne

abbrev ComplexAnalyticQuotientOffZeros := @p648_l32

theorem exercise_10_6_1 (hf : ∀ y ∈ Ioo r s, AnalyticAt ℝ f y)
    (hg : ∀ y ∈ Ioo r s, AnalyticAt ℝ g y) :
    ∀ y ∈ Ioo r s, AnalyticAt ℝ (fun t => f t * g t) y :=
  fun y hy => (hf y hy).mul (hg y hy)

abbrev AnalyticProductsOnIntervals := @exercise_10_6_1

/-- Note 254: translate the point to zero to apply Theorem 10.32. -/
theorem note_254 (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hne : g x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ → ℝ,
      RepresentsOn c 0 (fun y => f (x + y) / g (x + y)) (Ioo (-δ) δ) := by
  obtain ⟨R, hR, hF⟩ := expansion hf
  obtain ⟨S, hS, hG⟩ := expansion hg
  have hr := lt_min hR hS
  have h₁ := restrictInterval hF (min_le_left R S)
  have h₂ := restrictInterval hG (min_le_right R S)
  have hb := (p647_l34 hr h₂).2.mp (by simpa only [add_zero] using hne)
  obtain ⟨δ, hδ, _, _, h⟩ := theorem_10_32 hr h₁ h₂ hb
  exact ⟨δ, hδ, _, h⟩

abbrev ApplyQuotientTheoremAfterTranslation := @note_254

theorem exercise_10_6_2 (hf : ∀ y ∈ Ioo r s, AnalyticAt ℝ f y)
    (hg : ∀ y ∈ Ioo r s, AnalyticAt ℝ g y) (hne : ∀ y ∈ Ioo r s, g y ≠ 0) :
    ∀ y ∈ Ioo r s, AnalyticAt ℝ (fun t => f t / g t) y := by
  intro y hy
  obtain ⟨δ, hδ, c, hc⟩ := note_254 (hf y hy) (hg y hy) (hne y hy)
  obtain ⟨R, hR⟩ := germ hδ hc
  refine ⟨ofScalars ℝ c, R, hR.r_le, hR.r_pos, ?_⟩
  intro z hz
  simpa only [zero_add] using hR.hasSum hz

abbrev AnalyticQuotientsOnZeroFreeIntervals := @exercise_10_6_2

end Bruckner.ElementaryRealAnalysis.Chapter10
