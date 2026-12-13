import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeriesOperations
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamplesTent
import Mathlib.Analysis.Calculus.Deriv.Add

/-! §9.2, PDF 562:24–563:11. For the series questions we take the first
function unchanged, then successive differences. All sums are ordered.
Existence of the limit's derivative or integral is distinct from interchange. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory Chapter08
open scoped Topology

noncomputable section

abbrev p562_l24 (F : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => F 0 x
  | j + 1 => F (j + 1) x - F j x

abbrev TelescopingTerms := p562_l24

theorem p562_l45 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    PointwiseSeriesOn (TelescopingTerms F) f D ↔ PointwiseLimitOn F f D := by
  rw [definition_9_3_iff]
  constructor
  · exact fun h x hx => (Chapter03.exercise_3_4_1 (fun k => F k x) (f x)).mpr (h x hx)
  · exact fun h x hx => (Chapter03.exercise_3_4_1 (fun k => F k x) (f x)).mp (h x hx)

abbrev PointwiseLimitsAsTelescopingFunctionSeries := p562_l45

private theorem continuousDifferences {F : ℕ → ℝ → ℝ} {D : Set ℝ}
    (hc : ∀ k, ContinuousOn (F k) D) (k : ℕ) : ContinuousOn (TelescopingTerms F k) D := by
  cases k with
  | zero => exact hc 0
  | succ j => exact (hc (j + 1)).sub (hc j)

private theorem differentiableDifferences {F : ℕ → ℝ → ℝ} {D : Set ℝ}
    (hd : ∀ k, DifferentiableOn ℝ (F k) D) (k : ℕ) :
    DifferentiableOn ℝ (TelescopingTerms F k) D := by
  cases k with
  | zero => exact hd 0
  | succ j => exact (hd (j + 1)).sub (hd j)

theorem p562_l27 :
    (∀ k, ContinuousOn (TelescopingTerms (fun n x => x ^ (n + 1)) k) (Icc 0 1)) ∧
      PointwiseSeriesOn (TelescopingTerms (fun n x => x ^ (n + 1))) PowerEndpointLimit (Icc 0 1) ∧
      ¬ ContinuousOn PowerEndpointLimit (Icc 0 1) :=
  ⟨continuousDifferences example_9_4.1, (p562_l45 _ _ _).mpr example_9_4.2.1,
    fun h => example_9_4.2.2 (h 1 (right_mem_Icc.mpr zero_le_one))⟩

abbrev PointwiseSeriesOfContinuousTermsCanHaveAJump := p562_l27

theorem p562_l28 :
    (∀ k, DifferentiableOn ℝ (TelescopingTerms (fun n x => x ^ (n + 1)) k) (Icc 0 1)) ∧
      PointwiseSeriesOn (TelescopingTerms (fun n x => x ^ (n + 1))) PowerEndpointLimit (Icc 0 1) ∧
      ¬ DifferentiableOn ℝ PowerEndpointLimit (Icc 0 1) :=
  ⟨differentiableDifferences p563_l04.1, p562_l27.2.1, p563_l04.2.2⟩

abbrev PointwiseSeriesOfDifferentiableTermsNeedNotBeDifferentiable := p562_l28

theorem p562_l28_interchange :
    (∀ k, DifferentiableOn ℝ (TelescopingTerms ScaledPower k) (Icc 0 1)) ∧
      PointwiseSeriesOn (TelescopingTerms ScaledPower) (fun _ => 0) (Icc 0 1) ∧
      DifferentiableOn ℝ (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) ∧
      PointwiseSeriesOn (fun k => derivWithin (TelescopingTerms ScaledPower k) (Icc 0 1))
        PowerEndpointLimit (Icc 0 1) ∧
      ¬ Chapter03.OrderedSum (fun k => derivWithin (TelescopingTerms ScaledPower k) (Icc 0 1) 1)
        (derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) 1) := by
  obtain ⟨hd, hp, ht, hz, _⟩ := example_9_5
  let D := fun n => derivWithin (ScaledPower n) (Icc 0 1)
  have hdiff (n : ℕ) : DifferentiableOn ℝ (ScaledPower n) (Icc 0 1) :=
    fun x _ => (hd n x).differentiableWithinAt
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Chapter03.OrderedSum (fun k => derivWithin (TelescopingTerms ScaledPower k) (Icc 0 1) x)
        (PowerEndpointLimit x) := by
    have he : (fun k => derivWithin (TelescopingTerms ScaledPower k) (Icc 0 1) x) =
        (fun k => TelescopingTerms D k x) := by
      funext k
      cases k with
      | zero => rfl
      | succ j =>
        exact ((hdiff (j + 1) x hx).hasDerivWithinAt.sub
          (hdiff j x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    rw [he]
    exact (Chapter03.exercise_3_4_1 (fun k => D k x) (PowerEndpointLimit x)).mp (ht x hx)
  refine ⟨differentiableDifferences hdiff, (p562_l45 _ _ _).mpr hp,
    fun x _ => (hz x).differentiableWithinAt, (definition_9_3_iff _ _ _).mpr hs, ?_⟩
  intro h
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have he := tendsto_nhds_unique (hs 1 h1) h
  rw [(hz 1).derivWithin (uniqueDiffOn_Icc_zero_one 1 h1)] at he
  norm_num [PowerEndpointLimit, p563_l19] at he

abbrev DerivativeSeriesCanDisagreeWithTheDerivativeOfTheSum := p562_l28_interchange

theorem p562_l35 :
    ∃ (G : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ k, RiemannIntegrable (G k) 0 1) ∧
      PointwiseSeriesOn G f (Icc 0 1) ∧ ¬ RiemannIntegrable f 0 1 := by
  obtain ⟨F, f, hc, _, hp, hn⟩ := p563_l06
  exact ⟨TelescopingTerms F, f, fun k => p533_l42 zero_lt_one (continuousDifferences hc k),
    (p562_l45 F f _).mpr hp, hn⟩

abbrev PointwiseSeriesOfIntegrableTermsNeedNotBeIntegrable := p562_l35

theorem p562_l35_interchange :
    PointwiseSeriesOn (TelescopingTerms MovingTent) (fun _ => 0) (Icc 0 1) ∧
      HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
      ∃ A : ℕ → ℝ, (∀ k, HasRiemannIntegral (TelescopingTerms MovingTent k) 0 1 (A k)) ∧
        Chapter03.OrderedSum A 1 ∧ ¬ Chapter03.OrderedSum A 0 := by
  obtain ⟨hc, hp, hi, hz, _⟩ := example_9_6
  let A := fun k => TelescopingTerms (fun _ _ => 1) k 0
  have hs : Chapter03.OrderedSum A 1 :=
    (Chapter03.exercise_3_4_1 (fun _ => 1) 1).mp tendsto_const_nhds
  refine ⟨(p562_l45 _ _ _).mpr hp, hz, A, ?_, hs,
    fun h => one_ne_zero (tendsto_nhds_unique hs h)⟩
  have hv (n : ℕ) : (∫ x in (0 : ℝ)..1, MovingTent n x) = 1 :=
    exercise_8_2_2 (continuous_hasRiemannIntegral zero_lt_one (hc n)) (hi n)
  have hint (n : ℕ) : IntervalIntegrable (MovingTent n) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hc n)
  intro k
  cases k with
  | zero => exact hi 0
  | succ j =>
    have h := continuous_hasRiemannIntegral zero_lt_one (continuousDifferences hc (j + 1))
    change HasRiemannIntegral (TelescopingTerms MovingTent (j + 1)) 0 1
      (∫ x in (0 : ℝ)..1, MovingTent (j + 1) x - MovingTent j x) at h
    rw [intervalIntegral.integral_sub (hint (j + 1)) (hint j), hv, hv] at h
    exact h

abbrev SeriesOfTentIntegralsDiffersFromIntegralOfTheSeries := p562_l35_interchange

/-- Even granting differentiability and integrability of the limit in the
last two questions, the proposed interchanges do not follow. -/
theorem p564_l36 :
    (¬ ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), PointwiseLimitOn F f (Icc 0 1) →
      (∀ n, ContinuousOn (F n) (Icc 0 1)) → ContinuousOn f (Icc 0 1)) ∧
    (¬ ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), PointwiseLimitOn F f (Icc 0 1) →
      (∀ n, DifferentiableOn ℝ (F n) (Icc 0 1)) → DifferentiableOn ℝ f (Icc 0 1) →
      PointwiseLimitOn (fun n => derivWithin (F n) (Icc 0 1)) (derivWithin f (Icc 0 1)) (Icc 0 1)) ∧
    ¬ ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : ℕ → ℝ) (I : ℝ), PointwiseLimitOn F f (Icc 0 1) →
      (∀ n, HasRiemannIntegral (F n) 0 1 (A n)) → HasRiemannIntegral f 0 1 I →
      Tendsto A atTop (𝓝 I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨hc, hp, hn⟩ := example_9_4
    exact hn (h _ _ hp hc 1 (right_mem_Icc.mpr zero_le_one))
  · intro h
    obtain ⟨hd, hp, _, hz, hn⟩ := example_9_5
    exact hn (h ScaledPower (fun _ => 0) hp (fun n x _ => (hd n x).differentiableWithinAt)
      (fun x _ => (hz x).differentiableWithinAt) 1 (right_mem_Icc.mpr zero_le_one))
  · intro h
    obtain ⟨_, hp, hi, hz, hn⟩ := example_9_6
    exact (hn (fun _ => 1) 0 hi hz).2 (h MovingTent (fun _ => 0) (fun _ => 1) 0 hp hi hz)

abbrev ThreeNegativeAnswersForPointwiseLimits := p564_l36

end

end Bruckner.ElementaryRealAnalysis.Chapter09
