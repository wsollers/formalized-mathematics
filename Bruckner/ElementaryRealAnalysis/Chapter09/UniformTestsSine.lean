import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTests
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsSigned
import Bruckner.ElementaryRealAnalysis.Chapter03.ChallengeComparisonTrig
import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProductExercises
import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Example 9.18. The index `k` represents the positive integer `k + 1`.
At multiples of π the series vanishes, even in the conditional range of exponents. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Real Set MeasureTheory Chapter03.Advanced
open scoped Topology

noncomputable abbrev example_9_18_terms (p : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  sin (index k * θ) / index k ^ p

noncomputable abbrev SinePowerTerm := example_9_18_terms

theorem p577_l10 (p : ℝ) (k : ℕ) (θ : ℝ) :
    |SinePowerTerm p k θ| ≤ 1 / index k ^ p := by
  have h := rpow_pos_of_pos (index_pos k) p
  rw [SinePowerTerm, example_9_18_terms, abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) h.le

abbrev SinePowerMajorant := p577_l10

theorem example_9_18 {p : ℝ} (hp : 1 < p) :
    UniformSeriesOn (SinePowerTerm p) (fun θ => ∑' k, SinePowerTerm p k θ) univ ∧
    ∀ θ, Chapter03.AbsolutelyConvergent (fun k => SinePowerTerm p k θ) := by
  have h := p577_l36 (D := univ) (F := SinePowerTerm p) (fun k θ _ => p577_l10 p k θ)
    ((Chapter03.InfiniteProduct.pseries p).mpr hp)
  exact ⟨h.1, fun θ => h.2.2 θ (mem_univ θ)⟩

abbrev SinePowerSeriesAboveOne := @example_9_18

theorem p577_l28 {p : ℝ} (hp : 1 < p) :
    let f := fun θ => ∑' k, SinePowerTerm p k θ
    Continuous f ∧ ∀ a b : ℝ, a < b →
      Chapter08.HasRiemannIntegral f a b (∫ θ in a..b, f θ) ∧
      (∀ k, Chapter08.HasRiemannIntegral (SinePowerTerm p k) a b
        (∫ θ in a..b, SinePowerTerm p k θ)) ∧
      Chapter03.OrderedSum (fun k => ∫ θ in a..b, SinePowerTerm p k θ) (∫ θ in a..b, f θ) := by
  intro f
  have hc (k : ℕ) : Continuous (SinePowerTerm p k) := by
    have h : Continuous (fun θ : ℝ => index k * θ) := continuous_const.mul continuous_id
    exact (continuous_sin.comp h).div_const (index k ^ p)
  have hs : Summable (fun k => 1 / index k ^ p) := (Chapter03.InfiniteProduct.pseries p).mpr hp
  have he (k : ℕ) (θ : ℝ) : ‖SinePowerTerm p k θ‖ ≤ 1 / index k ^ p := by
    rw [Real.norm_eq_abs]
    exact p577_l10 p k θ
  have hf : Continuous f := continuous_tsum hc hs he
  refine ⟨hf, fun a b hab => ⟨Chapter08.continuous_hasRiemannIntegral hab hf.continuousOn,
    fun k => Chapter08.continuous_hasRiemannIntegral hab (hc k).continuousOn, ?_⟩⟩
  have hi : HasSum (fun k => ∫ θ in a..b, SinePowerTerm p k θ) (∫ θ in a..b, f θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := SinePowerTerm p) (f := f) (fun k _ => 1 / index k ^ p)
      (fun k => (hc k).aestronglyMeasurable) (fun k => ae_of_all _ fun θ _ => he k θ)
      (ae_of_all _ fun _ _ => hs) intervalIntegrable_const ?_
    exact ae_of_all _ fun θ _ =>
      (Summable.of_norm_bounded (f := fun k => SinePowerTerm p k θ) hs (fun k => he k θ)).hasSum
  exact hi.tendsto_sum_nat

abbrev ContinuousAndTermwiseRiemannIntegrableSineSeries := @p577_l28

theorem p577_l32 {p : ℝ} (hp : 0 < p) :
    ∃ f, PointwiseSeriesOn (SinePowerTerm p) f univ := by
  have hm : Antitone (fun k => 1 / index k ^ p) := by
    intro i j hij
    exact one_div_le_one_div_of_le (rpow_pos_of_pos (index_pos i) p)
      (rpow_le_rpow (index_pos i).le (add_le_add (Nat.cast_le.mpr hij) le_rfl) hp.le)
  have ht : Tendsto (fun k => 1 / index k ^ p) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, Pi.inv_def] using
      ((tendsto_rpow_atTop hp).comp index_top).inv_tendsto_atTop
  have h (θ : ℝ) : ∃ s, Chapter03.OrderedSum (fun k => SinePowerTerm p k θ) s := by
    obtain ⟨M, hM⟩ := Chapter03.note_63 θ
    simpa only [SinePowerTerm, example_9_18_terms, mul_one_div] using
      Chapter03.theorem_3_44 (a := fun k => sin (index k * θ)) hm ht hM
  exact ⟨fun θ => (h θ).choose, fun θ _ => (h θ).choose_spec⟩

abbrev SinePowerSeriesPointwiseForPositiveExponents := @p577_l32

private theorem absoluteAtSineZero (p : ℝ) {θ : ℝ} (hθ : sin θ = 0) :
    Chapter03.AbsolutelyConvergent (fun k => SinePowerTerm p k θ) := by
  have h (k : ℕ) : sin (index k * θ) = 0 := by
    induction k with
    | zero => simpa [index] using hθ
    | succ k ih => rw [index_succ, add_mul, one_mul, sin_add, ih, hθ]; ring
  apply (Chapter03.definition_3_15_iff _).mpr
  simpa only [SinePowerTerm, example_9_18_terms, h, zero_div] using
    (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

theorem p577_l33_counterexample :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ Chapter03.AbsolutelyConvergent (fun k => SinePowerTerm p k 0) :=
  ⟨1, one_pos, le_rfl, absoluteAtSineZero 1 sin_zero⟩

abbrev HarmonicSineSeriesIsAbsoluteAtZero := p577_l33_counterexample

private theorem sinePair (θ : ℝ) (k : ℕ) :
    |sin θ| ≤ |sin (index (k + 1) * θ)| + |sin (index k * θ)| := by
  let u := index (k + 1) * θ
  let v := index k * θ
  have he : u - v = θ := by unfold u v; rw [index_succ]; ring
  calc
    _ = |sin u * cos v - cos u * sin v| := by rw [← sin_sub, he]
    _ ≤ |sin u * cos v| + |cos u * sin v| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem p577_l33_corrected {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (θ : ℝ) :
    Chapter03.NonabsolutelyConvergent (fun k => SinePowerTerm p k θ) ↔ sin θ ≠ 0 := by
  constructor
  · exact fun h hθ => h.2 (absoluteAtSineZero p hθ)
  intro hθ
  obtain ⟨f, hf⟩ := p577_l32 hp
  refine ⟨⟨f θ, hf θ (mem_univ _)⟩, ?_⟩
  intro habs
  let a := fun k => |SinePowerTerm p k θ|
  have ha : Summable a :=
    (Chapter03.Criteria.nonneg (fun k => abs_nonneg (SinePowerTerm p k θ))).mp habs
  have hpos (k : ℕ) : 0 < index k ^ p := rpow_pos_of_pos (index_pos k) _
  have he (k : ℕ) : a k = |sin (index k * θ)| / index k ^ p := by
    unfold a SinePowerTerm example_9_18_terms
    rw [abs_div, abs_of_pos (hpos k)]
  have hs : Summable (fun k => |sin θ| * (1 / index (k + 1) ^ p)) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr (hpos _).le))
      (fun k => ?_) (((summable_nat_add_iff 1).mpr ha).add ha)
    change |sin θ| * (1 / index (k + 1) ^ p) ≤ a (k + 1) + a k
    rw [mul_one_div, he, he]
    apply (div_le_div_of_nonneg_right (sinePair θ k) (hpos (k + 1)).le).trans
    rw [add_div]
    apply add_le_add le_rfl
    have hnext : index k ≤ index (k + 1) := by rw [index_succ]; linarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (hpos k)
      (rpow_le_rpow (index_pos k).le hnext hp.le)
  have ht : Summable (fun k => 1 / index (k + 1) ^ p) :=
    (summable_mul_left_iff (abs_pos.mpr hθ).ne').mp hs
  exact hp'.not_gt ((Chapter03.InfiniteProduct.pseries p).mp
    ((summable_nat_add_iff (f := fun k => 1 / index k ^ p) 1).mp ht))

abbrev ConditionalSinePowerSeriesExactlyOffPiMultiples := @p577_l33_corrected

theorem p577_l33_no_majorant {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ¬ ∃ M : ℕ → ℝ, Summable M ∧ ∀ k θ, |SinePowerTerm p k θ| ≤ M k := by
  rintro ⟨M, hs, hM⟩
  have hc := (p577_l33_corrected hp hp' (π / 2)).mpr (by rw [sin_pi_div_two]; norm_num)
  exact hc.2 ((p577_l36 (F := SinePowerTerm p) (D := univ)
    (fun k θ _ => hM k θ) hs).2.2 _ (mem_univ _))

abbrev SinePowerSeriesAdmitsNoGlobalMajorantBelowThreshold := @p577_l33_no_majorant

end Bruckner.ElementaryRealAnalysis.Chapter09
