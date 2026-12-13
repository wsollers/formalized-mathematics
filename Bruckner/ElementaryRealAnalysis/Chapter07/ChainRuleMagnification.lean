import Bruckner.ElementaryRealAnalysis.Chapter02.CountableSets
import Bruckner.ElementaryRealAnalysis.Chapter07.ChainRule
import Bruckner.ElementaryRealAnalysis.Chapter07.Magnification
import Mathlib.Topology.Order.Compact

/-! §7.3.2. The diameter estimate needs only a derivative at the center.
Being an interval is a separate property of an image. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {f g : ℝ → ℝ} {x a b : ℝ} {U V J : Set ℝ}

theorem p434_l26_obstruction :
    ∃ f : ℝ → ℝ, HasDerivAt f 0 0 ∧
      ∀ r > 0, ¬ (f '' Icc (-r) r).OrdConnected := by
  classical
  let f : ℝ → ℝ := fun t => if t ∈ Chapter04.RationalPoints then t ^ 2 else 0
  have h0 : f 0 = 0 := by simp [f]
  refine ⟨f, chainQuadraticBoundAtZero h0 ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Chapter04.RationalPoints
    · rw [show f t = t ^ 2 from if_pos ht, abs_of_nonneg (sq_nonneg t)]
    · rw [show f t = 0 from if_neg ht, abs_zero]
      exact sq_nonneg t
  · intro r hr hi
    obtain ⟨q, hq, hq₀, hqr⟩ := Chapter01.theorem_1_15.exists_between hr
    have hc : (f '' Icc (-r) r).Countable := by
      have hQ : Chapter04.RationalPoints.Countable := countable_range _
      apply ((hQ.image f).insert 0).mono
      rintro _ ⟨t, _, rfl⟩
      by_cases ht : t ∈ Chapter04.RationalPoints
      · exact Or.inr (mem_image_of_mem f ht)
      · exact Or.inl (show f t = 0 from if_neg ht)
    have hn : (f '' Icc (-r) r).Nontrivial := by
      refine ⟨0, ⟨0, ⟨by linarith, hr.le⟩, h0⟩,
        q ^ 2, ⟨q, ⟨by linarith, hqr.le⟩, if_pos hq⟩, (sq_pos_of_ne_zero hq₀.ne').ne⟩
    exact Chapter02.p061_l25_interval _ hi hn hc

abbrev PointwiseDifferentiabilityNeedNotPreserveIntervals := p434_l26_obstruction

theorem p434_l26_corrected (hJ : J.OrdConnected) (hx : x ∈ J)
    (hf : ContinuousOn f J) (hg : ContinuousOn g (f '' J)) :
    (f '' J).OrdConnected ∧ f x ∈ f '' J ∧
      (g '' (f '' J)).OrdConnected ∧ g (f x) ∈ g '' (f '' J) ∧
      (g ∘ f) '' J = g '' (f '' J) := by
  have h₁ := hJ.isPreconnected.image f hf
  have h₂ := h₁.image g hg
  exact ⟨isPreconnected_iff_ordConnected.mp h₁, mem_image_of_mem f hx,
    isPreconnected_iff_ordConnected.mp h₂, mem_image_of_mem g (mem_image_of_mem f hx),
    (image_image g f J).symm⟩

abbrev ContinuousStagesPreserveIntervalsAndCenters := @p434_l26_corrected

theorem p434_l28_obstruction :
    let f : ℝ → ℝ := fun _ => 0
    let g : ℝ → ℝ := id
    HasDerivAt f 0 0 ∧ HasDerivAt g 1 (f 0) ∧
      ∀ J : Set ℝ, 0 < Metric.diam J →
        Metric.diam (f '' J) = 0 ∧
        Metric.diam (g '' (f '' J)) / Metric.diam (f '' J) ≠ |(1 : ℝ)| := by
  intro f g
  refine ⟨hasDerivAt_const _ _, hasDerivAt_id _, ?_⟩
  intro J _
  have hz : Metric.diam (f '' J) = 0 := by
    apply Metric.diam_subsingleton
    rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
    rfl
  exact ⟨hz, by simp [hz]⟩

abbrev AConstantInnerFunctionCollapsesTheDenominator := p434_l28_obstruction

/-- Apply the second derivative estimate to the actual image interval,
not just to an independently chosen interval about `f x`. -/
theorem p434_l28_corrected (hx : x ∈ U) (hf : ContinuousOn f U) (hUV : MapsTo f U V)
    (hg : HasDerivWithinAt g b V (f x)) :
    ∀ ε > 0, ∃ δ > 0, ∀ l r : ℝ, l < r → x ∈ Icc l r → Icc l r ⊆ U → r - l < δ →
      0 < Metric.diam (f '' Icc l r) →
      |Metric.diam (g '' (f '' Icc l r)) / Metric.diam (f '' Icc l r) - (|b|)| < ε := by
  intro ε hε
  obtain ⟨η, hη, houter⟩ := p428_l12 hg ε hε
  obtain ⟨δ, hδ, hinner⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf x hx).tendsto (η / 2) (half_pos hη)
  refine ⟨δ, hδ, ?_⟩
  intro l r hlr hxJ hJ hw hp
  let c := sInf (f '' Icc l r)
  let e := sSup (f '' Icc l r)
  have he : f '' Icc l r = Icc c e := (hf.mono hJ).image_Icc hlr.le
  have hfx : f x ∈ Icc c e := by
    rw [← he]
    exact mem_image_of_mem f hxJ
  have hce := hfx.1.trans hfx.2
  have hV : Icc c e ⊆ V := by
    rw [← he]
    rintro _ ⟨u, hu, rfl⟩
    exact hUV (hJ hu)
  have hdist (y : ℝ) (hy : y ∈ Icc c e) : |y - f x| < η / 2 := by
    rw [← he] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hux := Metric.dist_le_diam_of_mem (Metric.isBounded_Icc l r) hu hxJ
    rw [Real.diam_Icc hlr.le] at hux
    rw [← Real.dist_eq]
    exact hinner (hJ hu) (hux.trans_lt hw)
  have hlen : e - c < η := by
    linarith [(abs_lt.mp (hdist c (left_mem_Icc.mpr hce))).1,
      (abs_lt.mp (hdist e (right_mem_Icc.mpr hce))).2]
  rw [he, Real.diam_Icc hce] at hp
  rw [he]
  exact houter c e (sub_pos.mp hp) hfx hV hlen

abbrev OuterMagnificationOnNoncollapsedImageIntervals := @p434_l28_corrected

theorem p434_l30 (g : ℝ → ℝ) (hJ : 0 < Metric.diam J)
    (hf : 0 < Metric.diam (f '' J)) :
    Metric.diam J ≠ 0 ∧ Metric.diam (f '' J) ≠ 0 ∧
    Metric.diam ((g ∘ f) '' J) / Metric.diam J =
      Metric.diam (g '' (f '' J)) / Metric.diam (f '' J) *
      (Metric.diam (f '' J) / Metric.diam J) := by
  refine ⟨hJ.ne', hf.ne', ?_⟩
  simp only [image_image, Function.comp_def, div_mul_div_cancel₀ hf.ne']

abbrev FactorLengthRatioThroughNonzeroImageLength := @p434_l30

theorem p434_l37 (hf : HasDerivWithinAt f a U x)
    (hg : HasDerivWithinAt g b V (f x)) (hUV : MapsTo f U V) :
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification f p.1 p.2)
      (ShrinkingIntervalsWithin U x) (𝓝 |a|) ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification g p.1 p.2)
      (ShrinkingIntervalsWithin V (f x)) (𝓝 |b|) ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification (g ∘ f) p.1 p.2)
      (ShrinkingIntervalsWithin U x) (𝓝 (|b| * |a|)) := by
  refine ⟨p428_l13 hf, p428_l13 hg, ?_⟩
  simpa only [abs_mul] using p428_l13 (p434_l12 hf hg hUV)

abbrev LimitingMagnificationFactorsMultiply := @p434_l37

theorem figure_7_4 :
    let f : ℝ → ℝ := fun t => t ^ 3 + 1
    let g : ℝ → ℝ := fun u => u ^ 2
    let J : Set ℝ := Icc 0.9 1.1
    (1 : ℝ) ∈ J ∧ f '' J = Icc 1.729 2.331 ∧
      g '' (f '' J) = Icc 2.989441 5.433561 ∧ (g ∘ f) '' J = g '' (f '' J) := by
  intro f g J
  have hf : f '' J = Icc 1.729 2.331 := by
    have hc : Continuous f := (continuous_pow 3).add continuous_const
    have hm : MonotoneOn f J := by
      intro u hu v _ huv
      have hu₀ : 0 ≤ u := le_trans (by norm_num : (0 : ℝ) ≤ 0.9) hu.1
      exact add_le_add (pow_le_pow_left₀ hu₀ huv 3) le_rfl
    have he := hc.continuousOn.image_Icc_of_monotoneOn
      (show (0.9 : ℝ) ≤ 1.1 by norm_num) hm
    norm_num [f, J] at he ⊢
    exact he
  refine ⟨by norm_num [J], hf, ?_, (image_image g f J).symm⟩
  rw [hf]
  have hm : MonotoneOn g (Icc 1.729 2.331) := by
    intro u hu v _ huv
    exact pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 1.729) hu.1) huv 2
  have he := ContinuousOn.image_Icc_of_monotoneOn
    (show (1.729 : ℝ) ≤ 2.331 by norm_num) (continuousOn_pow 2) hm
  norm_num [g] at he ⊢
  exact he

abbrev ExactIntervalsInTheMagnificationDiagram := figure_7_4

theorem example_7_10 :
    let f : ℝ → ℝ := fun t => t ^ 3 + 1
    let g : ℝ → ℝ := fun u => u ^ 2
    f 1 = 2 ∧ HasDerivAt f 3 1 ∧ g (f 1) = 4 ∧ HasDerivAt g 4 (f 1) ∧
    HasDerivAt (g ∘ f) 12 1 ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification f p.1 p.2)
      (ShrinkingIntervalsWithin univ 1) (𝓝 3) ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification g p.1 p.2)
      (ShrinkingIntervalsWithin univ (f 1)) (𝓝 4) ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification (g ∘ f) p.1 p.2)
      (ShrinkingIntervalsWithin univ 1) (𝓝 12) := by
  intro f g
  obtain ⟨_, hf, hg, _⟩ := example_7_9 1
  have hf₁ : HasDerivAt f 3 1 := hf.congr_deriv (by norm_num)
  have hg₂ : HasDerivAt g 4 (f 1) := hg.congr_deriv (by norm_num)
  refine ⟨by norm_num [f], hf₁, by norm_num [f, g], hg₂,
    (hg₂.comp 1 hf₁).congr_deriv (by norm_num), ?_⟩
  have h := p434_l37 (U := univ) (V := univ) hf₁.hasDerivWithinAt
    hg₂.hasDerivWithinAt (mapsTo_univ _ _)
  norm_num at h
  norm_num [f] at h ⊢
  exact h

abbrev ThreefoldThenFourfoldGivesTwelvefold := example_7_10

end Bruckner.ElementaryRealAnalysis.Chapter07
