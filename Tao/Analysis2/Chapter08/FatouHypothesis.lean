import Tao.Analysis2.Chapter08.Fatou
import Tao.Analysis2.Chapter08.FiniteTranslates
import Tao.Analysis2.Chapter08.MovingBump

/-! At PDF 189 lines 89–99 the integrals require measurability.
Even extending the simple-minorant formula to arbitrary functions
does not make the unrestricted inequality true. Increasing finite
unions of rational translates give lower integrals zero but limit one. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

def unitLine := onLine (Icc (0:ℝ) 1)

theorem unitLineMeasurable : Lebesgue unitLine :=
  lemma_7_4_11 _ (.inr (isClosed_Icc.preimage (continuous_apply 0)))

theorem finiteTranslateIntegral {s} (hs : selector s) (Q : Finset ℚ) :
    nonnegativeIntegral unitLine (indicatorValue (initialTranslates s Q)) = 0 := by
  apply le_antisymm _ bot_le
  apply integralBound
  intro t ht
  rw [p181_l35 ht.simple]
  refine le_of_eq (Finset.sum_eq_zero fun a ha => ?_)
  have hpos := (Finset.mem_filter.mp ha).2
  have hsub : level unitLine t a ⊆ initialTranslates s Q := by
    rintro x ⟨hx,he⟩
    by_contra hn
    have hb := ht.below x hx
    simp only [he,indicatorValue,indicator_of_notMem hn] at hb
    exact (ENNReal.ofReal_pos.mpr hpos).not_ge hb
  rw [measurableSubsetNull hs (measurableLevel ht.simple.1 _) hsub,mul_zero]

theorem lemma_8_2_13_counterexample :
    ∃ f : ℕ → Coordinates 1 → ℝ≥0∞,
      (∀ k, nonnegativeIntegral unitLine (f k) = 0) ∧
      nonnegativeIntegral unitLine (fun x => liminf (fun k => f k x) atTop) = 1 ∧
      (¬ ∀ k, NonnegativeMeasurable unitLine (f k)) ∧
      ¬ nonnegativeIntegral unitLine (fun x => liminf (fun k => f k x) atTop) ≤
        liminf (fun k => nonnegativeIntegral unitLine (f k)) atTop := by
  obtain ⟨s,hs⟩ := p169_l29
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let Q (k : ℕ) := (Finset.range k).image q
  let f (k : ℕ) := indicatorValue (initialTranslates s (Q k))
  have h (k) : nonnegativeIntegral unitLine (f k) = 0 := finiteTranslateIntegral hs _
  have he : EqOn (fun x => liminf (fun k => f k x) atTop) (fun _ => 1) unitLine := by
    intro x hx
    obtain ⟨r,hr⟩ := mem_iUnion.mp (p169_l38 hs (show x 0 ∈ Icc 0 1 from hx))
    obtain ⟨j,hj⟩ := hq r.val
    have ht : Tendsto (fun k => f k x) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with k hk
      have hx' : x ∈ initialTranslates s (Q k) :=
        ⟨hx,r.val,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hk,hj⟩,hr⟩
      exact (indicator_of_mem hx' (fun _ => (1:ℝ≥0∞))).symm
    exact ht.liminf_eq
  have h₁ := (integralCongr he).trans
    ((p159_l11_constructed unitLineMeasurable).trans p167_l53)
  have h₂ : liminf (fun k => nonnegativeIntegral unitLine (f k)) atTop = 0 := by
    simp only [h]
    exact tendsto_const_nhds.liminf_eq
  have hn := (h₂.trans_lt (zero_lt_one.trans_eq h₁.symm)).not_ge
  exact ⟨f,h,h₁,fun hm => hn (lemma_8_2_13_corrected hm),hn⟩

abbrev FatouRequiresMeasurability := lemma_8_2_13_counterexample

end

end Tao.Analysis2.Chapter08
