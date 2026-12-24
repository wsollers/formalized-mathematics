import Tao.Analysis2.Chapter06.Contraction
import Tao.Analysis1.Chapter10.MeanValue

/-! Exercises 6.6.1–2 (PDF 148). Reuse the subinterval form
of Analysis I, Corollary 10.2.9. Bound the derivative conversely
by passing to the limit of relative difference quotients. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

variable {a b x L c : ℝ} {f D : ℝ → ℝ}

theorem p148_l32 (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (D t) (Icc a b) t)
    (hc : 0 < c) (hb : ∀ t ∈ Icc a b, |D t| ≤ c) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ c * |x-y| := by
  have ht (t) (h : t ∈ Ioo a b) : HasSlope (Ioo a b) f t (D t) :=
    definition_10_1_1_iff.mpr ⟨h,openCluster h,(hd _ (Ioo_subset_Icc_self h)).mono
      Ioo_subset_Icc_self⟩
  apply exercise_10_2_6 hc (fun t h => (hd t h).continuousWithinAt)
    (fun t h _ => ⟨D t,ht t h⟩)
  intro t h u hu
  rw [corollary_9_3_13 hu.2 (ht t h).2]
  exact hb _ (Ioo_subset_Icc_self h)

abbrev DerivativeControlsChords := @p148_l32

theorem exercise_6_6_1 (hm : MapsTo f (Icc a b) (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (D t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, |D t| ≤ 1) :
    Contraction dist (hm.restrict _ _ _) ∧
      ((∀ t ∈ Icc a b, |D t| < 1) → ContinuousOn D (Icc a b) →
        StrictContraction dist (hm.restrict _ _ _)) := by
  constructor
  · intro u v
    change dist (f u.val) (f v.val) ≤ dist u.val v.val
    simpa [Real.dist_eq] using p148_l32 hd one_pos hb _ u.property _ v.property
  · intro hs hc
    obtain ⟨c,hc₁,hc₂,hc₃⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ t ∈ Icc a b, |D t| ≤ c := by
      by_cases he : (Icc a b).Nonempty
      · obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn he hc.abs
        refine ⟨(1+|D z|)/2,by positivity,by linarith [hs z hz],fun t ht => ?_⟩
        exact le_trans (hz' ht) (by change |D z| ≤ _; linarith [hs z hz])
      · exact ⟨1/2,by norm_num,by norm_num,fun t ht => (he ⟨t,ht⟩).elim⟩
    refine ⟨c,hc₁,hc₂,fun u v => ?_⟩
    change dist (f u.val) (f v.val) ≤ c * dist u.val v.val
    rw [Real.dist_eq,Real.dist_eq]
    exact p148_l32 hd hc₁ hc₃ _ u.property _ v.property

abbrev DerivativeTestForContractions := @exercise_6_6_1

theorem exercise_6_6_2 (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ |u-v|)
    (hd : HasSlope (Icc a b) f x L) : |L| ≤ 1 := by
  haveI : NeBot (𝓝[Icc a b \ {x}] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((AdherenceBridge _ _).mp hd.2.1)
  apply le_of_tendsto (valueT hd.2).abs
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from hy.2))),one_mul]
  exact hf y hy.1 x hd.1

abbrev ContractionBoundsDerivative := @exercise_6_6_2

end

end Tao.Analysis2.Chapter06
