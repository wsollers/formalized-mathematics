import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeExtensionsProperties
import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeExtensionsBlocks
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproper

/-! Exercise 8.9.4 (PDF 555). Cauchy's extension adds no new integrals
to Definition 8.30. Only the final specializations to §8.4 use continuity
or the ordinary Riemann integral. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter GaugeBlocks MeasureTheory
open scoped Topology

variable {f F δ : ℝ → ℝ} {a b c I S : ℝ}

/-- Hake's theorem at the left endpoint. In particular `f a` can be any
real number, and absolute convergence of the truncations is not required. -/
theorem exercise_8_9_4 (hab : a < b)
    (hF : ∀ u ∈ Ioo a b, HasGaugeIntegral f u b (F u))
    (hlim : Tendsto F (𝓝[>] a) (𝓝 I)) : HasGaugeIntegral f a b I := by
  let G (u : ℝ) := if u = b then 0 else F u
  have hG : ∀ u ∈ Ioo a b, HasGaugeIntegral f u b (G u) := by
    intro u hu
    simpa only [G, if_neg hu.2.ne] using hF u hu
  refine blockCriterion.mpr ⟨hab, fun ε hε => ?_⟩
  have hq : 0 < ε / 4 := by linarith
  obtain ⟨ρ, hρ, near⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim _ hq
  have hp : 0 < |f a| + 1 := by linarith [abs_nonneg (f a)]
  obtain ⟨δ, hd, hstart, hnear, tail⟩ := suffixGauge hab hG (by simp [G]) hq
    (lt_min (sub_pos.mpr hab) (lt_min hρ (div_pos hq hp)))
  refine ⟨δ, hd, fun S hs => ?_⟩
  obtain ⟨u, t, R, hu, ht, hw, hr, hsum⟩ := hs.first hab
  have he : t = a := by
    rcases ht.1.eq_or_lt with h | h
    · exact h.symm
    · exact (hw.not_ge ((hnear t ⟨h, ht.2.trans hr.le⟩).trans
        (sub_le_sub_right ht.2 a))).elim
  subst t
  rw [hstart, lt_min_iff, lt_min_iff] at hw
  have hub : u < b := by linarith only [hw.1]
  have hdist : dist u a < ρ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
    exact hw.2.1
  have h₁ : |(u - a) * f a| < ε / 4 :=
    scaleError (by rw [abs_of_pos (sub_pos.mpr hu)]; exact hw.2.2)
  have h₂ := tail u R hu hr
  simp only [G, if_neg hub.ne] at h₂
  have h₃ : |F u - I| < ε / 4 := by
    rw [← Real.dist_eq]
    exact near hu hdist
  rw [hsum, abs_lt]
  have hL := abs_lt.mp h₁
  have hM := abs_le.mp h₂
  have hR := abs_lt.mp h₃
  constructor <;> linarith only [hL.1, hL.2, hM.1, hM.2, hR.1, hR.2, hε]

abbrev GaugeIntegralClosedUnderLeftCauchyExtension := @exercise_8_9_4

private theorem reflectedBlock (h : Block f (fun z => δ (-z)) a b S) :
    Block (fun z => f (-z)) δ (-b) (-a) S := by
  induction h with
  | nil => exact .nil _
  | @cons u v w t R _ ht hw _ ih =>
    have ht' : -t ∈ Icc (-v) (-u) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    have hw' : -u - -v < δ (-t) := by rwa [neg_sub_neg]
    have hcell : Block (fun z => f (-z)) δ (-v) (-u) ((v - u) * f t) := by
      simpa only [neg_sub_neg, neg_neg] using
        (Block.single (f := fun z => f (-z)) ht' hw')
    rw [add_comm]
    exact ih.append hcell

private theorem reflectedIntegral (h : HasGaugeIntegral f a b I) :
    HasGaugeIntegral (fun z => f (-z)) (-b) (-a) I := by
  refine blockCriterion.mpr ⟨neg_lt_neg h.1, fun ε hε => ?_⟩
  obtain ⟨δ, hd, bound⟩ := (blockCriterion.mp h).2 ε hε
  refine ⟨fun z => δ (-z), ?_, fun S hs => bound S ?_⟩
  · intro z hz
    apply hd
    simpa only [neg_neg] using
      (show -z ∈ Icc (- -a) (- -b) from ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)
  · simpa only [neg_neg] using reflectedBlock (δ := δ) hs

theorem exercise_8_9_4_right (hab : a < b)
    (hF : ∀ u ∈ Ioo a b, HasGaugeIntegral f a u (F u))
    (hlim : Tendsto F (𝓝[<] b) (𝓝 I)) : HasGaugeIntegral f a b I := by
  have hneg (x : ℝ) : Tendsto (fun z : ℝ => -z) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_Iio.mpr (neg_lt_neg (mem_Ioi.mp hz))
  have hn : Tendsto (fun z : ℝ => -z) (𝓝[>] (-b)) (𝓝[<] b) := by
    simpa only [neg_neg] using hneg (-b)
  have htrunc (z : ℝ) (hz : z ∈ Ioo (-b) (-a)) :
      HasGaugeIntegral (fun t => f (-t)) z (-a) (F (-z)) := by
    have hz' : -z ∈ Ioo a b := by
      simpa only [neg_neg] using
        (show -z ∈ Ioo (- -a) (- -b) from ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩)
    simpa only [neg_neg] using reflectedIntegral (hF (-z) hz')
  have h := exercise_8_9_4 (F := fun z => F (-z)) (neg_lt_neg hab) htrunc (hlim.comp hn)
  simpa only [neg_neg] using reflectedIntegral h

abbrev GaugeIntegralClosedUnderRightCauchyExtension := @exercise_8_9_4_right

/-- Once the one-sided limits are taken independently, any finite
subdivision can be reassembled. -/
theorem exercise_8_9_4_finite {n : ℕ} {x A : ℕ → ℝ}
    (hp : Chapter04.IntervalPartition a b n x)
    (hA : ∀ i < n, HasGaugeIntegral f (x i) (x (i + 1)) (A i)) :
    HasGaugeIntegral f a b (∑ i ∈ Finset.range n, A i) := by
  have aux (m : ℕ) (hm : 0 < m) (hle : m ≤ n) :
      HasGaugeIntegral f (x 0) (x m) (∑ i ∈ Finset.range m, A i) := by
    induction m with
    | zero => exact (lt_irrefl _ hm).elim
    | succ m ih =>
      have last := hA m (Nat.lt_of_succ_le hle)
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simpa using last
      · rw [Finset.sum_range_succ]
        exact exercise_8_9_2_join (ih hpos (Nat.le_of_succ_le hle)) last
  have h := aux n hp.1 le_rfl
  rwa [hp.2.1, hp.2.2.1] at h

abbrev GaugeIntegralReassemblesFiniteExtensions := @exercise_8_9_4_finite

theorem exercise_8_9_4_cauchy_left (h : HasCauchyLeftImproper f a b I) :
    HasGaugeIntegral f a b I :=
  exercise_8_9_4 (F := fun u => ∫ z in u..b, f z) h.2.1
    (fun _ hu => p554_l33 (leftTruncation h.1 hu).2) h.2.2

abbrev CauchyLeftImproperGivesGaugeIntegral := @exercise_8_9_4_cauchy_left

theorem exercise_8_9_4_cauchy_right (h : HasCauchyRightImproper f a b I) :
    HasGaugeIntegral f a b I :=
  exercise_8_9_4_right (F := fun u => ∫ z in a..u, f z) h.2.1
    (fun _ hu => p554_l33 (rightTruncation h.1 hu).2) h.2.2

abbrev CauchyRightImproperGivesGaugeIntegral := @exercise_8_9_4_cauchy_right

theorem exercise_8_9_4_interior (h : HasCauchyInteriorImproper f a c b I) :
    HasGaugeIntegral f a b I := by
  obtain ⟨L, R, hl, hr, rfl⟩ := h
  exact exercise_8_9_2_join (exercise_8_9_4_cauchy_right hl) (exercise_8_9_4_cauchy_left hr)

abbrev CauchyInteriorImproperGivesGaugeIntegral := @exercise_8_9_4_interior

theorem exercise_8_9_4_endpoints (h : HasCauchyBothEndpoints f a c b I) :
    HasGaugeIntegral f a b I := by
  obtain ⟨L, R, hl, hr, rfl⟩ := h
  exact exercise_8_9_2_join (exercise_8_9_4_cauchy_left hl) (exercise_8_9_4_cauchy_right hr)

abbrev CauchyBothEndpointsGiveGaugeIntegral := @exercise_8_9_4_endpoints

end Bruckner.ElementaryRealAnalysis.Chapter08
