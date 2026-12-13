import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCountable
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Compact

/-! §7.10, Exercises 11–12. As in §7.5, a strict maximum is local.
The converse uses a small tilt of a chord, avoiding every slope for
which the tilted graph has multiple maximizers on the chord interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
noncomputable section

variable {a b x : ℝ} {f : ℝ → ℝ}

theorem exercise_7_10_11 (hf : ConvexOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) :
    ¬ StrictLocalMaximum f x := by
  intro h
  change ∀ᶠ y in 𝓝[≠] x, f y < f x at h
  obtain ⟨u, hu, hlu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and
    (h.filter_mono (nhdsLT_le_nhdsNE x))).exists
  obtain ⟨v, hv, hlv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)).and
    (h.filter_mono (nhdsGT_le_nhdsNE x))).exists
  have hs := hf.slope_mono_adjacent ⟨hu.1, hu.2.trans hx.2⟩
    ⟨hx.1.trans hv.1, hv.2⟩ hu.2 hv.1
  exact hs.not_gt ((div_neg_of_neg_of_pos (sub_neg.mpr hlv) (sub_pos.mpr hv.1)).trans
    (div_pos (sub_pos.mpr hlu) (sub_pos.mpr hu.2)))

abbrev ConvexFunctionHasNoStrictInteriorPeak := @exercise_7_10_11

private def tilt (f : ℝ → ℝ) (m t : ℝ) := f t - m * t

private def peakGap (f : ℝ → ℝ) (K : Set ℝ) (m : ℝ) : Set ℝ :=
  {t | ∃ u ∈ K, ∃ v ∈ K, IsMaxOn (tilt f m) K u ∧ IsMaxOn (tilt f m) K v ∧ t ∈ Ioo u v}

private theorem exceptionalTilts (f : ℝ → ℝ) (K : Set ℝ) :
    {m | (peakGap f K m).Nonempty}.Countable := by
  have order {m n u v : ℝ} (hmn : m < n) (hu : u ∈ K) (hv : v ∈ K)
      (hmu : IsMaxOn (tilt f m) K u) (hnv : IsMaxOn (tilt f n) K v) : v ≤ u := by
    by_contra! h
    have h₁ := isMaxOn_iff.mp hmu v hv
    have h₂ := isMaxOn_iff.mp hnv u hu
    unfold tilt at h₁ h₂
    nlinarith [mul_pos (sub_pos.mpr hmn) (sub_pos.mpr h)]
  have hd : {m | (peakGap f K m).Nonempty}.PairwiseDisjoint (peakGap f K) := by
    intro m _ n _ hne
    apply Set.disjoint_left.mpr
    rintro t ⟨u, hu, v, hv, hmu, hmv, h₁, h₂⟩ ⟨r, hr, s, hs, hnr, hns, h₃, h₄⟩
    rcases hne.lt_or_gt with h | h
    · exact (h₁.trans h₄).not_ge (order h hu hs hmu hns)
    · exact (h₃.trans h₂).not_ge (order h hr hv hnr hmv)
  refine hd.countable_of_isOpen (fun m _ => isOpen_iff_mem_nhds.mpr ?_) (fun _ h => h)
  rintro t ⟨u, hu, v, hv, hmu, hmv, ht⟩
  exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    (fun _ hy => ⟨u, hu, v, hv, hmu, hmv, hy⟩)

theorem exercise_7_10_12 (hc : ContinuousOn f (Ioo a b)) :
    ConvexOn ℝ (Ioo a b) f ↔
      ¬ ∃ α β : ℝ, ∃ t ∈ Ioo a b, StrictLocalMaximum (fun z => f z + α * z + β) t := by
  constructor
  · rintro hf ⟨α, β, t, ht, hp⟩
    have ha : ConvexOn ℝ (Ioo a b) (fun z => α * z + β) := by
      refine ⟨convex_Ioo _ _, ?_⟩
      intro u _ v _ r s _ _ hrs
      simp only [smul_eq_mul]
      apply le_of_eq
      linear_combination -β * hrs
    apply exercise_7_10_11 (hf.add ha) ht
    simpa only [StrictLocalMaximum, p448_l14, Pi.add_apply, add_assoc] using hp
  · intro h
    apply convexOn_of_slope_mono_adjacent (convex_Ioo _ _)
    intro u v w hu hw huv hvw
    by_contra! hrev
    obtain ⟨m, hgood, hm⟩ := ((exceptionalTilts f (Icc u w)).dense_compl ℝ).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hrev)
    have hleft : tilt f m u < tilt f m v := by
      unfold tilt
      linarith [(lt_div_iff₀ (sub_pos.mpr huv)).mp hm.2]
    have hright : tilt f m w < tilt f m v := by
      unfold tilt
      linarith [(div_lt_iff₀ (sub_pos.mpr hvw)).mp hm.1]
    have hsub : Icc u w ⊆ Ioo a b := fun _ ht =>
      ⟨hu.1.trans_le ht.1, ht.2.trans_lt hw.2⟩
    have hcont : ContinuousOn (tilt f m) (Icc u w) :=
      (hc.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (huv.trans hvw).le) hcont
    have hv := isMaxOn_iff.mp hmax v ⟨huv.le, hvw.le⟩
    have hut : u < t := ht.1.lt_of_ne (by rintro rfl; exact hleft.not_ge hv)
    have htw : t < w := ht.2.lt_of_ne (by rintro rfl; exact hright.not_ge hv)
    apply h
    refine ⟨-m, 0, t, hsub ht, ?_⟩
    simp only [neg_mul, add_zero, ← sub_eq_add_neg]
    change ∀ᶠ z in 𝓝[≠] t, tilt f m z < tilt f m t
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hut htw),
      self_mem_nhdsWithin] with z hz hne
    refine (isMaxOn_iff.mp hmax z hz).lt_of_ne ?_
    intro he
    have hzmax : IsMaxOn (tilt f m) (Icc u w) z :=
      isMaxOn_iff.mpr fun y hy => (isMaxOn_iff.mp hmax y hy).trans_eq he.symm
    apply hgood
    rcases (show z ≠ t from hne).lt_or_gt with hzt | htz
    · obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hzt
      exact ⟨r, z, hz, t, ht, hzmax, hmax, hr⟩
    · obtain ⟨r, hr⟩ := nonempty_Ioo.mpr htz
      exact ⟨r, t, ht, z, hz, hmax, hzmax, hr⟩

abbrev ConvexExactlyWhenNoAffineTiltHasStrictPeak := @exercise_7_10_12

end

end Bruckner.ElementaryRealAnalysis.Chapter07
