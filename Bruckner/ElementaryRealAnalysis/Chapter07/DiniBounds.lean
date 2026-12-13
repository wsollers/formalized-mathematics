import Bruckner.ElementaryRealAnalysis.Chapter07.Dini
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Problem 7.13.10. Each of the four functions, taken individually, has the
same lower and upper bounds as the secants. The bounds may be extended real. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

variable {a b x y : ℝ} {f : ℝ → ℝ} {D : ℝ → EReal}

private theorem diniBelowCut (hc : ContinuousOn f (Ioo a b))
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
    {r : ℝ} (h : slope f x y < r) :
    ∃ z ∈ Ioo a b, D z ≤ (r : EReal) := by
  let g (t : ℝ) := f t - r * t
  have hsub : Icc x y ⊆ Ioo a b :=
    fun _ ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  have hg : ContinuousOn g (Icc x y) :=
    (hc.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
  have hd : g y < g x := by
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy)] at h
    dsimp only [g]
    nlinarith only [h]
  -- The maximum has room on its right, the minimum on its left.
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) hg
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) hg
  have huy : u < y := by
    apply hu.2.lt_of_ne
    intro e
    have hu' := isMaxOn_iff.mp hmax x (left_mem_Icc.mpr hxy.le)
    rw [e] at hu'
    exact hd.not_ge hu'
  have hxv : x < v := by
    apply hv.1.lt_of_ne
    intro e
    have hv' := isMinOn_iff.mp hmin y (right_mem_Icc.mpr hxy.le)
    rw [← e] at hv'
    exact hd.not_ge hv'
  have hr : UpperRightDini f u ≤ (r : EReal) := by
    refine limsup_le_of_le (h := (nhdsGT_basis u).eventually_iff.mpr ⟨y, huy, ?_⟩)
    intro t ht
    have ht' := isMaxOn_iff.mp hmax t ⟨hu.1.trans ht.1.le, ht.2.le⟩
    rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ (sub_pos.mpr ht.1)]
    dsimp only [g] at ht'
    nlinarith only [ht']
  have hl : UpperLeftDini f v ≤ (r : EReal) := by
    refine limsup_le_of_le (h := (nhdsLT_basis v).eventually_iff.mpr ⟨x, hxv, ?_⟩)
    intro t ht
    have ht' := isMinOn_iff.mp hmin t ⟨ht.1.le, ht.2.le.trans hv.2⟩
    rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff_of_neg (sub_neg.mpr ht.2)]
    dsimp only [g] at ht'
    nlinarith only [ht']
  simp only [mem_insert_iff, mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact ⟨u, hsub hu, hr⟩
  · exact ⟨u, hsub hu, le_trans liminf_le_limsup hr⟩
  · exact ⟨v, hsub hv, hl⟩
  · exact ⟨v, hsub hv, le_trans liminf_le_limsup hl⟩

private theorem diniLowerBound (hc : ContinuousOn f (Ioo a b))
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) (c : EReal) :
    (∀ x ∈ Ioo a b, c ≤ D x) ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y → c ≤ (slope f x y : EReal) := by
  constructor
  · intro h x hx y hy hne
    have aux {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) :
        c ≤ (slope f s t : EReal) := by
      apply le_of_not_gt
      intro hlt
      obtain ⟨r, hr, hrc⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨z, hz, hzr⟩ := diniBelowCut hc hD hs ht hst (EReal.coe_lt_coe_iff.mp hr)
      exact hrc.not_ge ((h z hz).trans hzr)
    rcases hne.lt_or_gt with hxy | hyx
    · exact aux hx hy hxy
    · rw [slope_comm]
      exact aux hy hx hyx
  · intro h x hx
    have hr : c ≤ LowerRightDini f x := by
      refine le_liminf_of_le (h := (nhdsGT_basis x).eventually_iff.mpr ⟨b, hx.2, ?_⟩)
      exact fun y hy => h x hx y ⟨hx.1.trans hy.1, hy.2⟩ hy.1.ne
    have hl : c ≤ LowerLeftDini f x := by
      refine le_liminf_of_le (h := (nhdsLT_basis x).eventually_iff.mpr ⟨a, hx.1, ?_⟩)
      exact fun y hy => h x hx y ⟨hy.1, hy.2.trans hx.2⟩ hy.2.ne'
    simp only [mem_insert_iff, mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact hr.trans liminf_le_limsup
    · exact hr
    · exact hl.trans liminf_le_limsup
    · exact hl

private theorem diniNegChoice
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) :
    -D ∈ ({UpperRightDini (-f), LowerRightDini (-f), UpperLeftDini (-f), LowerLeftDini (-f)} :
      Set (ℝ → EReal)) := by
  have he (x : ℝ) : (fun y => (slope (-f) x y : EReal)) =
      -(fun y => (slope f x y : EReal)) := by
    funext y
    change (slope (fun t => -f t) x y : EReal) = -(slope f x y : EReal)
    rw [slope_neg, EReal.coe_neg]
  simp only [mem_insert_iff, mem_singleton_iff] at hD ⊢
  rcases hD with rfl | rfl | rfl | rfl
  · right; left
    funext x
    rw [LowerRightDini, he, EReal.liminf_neg] <;> rfl
  · left
    funext x
    rw [UpperRightDini, he, EReal.limsup_neg] <;> rfl
  · right; right; right
    funext x
    rw [LowerLeftDini, he, EReal.liminf_neg] <;> rfl
  · right; right; left
    funext x
    rw [UpperLeftDini, he, EReal.limsup_neg] <;> rfl

theorem exercise_7_13_10_a (hc : ContinuousOn f (Ioo a b))
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) (c : EReal) :
    ((∀ x ∈ Ioo a b, c ≤ D x) ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y → c ≤ (slope f x y : EReal)) ∧
    ((∀ x ∈ Ioo a b, D x ≤ c) ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y → (slope f x y : EReal) ≤ c) := by
  refine ⟨diniLowerBound hc hD c, ?_⟩
  have he (x y : ℝ) : slope (-f) x y = -slope f x y := slope_neg f x y
  have hc' : ContinuousOn (-f) (Ioo a b) := hc.neg
  simpa only [Pi.neg_apply, he, EReal.coe_neg, EReal.neg_le_neg_iff] using
    diniLowerBound hc' (diniNegChoice hD) (-c)

abbrev EachDiniDerivateHasExactlyTheSecantBounds := @exercise_7_13_10_a

/-- Continuity in the order topology always gives an extended derivative.
Use (a) on a smaller open interval for each side of each neighborhood. -/
theorem exercise_7_13_10_b_extended (hc : ContinuousOn f (Ioo a b)) (hx : x ∈ Ioo a b)
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) (hd : ContinuousAt D x) :
    Tendsto (fun y => (slope f x y : EReal)) (𝓝[≠] x) (𝓝 (D x)) := by
  apply tendsto_order.mpr
  constructor
  · intro c h
    obtain ⟨r, hcr, hr⟩ := EReal.exists_between_coe_real h
    obtain ⟨u, v, hm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (Ioo_mem_nhds hx.1 hx.2) (hd.tendsto.eventually_const_lt hr))
    have hbound := (exercise_7_13_10_a
      (hc.mono (show Ioo u v ⊆ Ioo a b from fun _ ht => (hsub ht).1)) hD r).1.mp
        (fun _ ht => le_of_lt (hsub ht).2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hm.1 hm.2),
      self_mem_nhdsWithin] with y hy hn
    exact hcr.trans_le (hbound x hm y hy (Ne.symm hn))
  · intro c h
    obtain ⟨r, hr, hrc⟩ := EReal.exists_between_coe_real h
    obtain ⟨u, v, hm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (Ioo_mem_nhds hx.1 hx.2) (hd.tendsto.eventually_lt_const hr))
    have hbound := (exercise_7_13_10_a
      (hc.mono (show Ioo u v ⊆ Ioo a b from fun _ ht => (hsub ht).1)) hD r).2.mp
        (fun _ ht => le_of_lt (hsub ht).2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hm.1 hm.2),
      self_mem_nhdsWithin] with y hy hn
    exact (hbound x hm y hy (Ne.symm hn)).trans_lt hrc

abbrev ContinuousDiniDerivateGivesExtendedSlope := @exercise_7_13_10_b_extended

/-- In the ordinary finite-valued reading of continuity the derivative is
finite, as required by Definition 7.1. No finiteness away from `x` is needed. -/
theorem exercise_7_13_10_b (hc : ContinuousOn f (Ioo a b)) (hx : x ∈ Ioo a b)
    (hD : D ∈ ({UpperRightDini f, LowerRightDini f, UpperLeftDini f, LowerLeftDini f} :
      Set (ℝ → EReal))) (hd : ContinuousAt D x) {d : ℝ} (hfin : D x = (d : EReal)) :
    HasDerivAt f d x ∧ DifferentiableAt ℝ f x := by
  have ht := exercise_7_13_10_b_extended hc hx hD hd
  rw [hfin, EReal.tendsto_coe, ← hasDerivAt_iff_tendsto_slope] at ht
  exact ⟨ht, ht.differentiableAt⟩

abbrev ContinuousFiniteDiniDerivateGivesDifferentiability := @exercise_7_13_10_b

end

end Bruckner.ElementaryRealAnalysis.Chapter07
