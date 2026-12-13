import Bruckner.ElementaryRealAnalysis.Chapter07.DiniBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Problem 7.13.10, the finiteness qualification in (b) and the jump in (c). -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

private theorem signedRootLargeSlopes (r : ℝ) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      (r : EReal) ≤ UpperRightDini (fun t => Real.sqrt t - Real.sqrt (-t)) x := by
  have hpos : Continuous (fun t : ℝ => r * Real.sqrt t) :=
    continuous_const.mul Real.continuous_sqrt
  have hneg : Continuous (fun t : ℝ => r * Real.sqrt (-t)) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_id.neg)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), r * Real.sqrt t < 1 / 2 ∧ r * Real.sqrt (-t) < 1 / 2 :=
    ((hpos.tendsto 0).eventually_lt_const (show r * Real.sqrt 0 < 1 / 2 by norm_num)).and
      ((hneg.tendsto 0).eventually_lt_const (show r * Real.sqrt (-0) < 1 / 2 by norm_num))
  have hs {s t : ℝ} (hst : s ≤ t)
      (hs : r * Real.sqrt s < 1 / 2) (ht : r * Real.sqrt t < 1 / 2) :
      r * (Real.sqrt t ^ 2 - Real.sqrt s ^ 2) ≤ Real.sqrt t - Real.sqrt s := by
    have hm := mul_le_mul_of_nonneg_right
      (show r * Real.sqrt t + r * Real.sqrt s ≤ 1 by linarith)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
    nlinarith only [hm]
  have he (t : ℝ) : r * (Real.sqrt t ^ 2 - Real.sqrt (-t) ^ 2) = r * t := by
    rcases le_total 0 t with ht | ht
    · rw [Real.sq_sqrt ht, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos ht, Real.sq_sqrt (neg_nonneg.mpr ht)]
      ring
  filter_upwards [hsmall] with x hx
  have hnear : ∀ᶠ y in 𝓝 x, r * Real.sqrt y < 1 / 2 ∧ r * Real.sqrt (-y) < 1 / 2 :=
    ((hpos.tendsto x).eventually_lt_const hx.1).and ((hneg.tendsto x).eventually_lt_const hx.2)
  refine le_trans ?_ liminf_le_limsup
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
  change x < y at hxy
  rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)]
  nlinarith only [hs hxy.le hx.1 hy.1, hs (neg_le_neg hxy.le) hy.2 hx.2, he x, he y]

/-- A continuous signed square root has a continuous *extended* upper
right derivate at zero but no finite derivative there. -/
theorem exercise_7_13_10_b_infinite :
    ∃ f : ℝ → ℝ, Continuous f ∧ ContinuousAt (UpperRightDini f) 0 ∧
      UpperRightDini f 0 = ⊤ ∧ ¬ DifferentiableAt ℝ f 0 := by
  let f (t : ℝ) := Real.sqrt t - Real.sqrt (-t)
  have hf : Continuous f := Real.continuous_sqrt.sub (Real.continuous_sqrt.comp continuous_id.neg)
  have hlarge (c : EReal) (hc : c < ⊤) : ∀ᶠ x in 𝓝 (0 : ℝ), c < UpperRightDini f x := by
    obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real hc
    exact (signedRootLargeSlopes r).mono fun _ ht => hr.trans_le ht
  have htop : UpperRightDini f 0 = ⊤ := by
    by_contra hn
    exact (lt_irrefl _) (hlarge _ (lt_top_iff_ne_top.mpr hn)).self_of_nhds
  refine ⟨f, hf, ?_, htop, ?_⟩
  · change Tendsto (UpperRightDini f) (𝓝 0) (𝓝 (UpperRightDini f 0))
    rw [htop]
    exact tendsto_order.mpr ⟨hlarge, fun _ h => (not_top_lt h).elim⟩
  · intro hd
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
    have he : UpperRightDini f 0 = ((deriv f 0 : ℝ) : EReal) := (EReal.tendsto_coe.mpr ht).limsup_eq
    exact EReal.coe_ne_top _ (he.symm.trans htop)

abbrev ContinuousInfiniteDiniDerivateNeedNotGiveDifferentiability :=
  exercise_7_13_10_b_infinite

/-- At a right-continuous jump the upper right derivate sees no jump.
Zero bounds it above, but does not bound the secants above. -/
theorem exercise_7_13_10_c :
    ∃ f : ℝ → ℝ, ¬ ContinuousOn f (Ioo (-1) 1) ∧
      (∀ x ∈ Ioo (-1) 1, UpperRightDini f x ≤ 0) ∧
      (∃ x ∈ Ioo (-1) 1, ∃ y ∈ Ioo (-1) 1, x ≠ y ∧ 0 < (slope f x y : EReal)) ∧
      ContinuousAt (UpperRightDini f) 0 ∧ UpperRightDini f 0 = 0 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  let f (t : ℝ) := if t < 0 then (0 : ℝ) else 1
  have hD : UpperRightDini f = fun _ => 0 := by
    funext x
    have hright : ∀ᶠ y in 𝓝[>] x, f y = f x := by
      by_cases hx : x < 0
      · exact (nhdsGT_basis x).eventually_iff.mpr
          ⟨0, hx, fun y hy => by simp [f, hx, hy.2]⟩
      · exact eventually_nhdsWithin_of_forall fun y hy => by
          simp [f, hx, (lt_of_le_of_lt (le_of_not_gt hx) (show x < y from hy)).not_gt]
    have ht : Tendsto (fun y => (slope f x y : EReal)) (𝓝[>] x) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (hright.mono fun y hy => ?_)
      simp [slope_def_field, hy]
    exact ht.limsup_eq
  have hn : ¬ ContinuousAt f 0 := by
    intro hc
    have hl : Tendsto f (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp [f, show t < 0 from ht]
    have he := tendsto_nhds_unique hl (hc.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [f] at he
  refine ⟨f, fun hc => hn (hc.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))),
    ?_, ?_, ?_, ?_, fun hd => hn hd.continuousAt⟩
  · rw [hD]
    simp
  · refine ⟨-1 / 2, by norm_num [mem_Ioo], 0, by norm_num [mem_Ioo], by norm_num, ?_⟩
    rw [EReal.coe_pos]
    norm_num [slope_def_field, f]
  · rw [hD]
    exact continuousAt_const
  · rw [hD]

abbrev JumpDefeatsDiniBoundsAndDifferentiability := exercise_7_13_10_c

end Bruckner.ElementaryRealAnalysis.Chapter07
