import Bruckner.ElementaryRealAnalysis.Chapter06.CantorFunction
import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDense
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Semicontinuity.Basic

/-! ## §6.5.3 — Exceptional sets for zero derivatives (PDF 392–394)

`HasDerivAt f 0 x` asserts existence as well as the value of the derivative.
The finite-exception argument in Exercise 6.5.12 subdivides the interval;
the further countable-exception assertion in the text needs a different proof.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology

theorem p392_l16 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    EqOn f (fun _ => f a) (Icc a b) := by
  intro x hx
  change f x = f a
  rcases hx.1.eq_or_lt with he | hax
  · exact congrArg f he.symm
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hax
    (hf.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩)
  have h := (eq_div_iff (sub_pos.mpr hax).ne').mp he
  linarith

abbrev ZeroDerivativeForcesConstancyByMeanValue := @p392_l16

private lemma finiteEndpointEquality (f : ℝ → ℝ) (E : Set ℝ) (hE : E.Finite) :
    ∀ a b : ℝ, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ t ∈ Ioo a b \ E, HasDerivAt f 0 t) → f b = f a := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro a b hab hf hd
    exact p392_l16 hf (fun t ht => hd t ⟨ht, notMem_empty t⟩) (right_mem_Icc.mpr hab)
  | @insert c E _ _ ih =>
    intro a b hab hf hd
    have step (t : ℝ) (ht : t ∈ Ioo a b) (hne : t ≠ c) (hout : t ∉ E) :
        HasDerivAt f 0 t :=
      hd t ⟨ht, fun h => (mem_insert_iff.mp h).elim hne hout⟩
    by_cases hc : c ∈ Ioo a b
    · have hl : f c = f a := by
        refine ih a c hc.1.le (hf.mono (Icc_subset_Icc le_rfl hc.2.le)) ?_
        rintro t ⟨⟨hat, htc⟩, ht⟩
        exact step t ⟨hat, htc.trans hc.2⟩ htc.ne ht
      have hr : f b = f c := by
        refine ih c b hc.2.le (hf.mono (Icc_subset_Icc hc.1.le le_rfl)) ?_
        rintro t ⟨⟨hct, htb⟩, ht⟩
        exact step t ⟨hc.1.trans hct, htb⟩ hct.ne' ht
      exact hr.trans hl
    · refine ih a b hab hf ?_
      rintro t ⟨ht, hout⟩
      exact step t ht (fun e => hc (e ▸ ht)) hout

theorem p392_l18 {f : ℝ → ℝ} {a b : ℝ} {E : Set ℝ} (hE : E.Finite)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b \ E, HasDerivAt f 0 t) :
    EqOn f (fun _ => f a) (Icc a b) := by
  intro x hx
  refine finiteEndpointEquality f E hE a x hx.1 (hf.mono (Icc_subset_Icc le_rfl hx.2)) ?_
  rintro t ⟨⟨hat, htx⟩, hout⟩
  exact hd t ⟨⟨hat, htx.trans_le hx.2⟩, hout⟩

abbrev ZeroDerivativeExceptAtFinitelyManyPoints := @p392_l18

theorem exercise_6_5_12 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ((∀ t ∈ Ioo a b, HasDerivAt f 0 t) → EqOn f (fun _ => f a) (Icc a b)) ∧
    (∀ E : Set ℝ, E.Finite → (∀ t ∈ Ioo a b \ E, HasDerivAt f 0 t) →
      EqOn f (fun _ => f a) (Icc a b)) :=
  ⟨p392_l16 hf, fun _ hE => p392_l18 hE hf⟩

abbrev MeanValueProofAndItsFiniteExceptionExtension := @exercise_6_5_12

/-- If the endpoints rise, tilt the graph down by half its secant slope.
Choose a level missed by all exceptional points. At its last crossing the
right slopes of the original function cannot tend to zero. -/
private lemma noRise {f : ℝ → ℝ} {a b : ℝ} {E : Set ℝ} (hE : E.Countable)
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ E, HasDerivAt f 0 t) : f b ≤ f a := by
  by_contra! hrise
  let m := (f b - f a) / (2 * (b - a))
  have hden : 0 < 2 * (b - a) := mul_pos (by norm_num) (sub_pos.mpr hab)
  have hm : 0 < m := div_pos (sub_pos.mpr hrise) hden
  have he : m * (2 * (b - a)) = f b - f a := div_mul_cancel₀ _ hden.ne'
  let g := fun t => f t - m * t
  have hg : ContinuousOn g (Icc a b) := hf.sub (continuousOn_const.mul continuousOn_id)
  have hr : g a < g b := by
    dsimp [g]
    linarith only [he, hrise]
  obtain ⟨q, hq, haq, hqb⟩ := ((hE.image g).dense_compl ℝ).exists_between hr
  have hk := hg.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc q
  obtain ⟨c, hc⟩ := hk.exists_isGreatest ⟨a, left_mem_Icc.mpr hab.le, haq.le⟩
  have hac := hc.1.1.1
  have hcb := hc.1.1.2
  have hcq : g c ≤ q := hc.1.2
  have heq : g c = q := by
    obtain ⟨d, hd', hdq⟩ := intermediate_value_Icc hcb
      (hg.mono (Icc_subset_Icc hac le_rfl)) (show q ∈ Icc (g c) (g b) from ⟨hcq, hqb.le⟩)
    have hdc : d ≤ c := hc.2 ⟨⟨hac.trans hd'.1, hd'.2⟩, hdq.le⟩
    rw [le_antisymm hd'.1 hdc, hdq]
  have hac' : a < c := hac.lt_of_ne (fun h => haq.ne ((congrArg g h).trans heq))
  have hcb' : c < b := hcb.lt_of_ne (fun h => hqb.ne (heq.symm.trans (congrArg g h)))
  have hd' := hd c ⟨⟨hac', hcb'⟩, fun h => hq ⟨c, h, heq⟩⟩
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd').2
  obtain ⟨t, ht, hlt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hcb')).and
    (hs.eventually (gt_mem_nhds hm))).exists
  change slope f c t < m at hlt
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr ht.1)] at hlt
  have htq : g t ≤ q := by
    rw [← heq]
    dsimp [g]
    linarith only [hlt]
  exact ht.1.not_ge (hc.2 ⟨⟨hac.trans ht.1.le, ht.2.le⟩, htq⟩)

theorem p392_l19 {f : ℝ → ℝ} {a b : ℝ} {E : Set ℝ} (hE : E.Countable)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b \ E, HasDerivAt f 0 t) :
    EqOn f (fun _ => f a) (Icc a b) := by
  intro x hx
  change f x = f a
  rcases hx.1.eq_or_lt with he | hax
  · exact congrArg f he.symm
  have hc := hf.mono (Icc_subset_Icc (le_refl a) hx.2)
  have hd' : ∀ t ∈ Ioo a x \ E, HasDerivAt f 0 t :=
    fun t ht => hd t ⟨⟨ht.1.1, ht.1.2.trans_le hx.2⟩, ht.2⟩
  have hn : ∀ t ∈ Ioo a x \ E, HasDerivAt (-f) 0 t := by
    intro t ht
    simpa only [neg_zero] using (hd' t ht).neg
  exact le_antisymm (noRise (f := f) hE hax hc hd') (neg_le_neg_iff.mp (noRise (f := -f) hE hax hc.neg hn))

abbrev ZeroDerivativeExceptAtCountablyManyPoints := @p392_l19

theorem p392_l23 (w : List Bool) (x : ℝ) (hx : x ∈ CantorGapInterval w) :
    HasDerivAt CantorFunction 0 x := by
  apply (hasDerivAt_const x (CantorStepHeight w)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact p391_l33 w ht

abbrev CantorFunctionHasZeroDerivativeOnEachGap := p392_l23

theorem p392_l24 :
    IsNowhereDense cantorSet ∧ ¬ cantorSet.Countable ∧
    ContinuousOn CantorFunction (Icc 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1 \ cantorSet, HasDerivAt CantorFunction 0 x) ∧
    ¬ ∃ c : ℝ, EqOn CantorFunction (fun _ => c) (Icc 0 1) := by
  refine ⟨p376_l24.2, exercise_6_5_11_d.2, exercise_6_5_11_c, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, _⟩ := (p392_l04_gaps.2 x).mp hx
    exact p392_l23 w x hw
  · rintro ⟨c, hc⟩
    have h₀ : CantorFunction 0 = c := hc (left_mem_Icc.mpr zero_le_one)
    have h₁ : CantorFunction 1 = c := hc (right_mem_Icc.mpr zero_le_one)
    rw [p392_l05.1] at h₀
    rw [p391_l26.2.2.2.1] at h₁
    exact zero_ne_one (h₀.trans h₁.symm)

abbrev NowhereDenseDerivativeExceptionsDoNotForceConstancy := p392_l24

end Bruckner.ElementaryRealAnalysis.Chapter06
