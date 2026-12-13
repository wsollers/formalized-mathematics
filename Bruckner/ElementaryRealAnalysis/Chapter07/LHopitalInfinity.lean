import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-! §7.11.3 and Exercises 7.11.6–7. The denominator diverges but the
numerator has no limit hypothesis. `TendstoIxxClass Icc J J` lets us fix
one endpoint of a short chord on a side or a tail. For a deleted
neighborhood we take the two sides separately, never crossing the hole. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {f g f' g' : ℝ → ℝ} {a r p q L : ℝ} {J K : Filter ℝ}

theorem p485_l08 [TendstoIxxClass Icc J J]
    (hf : ∀ᶠ x in J, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in J, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in J, g' x ≠ 0) (hr : ∀ᶠ x in J, f' x / g' x < r) :
    ∃ T ∈ J, ∀ x ∈ T, ∀ y ∈ T, x < y →
      ∃ c ∈ Ioo x y, g x ≠ g y ∧ g' c ≠ 0 ∧
        (f x - f y) / (g x - g y) = f' c / g' c ∧ f' c / g' c < r := by
  let S := {z | HasDerivAt f (f' z) z ∧ HasDerivAt g (g' z) z ∧ g' z ≠ 0 ∧ f' z / g' z < r}
  have hS : S ∈ J := hf.and (hg.and (hn.and hr))
  have hI : Tendsto (fun z : ℝ × ℝ => Icc z.1 z.2) (J ×ˢ J) J.smallSets :=
    tendsto_fst.Icc tendsto_snd
  obtain ⟨T, hT, h⟩ := eventually_prod_self_iff'.mp (tendsto_smallSets_iff.mp hI S hS)
  refine ⟨T, hT, ?_⟩
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ S := h x hx y hy
  have ho : Ioo x y ⊆ S := Ioo_subset_Icc_self.trans hsub
  have hcf : ContinuousOn f (Icc x y) := fun _ hz => (hsub hz).1.continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Icc x y) := fun _ hz => (hsub hz).2.1.continuousAt.continuousWithinAt
  have hdg : ∀ z ∈ Ioo x y, HasDerivAt g (g' z) z := fun _ hz => (ho hz).2.1
  have hne : g x ≠ g y := by
    intro he
    obtain ⟨c, hc, hc₀⟩ := exists_hasDerivAt_eq_zero hxy hcg he hdg
    exact (ho hc).2.2.1 hc₀
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hxy hcg hdg
    f f' hcf (fun _ hz => (ho hz).1)
  have hc₀ := (ho hc).2.2.1
  refine ⟨c, hc, hne, hc₀, ?_, (ho hc).2.2.2⟩
  rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_div_iff (sub_ne_zero.mpr hne.symm) hc₀,
    mul_comm (f' c)]
  exact he

abbrev CauchyChordRatioBelowDerivativeBound := @p485_l08

theorem p485_l15 [J.NeBot] [TendstoIxxClass Icc J J]
    (hf : ∀ᶠ x in J, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in J, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in J, g' x ≠ 0) (hdivg : Tendsto g J atTop ∨ Tendsto g J atBot)
    (hr : ∀ᶠ x in J, f' x / g' x < r) (hrq : r < q) :
    ∀ᶠ x in J, f x / g x < q := by
  obtain ⟨T, hT, hchord⟩ := p485_l08 hf hg hn hr
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hT
  have hne : ∀ᶠ x in J, g x ≠ 0 :=
    hdivg.elim (fun h => h.eventually_ne_atTop 0) (fun h => h.eventually_ne_atBot 0)
  have hdiv (b : ℝ) : Tendsto (fun x => b / g x) J (𝓝 0) :=
    hdivg.elim (fun h => h.const_div_atTop b) (fun h => h.const_div_atBot b)
  -- This factor tends to one for either sign of infinity.
  have hw : Tendsto (fun x => (g x - g y) / g x) J (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv (g y))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hne] with x hx
    rw [sub_div, div_self hx]
  have hb : Tendsto (fun x => r * ((g x - g y) / g x) + f y / g x) J (𝓝 r) := by
    simpa only [mul_one, add_zero] using (hw.const_mul r).add (hdiv (f y))
  filter_upwards [hT, (tendsto_order.mp hw).1 0 zero_lt_one, (tendsto_order.mp hb).2 q hrq]
    with x hx hp hq
  have hdiff : g x - g y ≠ 0 := by
    intro he
    rw [he, zero_div] at hp
    exact lt_irrefl _ hp
  have hxy : x ≠ y := fun he => hdiff (sub_eq_zero.mpr (congrArg g he))
  have hlt : (f x - f y) / (g x - g y) < r := by
    rcases hxy.lt_or_gt with h | h
    · obtain ⟨c, _, _, _, he, hc⟩ := hchord x hx y hy h
      exact he.trans_lt hc
    · obtain ⟨c, _, _, _, he, hc⟩ := hchord y hy x hx h
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact he.trans_lt hc
  calc
    f x / g x = (f x - f y) / (g x - g y) * ((g x - g y) / g x) + f y / g x := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hdiff, ← add_div, sub_add_cancel]
    _ < r * ((g x - g y) / g x) + f y / g x :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hlt hp) le_rfl
    _ < q := hq

abbrev FixedChordTransfersStrictUpperBounds := @p485_l15

theorem p485_l30 [J.NeBot] [TendstoIxxClass Icc J J]
    (hf : ∀ᶠ x in J, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in J, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in J, g' x ≠ 0) (hdivg : Tendsto g J atTop ∨ Tendsto g J atBot)
    (hr : ∀ᶠ x in J, r < f' x / g' x) (hpr : p < r) :
    ∀ᶠ x in J, p < f x / g x := by
  have hneg : ∀ᶠ x in J, (-f') x / g' x < -r := by
    simpa only [Pi.neg_apply, neg_div, neg_lt_neg_iff] using hr
  have h := p485_l15 (f := -f) (f' := -f') (hf.mono fun _ hx => hx.neg)
    hg hn hdivg hneg (neg_lt_neg hpr)
  simpa only [Pi.neg_apply, neg_div, neg_lt_neg_iff] using h

abbrev FixedChordTransfersStrictLowerBounds := @p485_l30

theorem p484_l33 [J.NeBot] [TendstoIxxClass Icc J J]
    (hf : ∀ᶠ x in J, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in J, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in J, g' x ≠ 0) (hdivg : Tendsto g J atTop ∨ Tendsto g J atBot)
    (hK : (∃ L : ℝ, K = 𝓝 L) ∨ K = atTop ∨ K = atBot)
    (hr : Tendsto (fun x => f' x / g' x) J K) :
    Tendsto (fun x => f x / g x) J K := by
  rcases hK with ⟨L, rfl⟩ | rfl | rfl
  · apply tendsto_order.mpr
    constructor
    · intro p hp
      obtain ⟨r, hpr, hrL⟩ := exists_between hp
      exact p485_l30 hf hg hn hdivg ((tendsto_order.mp hr).1 r hrL) hpr
    · intro q hq
      obtain ⟨r, hLr, hrq⟩ := exists_between hq
      exact p485_l15 hf hg hn hdivg ((tendsto_order.mp hr).2 r hLr) hrq
  · refine tendsto_atTop.mpr fun p => ?_
    exact (p485_l30 hf hg hn hdivg (hr.eventually_gt_atTop (p + 1))
      (lt_add_one p)).mono fun _ h => h.le
  · refine tendsto_atBot.mpr fun q => ?_
    exact (p485_l15 hf hg hn hdivg (hr.eventually_lt_atBot (q - 1))
      (sub_lt_self q zero_lt_one)).mono fun _ h => h.le

abbrev LHopitalDivergentDenominatorAlongOneSideOrTail := @p484_l33

theorem p484_l37 (hf : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[>] a, g' x ≠ 0)
    (hdivg : Tendsto g (𝓝[>] a) atTop)
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[>] a) (𝓝 L)) (hp : p < L) (hq : L < q) :
    ∃ δ > 0, ∀ x ∈ Ioo a (a + δ), p < f x / g x ∧ f x / g x < q := by
  have ht := tendsto_order.mp (p484_l33 hf hg hn (Or.inl hdivg) (Or.inl ⟨L, rfl⟩) hr)
  obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((ht.1 p hp).and (ht.2 q hq))
  refine ⟨b - a, sub_pos.mpr hb, ?_⟩
  rw [add_sub_cancel]
  exact fun _ hx => hs hx

abbrev RightHandQuotientTrappedBetweenStrictBounds := @p484_l37

private theorem divergentDenominatorPunctured (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hdivg : Tendsto g (𝓝[≠] a) atTop ∨ Tendsto g (𝓝[≠] a) atBot)
    (hK : (∃ L : ℝ, K = 𝓝 L) ∨ K = atTop ∨ K = atBot)
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[≠] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) K := by
  simp only [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup, eventually_sup] at hf hg hn hdivg hr ⊢
  exact ⟨p484_l33 hf.1 hg.1 hn.1 (hdivg.imp And.left And.left) hK hr.1,
    p484_l33 hf.2 hg.2 hn.2 (hdivg.imp And.right And.right) hK hr.2⟩

theorem theorem_7_42 (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hdivg : Tendsto g (𝓝[≠] a) atTop)
    (hK : (∃ L : ℝ, K = 𝓝 L) ∨ K = atTop ∨ K = atBot)
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[≠] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) K :=
  divergentDenominatorPunctured hf hg hn (Or.inl hdivg) hK hr

abbrev LHopitalDivergentDenominator := @theorem_7_42

theorem exercise_7_11_6 (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x) (hn : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hdivg : Tendsto g (𝓝[≠] a) atTop) (hK : K = atTop ∨ K = atBot)
    (hr : Tendsto (fun x => f' x / g' x) (𝓝[≠] a) K) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) K :=
  theorem_7_42 hf hg hn hdivg (Or.inr hK) hr

abbrev LHopitalInfiniteDerivativeRatio := @exercise_7_11_6

theorem exercise_7_11_7
    (hJ : J = atTop ∨ J = atBot ∨ ∃ a : ℝ, J = 𝓝[≠] a ∨ J = 𝓝[>] a ∨ J = 𝓝[<] a)
    (hf : ∀ᶠ x in J, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in J, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in J, g' x ≠ 0) (hdivg : Tendsto g J atTop ∨ Tendsto g J atBot)
    (hK : (∃ L : ℝ, K = 𝓝 L) ∨ K = atTop ∨ K = atBot)
    (hr : Tendsto (fun x => f' x / g' x) J K) :
    Tendsto (fun x => f x / g x) J K := by
  rcases hJ with rfl | rfl | ⟨a, rfl | rfl | rfl⟩
  · exact p484_l33 hf hg hn hdivg hK hr
  · exact p484_l33 hf hg hn hdivg hK hr
  · exact divergentDenominatorPunctured hf hg hn hdivg hK hr
  · exact p484_l33 hf hg hn hdivg hK hr
  · exact p484_l33 hf hg hn hdivg hK hr

abbrev LHopitalBothInfiniteEndsAndDenominatorSigns := @exercise_7_11_7

end Bruckner.ElementaryRealAnalysis.Chapter07
