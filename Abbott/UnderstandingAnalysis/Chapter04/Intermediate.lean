import Abbott.UnderstandingAnalysis.Chapter04.Images
import Abbott.UnderstandingAnalysis.Chapter04.Counterexamples

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
variable {a b : ℝ} {f : ℝ → ℝ}
def IVP (f : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → Ioo (f x) (f y) ∪ Ioo (f y) (f x) ⊆ f '' Ioo x y

theorem definition_4_5_3 (h : ContinuousOn f (Icc a b)) : IVP f (Icc a b) :=
  fun _ hx _ hy hxy _ ht => theorem_4_5_1 hxy.le (h.mono (Icc_subset_Icc hx.1 hy.2)) ht
abbrev IntermediateProperty := @definition_4_5_3

theorem theorem_P150L034 : IVP (fun x : ℝ => sin (1/x)) (Icc 0 1) ∧
    ¬ ContinuousWithinAt (fun x : ℝ => sin (1/x)) (Icc 0 1) 0 := by
  let g := fun x : ℝ => sin (1/x)
  have h : 0 < 2*π := by positivity
  have ht : ∀ a, Tendsto (phase a (2*π)) atTop (𝓝 0) :=
    fun a => (phaseLimit a h).mono_right nhdsWithin_le_nhds
  have hc : ContinuousOn g (Ioi 0) := continuous_sin.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun x hx => (show 0 < x from hx).ne')
  constructor
  · intro x hx y _ hxy L hL
    have hp : 0 < y := hx.1.trans_lt hxy
    rcases hx.1.eq_or_lt with he|he
    · subst x
      obtain ⟨i,hi⟩ := ((ht (π/2)).eventually (gt_mem_nhds hp)).exists
      obtain ⟨j,hj⟩ := ((ht (π/2+π)).eventually (gt_mem_nhds hp)).exists
      apply isPreconnected_Ioo.intermediate_value
        (show phase (π/2+π) (2*π) j ∈ Ioo 0 y from
          ⟨(phaseInside (by linarith [pi_gt_three]) _).1,hj⟩)
        (show phase (π/2) (2*π) i ∈ Ioo 0 y from
          ⟨(phaseInside (by linarith [pi_gt_three]) _).1,hi⟩) (hc.mono Ioo_subset_Ioi_self)
      unfold g
      rw [phaseSine,phaseSine,sin_add_pi,sin_pi_div_two]
      rcases hL with ⟨l,r⟩|⟨l,r⟩ <;> constructor <;>
        linarith [neg_one_le_sin (1/y),sin_le_one (1/y),neg_one_le_sin (1/(0:ℝ)),sin_le_one (1/(0:ℝ))]
    · exact theorem_4_5_1 hxy.le (hc.mono fun _ hz => he.trans_le hz.1) hL
  · intro hc'
    have ha := hc'.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht (π/2),Eventually.of_forall fun n => Ioo_subset_Icc_self
        (phaseInside (by linarith [pi_gt_three]) n)⟩)
    have eq : g ∘ phase (π/2) (2*π) = fun _ => 1 := by
      funext n; exact (phaseSine _ _).trans sin_pi_div_two
    change Tendsto (g ∘ _) _ (𝓝 (g 0)) at ha
    rw [eq] at ha
    have := tendsto_nhds_unique ha tendsto_const_nhds
    norm_num [g] at this
abbrev SineIntermediateDiscontinuous := @theorem_P150L034

theorem exercise_4_5_3 (hm : MonotoneOn f (Icc a b)) (hi : IVP f (Icc a b)) : ContinuousOn f (Icc a b) := by
  intro x hx
  refine tendsto_order.mpr ⟨fun l hl => ?_,fun u hu => ?_⟩
  · by_cases h : l < f a
    · filter_upwards [self_mem_nhdsWithin] with y hy using h.trans_le (hm ⟨le_rfl,hx.1.trans hx.2⟩ hy hy.1)
    obtain ⟨v,hv,hv'⟩ := exists_between hl
    have ax := hx.1.lt_of_ne (by intro e; subst x; contradiction)
    obtain ⟨z,hz,e⟩ := hi a ⟨le_rfl,hx.1.trans hx.2⟩ x hx ax
      (show v ∈ _ from Or.inl ⟨lt_of_le_of_lt (le_of_not_gt h) hv,hv'⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz.2)] with y hy hzy
    exact (show l < f z by rwa [e]).trans_le (hm ⟨hz.1.le,hz.2.le.trans hx.2⟩ hy hzy.le)
  · by_cases h : f b < u
    · filter_upwards [self_mem_nhdsWithin] with y hy using
        (hm hy ⟨hx.1.trans hx.2,le_rfl⟩ hy.2).trans_lt h
    obtain ⟨v,hv,hv'⟩ := exists_between hu
    have xb := hx.2.lt_of_ne (by intro e; subst x; contradiction)
    obtain ⟨z,hz,e⟩ := hi x hx b ⟨hx.1.trans hx.2,le_rfl⟩ xb
      (show v ∈ _ from Or.inl ⟨hv,hv'.trans_le (le_of_not_gt h)⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz.1)] with y hy hyz
    exact (hm hy ⟨hx.1.trans hz.1.le,hz.2.le⟩ hyz.le).trans_lt (by rwa [e])
abbrev MonotoneIntermediateContinuous := @exercise_4_5_3

def repeats (f : ℝ → ℝ) (A : Set ℝ) :=
  {x ∈ A | ∃ y ∈ A, y ≠ x ∧ f x = f y}
theorem repeatedInterval {A : Set ℝ} [OrdConnected A] (hf : ContinuousOn f A)
    (ha : a ∈ A) (hb : b ∈ A) (h : a < b) (e : f a = f b) :
    ¬ (repeats f A).Countable := by
  intro hc
  have hs : Icc a b ⊆ A := ordConnected_iff.mp (inferInstance : OrdConnected A) a ha b hb h.le
  by_cases hx : ∀ x ∈ Ioo a b, f x = f a
  · exact h.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hc.mono (show Ioo a b ⊆ repeats f A from fun x ht =>
      ⟨hs (Ioo_subset_Icc_self ht),a,ha,ht.1.ne,hx x ht⟩)))
  push Not at hx
  obtain ⟨x,hx,ne⟩ := hx
  have k := hc.image f
  have m : Ioo (f a) (f x) ∪ Ioo (f x) (f a) ⊆ f '' repeats f A := by
    intro t ht
    obtain ⟨y,hy,ey⟩ := theorem_4_5_1 hx.1.le
      (hf.mono ((Icc_subset_Icc le_rfl hx.2.le).trans hs)) ht
    obtain ⟨z,hz,ez⟩ := theorem_4_5_1 (L := t) hx.2.le
      (hf.mono ((Icc_subset_Icc hx.1.le le_rfl).trans hs)) (by rw [← e,union_comm]; exact ht)
    exact ⟨y,⟨hs ⟨hy.1.le,(hy.2.trans hx.2).le⟩,z,hs ⟨(hx.1.trans hz.1).le,hz.2.le⟩,
      (hy.2.trans hz.1).ne',ey.trans ez.symm⟩,ey⟩
  exact ne (le_antisymm (Cardinal.Real.Ioo_countable_iff.mp (k.mono (subset_union_left.trans m)))
    (Cardinal.Real.Ioo_countable_iff.mp (k.mono (subset_union_right.trans m))))

theorem exercise_4_5_4 {A : Set ℝ} [OrdConnected A] (hf : ContinuousOn f A) :
    repeats f A = ∅ ∨ ¬ (repeats f A).Countable := by
  rcases (repeats f A).eq_empty_or_nonempty with h|⟨x,hx,y,hy,ne,e⟩
  · exact Or.inl h
  right
  rcases ne.lt_or_gt with h|h
  · exact repeatedInterval hf hy hx h e.symm
  · exact repeatedInterval hf hx hy h e
abbrev RepeatedOrUncountable := @exercise_4_5_4

theorem exercise_4_5_7 (hf : ContinuousOn f (Icc 0 1)) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ∃ x ∈ Icc (0:ℝ) 1, f x = x := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' zero_le_one (hf.sub continuousOn_id)
    (show (0:ℝ) ∈ _ from ⟨sub_nonpos.mpr (hm (right_mem_Icc.mpr zero_le_one)).2,
      sub_nonneg.mpr (hm (left_mem_Icc.mpr zero_le_one)).1⟩)
  exact ⟨x,hx,sub_eq_zero.mp h⟩
abbrev IntervalFixedPoint := @exercise_4_5_7

theorem exercise_4_5_8 {g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : LeftInvOn g f (Icc a b)) :
    ContinuousOn g (f '' Icc a b) := by
  refine continuousOn_iff_isClosed.mpr fun t ht => ⟨f '' (t ∩ Icc a b),
    ((isCompact_Icc.inter_left ht).image_of_continuousOn (hf.mono inter_subset_right)).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨⟨x,⟨by simpa [mem_preimage,hg hx] using hy,hx⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨ht',hx⟩,rfl⟩,h⟩
    exact ⟨by simpa [mem_preimage,hg hx],h⟩
abbrev ContinuousInverse := @exercise_4_5_8

end Abbott.UnderstandingAnalysis.Chapter04
