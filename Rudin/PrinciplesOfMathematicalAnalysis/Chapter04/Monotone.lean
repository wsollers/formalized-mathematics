import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Discontinuities
import Mathlib.Topology.Order.Monotone

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

variable {a b x y : ℝ}

def definition_4_28 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b)
abbrev MonotoneOnInterval := @definition_4_28

variable {B : Type*} [ConditionallyCompleteLinearOrder B] [TopologicalSpace B] [OrderTopology B]

theorem theorem_4_29 {f : ℝ → B} (h : MonotoneOn f (Ioo a b)) (hx : x ∈ Ioo a b) :
    Tendsto f (𝓝[<] x) (𝓝 (sSup (f '' Ioo a x))) ∧
    Tendsto f (𝓝[>] x) (𝓝 (sInf (f '' Ioo x b))) ∧
    sSup (f '' Ioo a x) ≤ f x ∧ f x ≤ sInf (f '' Ioo x b) := by
  have l : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hx.2.le
  have r : Ioo x b ⊆ Ioo a b := Ioo_subset_Ioo hx.1.le le_rfl
  have hl : f x ∈ upperBounds (f '' Ioo a x) := by
    rintro _ ⟨z, hz, rfl⟩
    exact h (l hz) hx hz.2.le
  have hr : f x ∈ lowerBounds (f '' Ioo x b) := by
    rintro _ ⟨z, hz, rfl⟩
    exact h hx (r hz) hz.1.le
  have nl := nonempty_Ioo.mpr hx.1
  have nr := nonempty_Ioo.mpr hx.2
  exact ⟨(h.mono l).tendsto_nhdsWithin_Ioo_left nl ⟨_, hl⟩,
    (h.mono r).tendsto_nhdsWithin_Ioo_right nr ⟨_, hr⟩,
    csSup_le (nl.image f) hl, le_csInf (nr.image f) hr⟩
abbrev MonotoneSideLimits := @theorem_4_29

theorem theorem_4_29_between {f : ℝ → B} (h : MonotoneOn f (Ioo a b))
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
    sInf (f '' Ioo x b) = sInf (f '' Ioo x y) ∧
    sSup (f '' Ioo a y) = sSup (f '' Ioo x y) ∧
    sInf (f '' Ioo x b) ≤ sSup (f '' Ioo a y) := by
  have n := nonempty_Ioo.mpr hxy
  have hm : MonotoneOn f (Ioo x y) := h.mono (Ioo_subset_Ioo hx.1.le hy.2.le)
  have hb : BddBelow (f '' Ioo x y) := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact h hx ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hz.1.le
  have ht : BddAbove (f '' Ioo x y) := by
    refine ⟨f y, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact h ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hy hz.2.le
  have l := tendsto_nhds_unique (theorem_4_29 h hx).2.1
    (hm.tendsto_nhdsWithin_Ioo_right n hb)
  have r := tendsto_nhds_unique (theorem_4_29 h hy).1 (hm.tendsto_nhdsWithin_Ioo_left n ht)
  obtain ⟨z, hz⟩ := n.image f
  exact ⟨l, r, l.le.trans (((csInf_le hb hz).trans (le_csSup ht hz)).trans r.ge)⟩
abbrev OrderedLimitsAcrossIntermediateInterval := @theorem_4_29_between

variable {f : ℝ → ℝ}

theorem theorem_4_29_decreasing (h : AntitoneOn f (Ioo a b)) (hx : x ∈ Ioo a b) :
    Tendsto f (𝓝[<] x) (𝓝 (sInf (f '' Ioo a x))) ∧
    Tendsto f (𝓝[>] x) (𝓝 (sSup (f '' Ioo x b))) ∧
    f x ≤ sInf (f '' Ioo a x) ∧ sSup (f '' Ioo x b) ≤ f x :=
  theorem_4_29 h.dual_right hx
abbrev DecreasingSideLimits := @theorem_4_29_decreasing

theorem theorem_4_29_reverse (h : AntitoneOn f (Ioo a b)) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) (hxy : x < y) :
    sSup (f '' Ioo x b) = sSup (f '' Ioo x y) ∧
    sInf (f '' Ioo a y) = sInf (f '' Ioo x y) ∧
    sInf (f '' Ioo a y) ≤ sSup (f '' Ioo x b) :=
  theorem_4_29_between h.dual_right hx hy hxy
abbrev OrderedDecreasingLimitsAcrossInterval := @theorem_4_29_reverse

theorem monotone_simple (h : definition_4_28 f a b) (hx : x ∈ Ioo a b)
    (hn : ¬ContinuousAt f x) : definition_4_26 f x := by
  rcases h with hm | hm
  · have H := theorem_4_29 hm hx
    exact ⟨hn, ⟨_, H.1⟩, ⟨_, H.2.1⟩⟩
  have H := theorem_4_29_decreasing hm hx
  exact ⟨hn, ⟨_, H.1⟩, ⟨_, H.2.1⟩⟩
abbrev MonotoneDiscontinuitiesSimple := @monotone_simple

theorem theorem_4_30_tags (h : MonotoneOn f (Ioo a b)) :
    ∃ tag : {x ∈ Ioo a b | ¬ContinuousAt f x} → ℚ, StrictMono tag ∧
      ∀ x, sSup (f '' Ioo a x.val) < (tag x : ℝ) ∧
        (tag x : ℝ) < sInf (f '' Ioo x.val b) := by
  have gap (x : {x ∈ Ioo a b | ¬ContinuousAt f x}) :
      sSup (f '' Ioo a x.val) < sInf (f '' Ioo x.val b) := by
    obtain ⟨l, r, H, K⟩ := theorem_4_29 h x.property.1
    by_contra! he
    apply x.property.2
    apply continuousAt_iff_continuous_left'_right'.mpr
    rw [le_antisymm H (K.trans he)] at l
    rw [le_antisymm (he.trans H) K] at r
    exact ⟨l, r⟩
  choose tag ht using fun x => exists_rat_btwn (gap x)
  refine ⟨tag, fun x y hxy => ?_, ht⟩
  have he := (theorem_4_29_between h x.property.1 y.property.1 hxy).2.2
  exact Rat.cast_lt.mp (((ht x).2.trans_le he).trans (ht y).1)
abbrev StrictlyOrderedRationalJumpTags := @theorem_4_30_tags

theorem theorem_4_30 (h : definition_4_28 f a b) :
    Set.Countable {x ∈ Ioo a b | ¬ContinuousAt f x} := by
  rcases h with hm | hm
  · obtain ⟨tag, ht, _⟩ := theorem_4_30_tags hm
    exact Set.countable_coe_iff.mp ht.injective.countable
  apply hm.countable_not_continuousWithinAt.mono
  exact fun x hx => ⟨hx.1, fun hc => hx.2 (hc.continuousAt (isOpen_Ioo.mem_nhds hx.1))⟩
abbrev CountableMonotoneDiscontinuities := @theorem_4_30

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
