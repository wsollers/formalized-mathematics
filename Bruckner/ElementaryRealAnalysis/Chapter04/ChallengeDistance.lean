import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Bornology.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.DenselyOrdered

/-! §4.7, Exercises 8–10. Distance from a set and two local-to-global problems. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set
open scoped Topology

noncomputable section

abbrev exercise_4_7_8_definition (E : Set ℝ) (x : ℝ) := Metric.infDist x E
abbrev DistanceFromRealSet := exercise_4_7_8_definition

theorem exercise_4_7_8 (E : Set ℝ) (hE : E.Nonempty) (x : ℝ) :
    IsGLB ((fun e => |x - e|) '' E) (DistanceFromRealSet E x) := by
  exact Metric.isGLB_infDist (x := x) hE

abbrev DistanceFromSetIsInfimum := exercise_4_7_8

theorem exercise_4_7_8_a (E : Set ℝ) (x : ℝ) (hx : x ∈ E) :
    DistanceFromRealSet E x = 0 := by
  exact Metric.infDist_zero_of_mem hx

abbrev DistanceVanishesOnSet := exercise_4_7_8_a

theorem exercise_4_7_8_b (E : Set ℝ) (hE : E.Nonempty) (x : ℝ) :
    DistanceFromRealSet E x = 0 ↔ x ∈ closure E := by
  exact (Metric.mem_closure_iff_infDist_zero hE).symm

abbrev DistanceVanishesExactlyOnClosure := exercise_4_7_8_b

theorem exercise_4_7_8_c (E : Set ℝ) (hE : E.Nonempty) (hc : IsClosed E) :
    {x | 0 < DistanceFromRealSet E x} = Eᶜ := by
  ext x
  exact (hc.notMem_iff_infDist_pos hE).symm

abbrev PositiveDistanceLocusOfClosedSet := exercise_4_7_8_c

theorem exercise_4_7_9 (f : ℝ → ℝ)
    (hf : ∀ a : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < |x - a| → |x - a| < δ →
      |f x - f a| < |x - a|) :
    ∀ x y : ℝ, x ≠ y → |f x - f y| < |x - y| := by
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hf a
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx
    rcases eq_or_ne x a with rfl | hne
    · simpa using hε
    obtain ⟨hxδ, hxε⟩ := lt_min_iff.mp hx
    exact (h x (abs_pos.mpr (sub_ne_zero.mpr hne)) hxδ).trans hxε
  have ordered (a b : ℝ) (hab : a < b) : |f b - f a| < |b - a| := by
    rw [abs_of_pos (sub_pos.mpr hab)]
    apply lt_of_not_ge
    intro hbad
    let g : ℝ → ℝ := fun t => dist (f t) (f a) - t
    have hg : Continuous g := (hc.dist continuous_const).sub continuous_id
    -- A failure at b would make g b ≥ g a, so some maximum occurs after a.
    obtain ⟨z, hz, hmax⟩ : ∃ z ∈ Ioc a b, IsMaxOn g (Icc a b) z := by
      obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
        hg.continuousOn
      rcases ht.1.eq_or_lt with he | hlt
      · subst t
        have hga : g a ≤ g b := by
          change dist (f a) (f a) - a ≤ dist (f b) (f a) - b
          rw [dist_self, Real.dist_eq]
          linarith
        exact ⟨b, ⟨hab, le_rfl⟩, isMaxOn_iff.mpr fun u hu =>
          (isMaxOn_iff.mp hm u hu).trans hga⟩
      · exact ⟨t, ⟨hlt, ht.2⟩, hm⟩
    obtain ⟨δ, hδ, h⟩ := hf z
    obtain ⟨w, hw, hwz⟩ := exists_between (max_lt hz.1 (sub_lt_self z hδ))
    obtain ⟨haw, hzw⟩ := max_lt_iff.mp hw
    have hd : |w - z| = z - w := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hwz)]
    have hfw : dist (f w) (f z) < z - w := by
      rw [Real.dist_eq, ← hd]
      exact h w (by rw [hd]; exact sub_pos.mpr hwz) (by rw [hd]; linarith)
    have hm := isMaxOn_iff.mp hmax w ⟨haw.le, hwz.le.trans hz.2⟩
    dsimp only [g] at hm
    linarith [dist_triangle_left (f z) (f a) (f w)]
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact ordered x y h
  · exact ordered y x h

abbrev LocallyStrictDistanceDecreaseIsGlobal := exercise_4_7_9

theorem exercise_4_7_10 (E : Set ℝ) (f : E → ℝ)
    (hf : ∀ e : E, ∃ ε : ℝ, 0 < ε ∧ ∀ x : E,
      (x : ℝ) ∈ Ioo ((e : ℝ) - ε) ((e : ℝ) + ε) → ε < f x)
    (hE : IsCompact E) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : E, c < f e := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  suffices ∃ c : ℝ, 0 < c ∧ ∀ e ∈ (Set.univ : Set E), c < f e by
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, hc, fun e => h e (mem_univ _)⟩
  apply (isCompact_univ : IsCompact (Set.univ : Set E)).induction_on (p := fun S : Set E =>
    ∃ c : ℝ, 0 < c ∧ ∀ e ∈ S, c < f e)
  · exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
  · rintro S T hST ⟨c, hc, h⟩
    exact ⟨c, hc, fun e he => h e (hST he)⟩
  · rintro S T ⟨c, hc, h⟩ ⟨d, hd, k⟩
    refine ⟨min c d, lt_min hc hd, ?_⟩
    rintro e (he | he)
    · exact (min_le_left c d).trans_lt (h e he)
    · exact (min_le_right c d).trans_lt (k e he)
  · intro e _
    obtain ⟨ε, hε, h⟩ := hf e
    refine ⟨Subtype.val ⁻¹' Ioo ((e : ℝ) - ε) ((e : ℝ) + ε), ?_, ε, hε, h⟩
    exact mem_nhdsWithin_of_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)))

abbrev CompactLocalPositiveBoundsGiveUniformBound := exercise_4_7_10

theorem exercise_4_7_10_not_closed :
    ∃ (E : Set ℝ) (f : E → ℝ), ¬ IsClosed E ∧ Bornology.IsBounded E ∧
      (∀ e : E, ∃ ε : ℝ, 0 < ε ∧ ∀ x : E,
        (x : ℝ) ∈ Ioo ((e : ℝ) - ε) ((e : ℝ) + ε) → ε < f x) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ e : E, c < f e := by
  refine ⟨Ioc 0 1, fun e => e.val, fun hc => zero_lt_one.not_ge (isClosed_Ioc_iff.mp hc),
    Metric.isBounded_Ioc _ _, ?_, ?_⟩
  · intro e
    refine ⟨(e : ℝ) / 2, half_pos e.property.1, ?_⟩
    intro x hx
    change (e : ℝ) / 2 < (x : ℝ)
    linarith [hx.1]
  · rintro ⟨c, hc, h⟩
    exact (min_le_left c 1).not_gt (h ⟨min c 1, lt_min hc zero_lt_one, min_le_right _ _⟩)

abbrev LocalPositiveBoundsFailWithoutClosedness := exercise_4_7_10_not_closed

theorem exercise_4_7_10_unbounded :
    ∃ (E : Set ℝ) (f : E → ℝ), IsClosed E ∧ ¬ Bornology.IsBounded E ∧
      (∀ e : E, ∃ ε : ℝ, 0 < ε ∧ ∀ x : E,
        (x : ℝ) ∈ Ioo ((e : ℝ) - ε) ((e : ℝ) + ε) → ε < f x) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ e : E, c < f e := by
  refine ⟨Ici 1, fun e => 1 / e.val, isClosed_Ici, ?_, ?_, ?_⟩
  · intro hb
    obtain ⟨b, h⟩ := hb.bddAbove
    exact (lt_add_of_pos_right b zero_lt_one).not_ge
      ((le_max_right (1 : ℝ) (b + 1)).trans (h (mem_Ici.mpr (le_max_left _ _))))
  · intro e
    have he : 0 < (e : ℝ) := zero_lt_one.trans_le e.property
    refine ⟨min 1 (1 / ((e : ℝ) + 1)), lt_min zero_lt_one (by positivity), ?_⟩
    intro x hx
    have hx' : (x : ℝ) < (e : ℝ) + 1 :=
      hx.2.trans_le (add_le_add le_rfl (min_le_left _ _))
    exact (min_le_right _ _).trans_lt
      (one_div_lt_one_div_of_lt (zero_lt_one.trans_le x.property) hx')
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    exact hn.not_ge (h ⟨(n : ℝ) + 1, mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩).le

abbrev LocalPositiveBoundsFailWithoutBoundedness := exercise_4_7_10_unbounded

end

end Bruckner.ElementaryRealAnalysis.Chapter04
