import Bruckner.ElementaryRealAnalysis.Chapter04.DerivedExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobalFurther
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremes
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Int

/-! §5.10. Exceptional points of arbitrary real functions and the extreme
cluster values on a punctured domain (PDF 363–364, Note 146 on PDF 372). -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Set
open scoped Topology

/-- If the right upper limit is below a rational cut, then at every point
of some interval immediately to the right the left upper limit is at most
that cut. Thus the center is right-isolated among points above the cut. -/
theorem exercise_5_10_8 (f : ℝ → ℝ) :
    {x : ℝ | limsup (fun y => (f y : EReal)) (𝓝[<] x) >
      limsup (fun y => (f y : EReal)) (𝓝[>] x)}.Countable := by
  let F : ℝ → EReal := fun y => (f y : EReal)
  let S (q : ℚ) : Set ℝ := {x | ((q : ℝ) : EReal) < limsup F (𝓝[<] x)}
  refine (Set.countable_iUnion fun q : ℚ =>
    countable_setOf_isolated_right_within (s := S q)).mono ?_
  intro x hx
  change limsup F (𝓝[>] x) < limsup F (𝓝[<] x) at hx
  obtain ⟨q, hr, hl⟩ := EReal.exists_rat_btwn_of_lt hx
  refine mem_iUnion.mpr ⟨q, hl, empty_mem_iff_bot.mp ?_⟩
  obtain ⟨b, hxb, hb⟩ := (nhdsGT_basis x).eventually_iff.mp (eventually_lt_of_limsup_lt hr)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio b, Iio_mem_nhds hxb, ?_⟩
  rintro y ⟨hyb, hy, hxy⟩
  have hle : limsup F (𝓝[<] y) ≤ ((q : ℝ) : EReal) := by
    refine limsup_le_of_le (h := (nhdsLT_basis y).eventually_iff.mpr ⟨x, hxy, ?_⟩)
    intro z hz
    exact (hb ⟨hz.1, hz.2.trans hyb⟩).le
  exact (not_lt_of_ge hle hy).elim

abbrev CountableLeftUpperLimitExcess := exercise_5_10_8

/-- The indicator of the integers has a punctured limit of zero at each integer. -/
theorem exercise_5_10_9 :
    ∃ f : ℝ → ℝ, {x : ℝ | (f x : EReal) > limsup (fun y => (f y : EReal)) (𝓝[≠] x) ∨
      (f x : EReal) < liminf (fun y => (f y : EReal)) (𝓝[≠] x)}.Infinite := by
  let Z := range ((↑) : ℤ → ℝ)
  let f := Z.indicator (fun _ => (1 : ℝ))
  have hi : Z.Infinite := infinite_range_of_injective Int.cast_injective
  refine ⟨f, hi.mono ?_⟩
  intro x hx
  left
  obtain ⟨U, hU, hd⟩ := disjoint_nhdsWithin_of_mem_discrete
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range hx
  have ht : Tendsto (fun y => (f y : EReal)) (𝓝[≠] x) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_of_mem hU ?_)
    intro y hy
    have hn : y ∉ Z := disjoint_left.mp hd hy
    simp [f, hn]
  rw [ht.limsup_eq, show f x = 1 from indicator_of_mem hx _, EReal.coe_one]
  exact zero_lt_one

abbrev IntegerSpikesExceedTheUpperLimitInfinitelyOften := exercise_5_10_9

private theorem countable_strict_peaks (F : ℝ → EReal) :
    {x : ℝ | limsup F (𝓝[≠] x) < F x}.Countable := by
  let S (q : ℚ) : Set ℝ := {x | ((q : ℝ) : EReal) < F x}
  refine (Set.countable_iUnion fun q : ℚ => Chapter04.exercise_4_2_25 (S q)).mono ?_
  intro x hx
  change limsup F (𝓝[≠] x) < F x at hx
  obtain ⟨q, hq, hqx⟩ := EReal.exists_rat_btwn_of_lt hx
  refine mem_iUnion.mpr ⟨q, hqx, ?_⟩
  intro hacc
  haveI : (𝓝[S q \ {x}] x).NeBot := (p285_l11 (S q) x).mp hacc
  have hsub : S q \ {x} ⊆ {x}ᶜ := fun _ hy => hy.2
  have h : ∀ᶠ y in 𝓝[S q \ {x}] x, F y < ((q : ℝ) : EReal) :=
    (eventually_lt_of_limsup_lt hq).filter_mono (nhdsWithin_mono x hsub)
  obtain ⟨y, hy, hlt⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact (not_lt_of_ge hlt.le) hy.1

theorem exercise_5_10_10 (f : ℝ → ℝ) :
    {x : ℝ | (f x : EReal) ∉ Icc (liminf (fun y => (f y : EReal)) (𝓝[≠] x))
      (limsup (fun y => (f y : EReal)) (𝓝[≠] x))}.Countable := by
  let F : ℝ → EReal := fun y => (f y : EReal)
  refine ((countable_strict_peaks F).union (countable_strict_peaks (-F))).mono ?_
  intro x hx
  by_cases h : limsup F (𝓝[≠] x) < F x
  · exact Or.inl h
  right
  change limsup (-F) (𝓝[≠] x) < -(F x)
  rw [EReal.limsup_neg, EReal.neg_lt_neg_iff]
  exact lt_of_not_ge fun h' => hx ⟨h', le_of_not_gt h⟩

abbrev CountableValuesOutsideExtremeLimits := exercise_5_10_10

/-- The filter formulation is equivalent to the book's sequence condition
even away from accumulation points. Shift the sequence so *every* term
belongs to the punctured domain, not just the terms in a tail. -/
theorem exercise_5_10_11_definition (E : Set ℝ) (f : ℝ → ℝ) (c : ℝ) (y : EReal) :
    MapClusterPt y (𝓝[E \ {c}] c) (fun t => (f t : EReal)) ↔
      ∃ u : ℕ → ℝ, (∀ n, u n ∈ E \ {c}) ∧ Tendsto u atTop (𝓝 c) ∧
        Tendsto (fun n => (f (u n) : EReal)) atTop (𝓝 y) := by
  constructor
  · intro h
    obtain ⟨u, hfu, hu⟩ := h.exists_seq_tendsto
    obtain ⟨ht, hm⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp hm
    exact ⟨fun n => u (n + N), fun n => hN _ (Nat.le_add_left N n),
      ht.comp (tendsto_add_atTop_nat N), hfu.comp (tendsto_add_atTop_nat N)⟩
  · rintro ⟨u, hm, ht, hfu⟩
    have hu : Tendsto u atTop (𝓝[E \ {c}] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hm⟩
    exact MapClusterPt.of_comp (u := fun t => (f t : EReal)) hu hfu.mapClusterPt

abbrev FunctionClusterValueIffPuncturedSequence := exercise_5_10_11_definition

/-- The least and greatest assertions give both inequalities for every
cluster value and witnesses for the two endpoints, including infinities. -/
theorem exercise_5_10_11 {E : Set ℝ} {c : ℝ} (hc : c ∈ derivedSet E) (f : ℝ → ℝ) :
    let V : Set EReal := {y | ∃ u : ℕ → ℝ, (∀ n, u n ∈ E \ {c}) ∧
      Tendsto u atTop (𝓝 c) ∧ Tendsto (fun n => (f (u n) : EReal)) atTop (𝓝 y)}
    IsLeast V (liminf (fun t => (f t : EReal)) (𝓝[E \ {c}] c)) ∧
      IsGreatest V (limsup (fun t => (f t : EReal)) (𝓝[E \ {c}] c)) := by
  intro V
  refine ⟨?_, exercise_5_3_3 hc f⟩
  haveI : (𝓝[E \ {c}] c).NeBot := (p285_l11 E c).mp hc
  have hV : V = {y | MapClusterPt y (𝓝[E \ {c}] c) (fun t => (f t : EReal))} :=
    Set.ext fun y => (exercise_5_10_11_definition E f c y).symm
  rw [hV]
  exact (p324_l26 f (𝓝[E \ {c}] c)).1

abbrev ExtremeLimitsAreLeastAndGreatestFunctionClusterValues := @exercise_5_10_11

abbrev note_146 := exercise_5_10_8

abbrev OneSidedUpperLimitHintForContinuity := note_146

theorem exercise_5_10_14 (f : ℝ → ℝ) :
    {x | RightContinuityByLimit f x ∧ ¬ LeftContinuityByLimit f x}.Countable := by
  let F : ℝ → EReal := fun y => (f y : EReal)
  refine ((note_146 f).union (note_146 (-f))).mono ?_
  rintro x ⟨hr, hn⟩
  have ht : Tendsto F (𝓝[>] x) (𝓝 (F x)) := EReal.tendsto_coe.mpr hr
  by_cases h : limsup F (𝓝[>] x) < limsup F (𝓝[<] x)
  · exact Or.inl h
  right
  change limsup (-F) (𝓝[>] x) < limsup (-F) (𝓝[<] x)
  rw [EReal.limsup_neg, EReal.limsup_neg, EReal.neg_lt_neg_iff, ht.liminf_eq]
  by_contra h'
  apply hn
  apply EReal.tendsto_coe.mp
  exact tendsto_of_le_liminf_of_limsup_le (le_of_not_gt h')
    ((le_of_not_gt h).trans ht.limsup_eq.le)

abbrev CountableRightContinuousButNotLeftContinuous := exercise_5_10_14

end Bruckner.ElementaryRealAnalysis.Chapter05
