import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Bruckner.ElementaryRealAnalysis.Chapter02.CountableEnumeration
import Bruckner.ElementaryRealAnalysis.Chapter01.Density

/-! §5.9.3. Separate a one-sided limit from the actual value by a rational
cut. The point is then isolated on that side in one of two level sets.
This treats both jump directions, removable points and relative domains. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem example_5_63 (x : ℝ) :
    let f := RealCharacteristic Chapter04.RationalPoints
    limsup (fun y => (f y : EReal)) (𝓝[≠] x) = 1 ∧
    liminf (fun y => (f y : EReal)) (𝓝[≠] x) = 0 ∧
    EssentialAt f univ x ∧ ¬ ∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L) := by
  intro f
  have hs : 𝓝[≠] x = 𝓝[>] x ⊔ 𝓝[<] x := by
    simpa only [← compl_eq_univ_sdiff, univ_inter] using LimitExtremes.split_puncture univ x
  have he : EssentialAt f univ x := by
    refine ⟨mem_univ _, Or.inl ?_⟩
    rw [univ_inter]
    exact (p319_l06 x).1
  obtain ⟨hr₀, hr₁, hl₀, hl₁⟩ := exercise_5_3_10 x
  refine ⟨?_, ?_, he, ?_⟩
  · rw [hs, limsup_sup_filter]
    exact (congrArg₂ (· ⊔ ·) hr₁ hl₁).trans (sup_idem _)
  · rw [hs, liminf_sup_filter]
    exact (congrArg₂ (· ⊓ ·) hr₀ hl₀).trans (inf_idem _)
  · simpa only [← compl_eq_univ_sdiff] using p354_l06 he

abbrev RationalIndicatorEssentialEverywhere := example_5_63

private theorem isolatedByCut {E : Set ℝ} {x : ℝ} {S : Set ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ y in 𝓝[E ∩ S] x, ¬ P y) :
    𝓝[{y ∈ E | P y} ∩ S] x = ⊥ := by
  rw [← eventually_false_iff_eq_bot, eventually_nhdsWithin_iff]
  exact (eventually_nhdsWithin_iff.mp h).mono fun _ hy hm => hy ⟨hm.1.1, hm.2⟩ hm.1.2

private theorem countableSideErrors (f : ℝ → ℝ) (E : Set ℝ) (side : ℝ → Set ℝ)
    (hc : ∀ S : Set ℝ, {x ∈ S | 𝓝[S ∩ side x] x = ⊥}.Countable) :
    {x ∈ E | ∃ L : ℝ, Tendsto f (𝓝[E ∩ side x] x) (𝓝 L) ∧ L ≠ f x}.Countable := by
  let A (q : ℚ) := {y ∈ E | f y < q}
  let B (q : ℚ) := {y ∈ E | (q : ℝ) < f y}
  refine (countable_iUnion (fun q : ℚ => (hc (A q)).union (hc (B q)))).mono ?_
  rintro x ⟨hx, L, ht, hn⟩
  rcases hn.lt_or_gt with h | h
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    refine mem_iUnion.mpr ⟨q, Or.inr ⟨⟨hx, hq'⟩, ?_⟩⟩
    exact isolatedByCut (P := fun y => (q : ℝ) < f y)
      ((ht.eventually (eventually_lt_nhds hq)).mono fun _ hy => not_lt.mpr hy.le)
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    refine mem_iUnion.mpr ⟨q, Or.inl ⟨⟨hx, hq⟩, ?_⟩⟩
    exact isolatedByCut (P := fun y => f y < (q : ℝ))
      ((ht.eventually (eventually_gt_nhds hq')).mono fun _ hy => not_lt.mpr hy.le)

theorem p360_l25 (f : ℝ → ℝ) (E : Set ℝ) :
    {x | RemovableAt f E x}.Countable ∧ {x | JumpAt f E x}.Countable := by
  have hr := countableSideErrors f E Ioi (fun _ => countable_setOf_isolated_right_within)
  have hl := countableSideErrors f E Iio (fun _ => countable_setOf_isolated_left_within)
  constructor
  · refine hr.mono ?_
    rintro x ⟨hx, _, L, ht, hn⟩
    exact ⟨hx, L, ((LimitSides.split E x f L).mp ht).1, hn⟩
  · refine (hr.union hl).mono ?_
    rintro x ⟨hx, _, _, _, R, L, hR, hL, hn, _⟩
    by_cases h : R = f x
    · exact Or.inr ⟨hx, L, hL, fun e => hn (h.trans e.symm)⟩
    · exact Or.inl ⟨hx, R, hR, h⟩

abbrev CountableRemovableAndJumpSetsOnAnyDomain := p360_l25

theorem theorem_5_64 (f : ℝ → ℝ) (a b : ℝ) :
    {x | RemovableAt f (Icc a b) x}.Countable ∧ {x | JumpAt f (Icc a b) x}.Countable := by
  exact p360_l25 f (Icc a b)

abbrev CountableRemovableAndJumpSetsOnClosedIntervals := theorem_5_64

theorem p362_l08 {f : ℝ → ℝ} {E : Set ℝ} (hf : MonotonicOn f E) :
    {x ∈ E | ¬ ContinuousWithinAt f E x}.Countable := by
  obtain ⟨hr, hj⟩ := p360_l25 f E
  refine (hr.union hj).mono ?_
  rintro x ⟨hx, hd⟩
  rcases (p354_l12 hx f).mp hd with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact ((p356_l12 hf hx).2.2 h).elim

abbrev MonotonicDiscontinuitiesViaTheTwoCountableClasses := @p362_l08

theorem exercise_5_9_21 : ∃ f : ℝ → ℝ, Dense {x | RemovableAt f univ x} := by
  let w (q : ℚ) : ℝ := 1 / ((Chapter02.RationalRank q : ℝ) + 1)
  let f := Function.extend ((↑) : ℚ → ℝ) w (fun _ => (0 : ℝ))
  have hw (q : ℚ) : f q = w q := Rat.cast_injective.extend_apply _ _ _
  have ht (x : ℝ) : Tendsto f (𝓝[≠] x) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have he := nhdsNE_le_cofinite x
      ((Chapter02.p060_l16 n).image ((↑) : ℚ → ℝ)).compl_mem_cofinite
    filter_upwards [he] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases h : ∃ q : ℚ, (q : ℝ) = y
    · obtain ⟨q, rfl⟩ := h
      have hlt : n < Chapter02.RationalRank q :=
        lt_of_not_ge fun hle => hy ⟨q, hle, rfl⟩
      rw [hw, abs_of_pos (show 0 < w q by unfold w; positivity)]
      have hb : (n : ℝ) + 1 ≤ (Chapter02.RationalRank q : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hlt.le 1
      exact (one_div_le_one_div_of_le (by positivity) hb).trans_lt hn
    · have hz : f y = 0 := Function.extend_apply' _ _ _ h
      simpa only [hz, abs_zero] using hε
  refine ⟨f, Chapter01.theorem_1_15.mono ?_⟩
  rintro _ ⟨q, rfl⟩
  refine ⟨mem_univ _, ?_, 0, ?_, ?_⟩
  · rw [Chapter04.example_4_6_4]
    exact mem_univ _
  · simpa only [← compl_eq_univ_sdiff] using ht q
  · rw [hw]
    exact (show 0 < w q by unfold w; positivity).ne

abbrev DenseRemovableDiscontinuitiesByRationalRank := exercise_5_9_21

theorem exercise_5_9_23 (f : ℝ → ℝ) (a b : ℝ) :
    {x | RemovableAt f (Icc a b) x}.Countable := by
  exact (theorem_5_64 f a b).1

abbrev CountabilityOfRemovableDiscontinuities := exercise_5_9_23

theorem exercise_5_10_4 {I : Set ℝ} (ho : IsOpen I) {f : ℝ → ℝ}
    (h : ∀ x ∈ I, (∃ L, Tendsto f (𝓝[<] x) (𝓝 L)) ∧
      (∃ R, Tendsto f (𝓝[>] x) (𝓝 R))) :
    {x ∈ I | ¬ ContinuousAt f x}.Countable := by
  obtain ⟨hm, hj⟩ := p360_l25 f I
  refine (hm.union hj).mono ?_
  rintro x ⟨hx, hd⟩
  have hn : ¬ ContinuousWithinAt f I x :=
    fun hc => hd ((continuousWithinAt_iff_continuousAt (ho.mem_nhds hx)).mp hc)
  rcases (p354_l12 hx f).mp hn with h' | h' | he
  · exact Or.inl h'
  · exact Or.inr h'
  obtain ⟨⟨L, hL⟩, R, hR⟩ := h x hx
  exact False.elim (he.2.elim
    (fun hn => hn ⟨R, hR.mono_left (nhdsWithin_mono x inter_subset_right)⟩)
    (fun hn => hn ⟨L, hL.mono_left (nhdsWithin_mono x inter_subset_right)⟩))

abbrev FiniteSideLimitsLeaveOnlyCountablyManyDiscontinuities := @exercise_5_10_4

end Bruckner.ElementaryRealAnalysis.Chapter05
