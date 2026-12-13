import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Mathlib.Tactic.Choose

/-! §8.8. Separate the sides of each singularity before adding. For a
finite partition one inserts regular cuts between successive singularities;
each resulting cell then needs at most one independent endpoint limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set Filter MeasureTheory
open scoped Topology

noncomputable section

variable {f : ℝ → ℝ} {a b c I J : ℝ}

def p550_l25_right (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧
    (∀ δ ∈ Ioo 0 (b - a), ∀ M : ℝ, ∃ x ∈ Ioo (b - δ) b, M < |f x|) ∧
    ∃ F : ℝ → ℝ, (∀ δ ∈ Ioo 0 (b - a), HasRiemannIntegral f a (b - δ) (F δ)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 I)

abbrev HasRiemannRightImproper := p550_l25_right

def p550_l25_piece (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  HasRiemannIntegral f a b I ∨ HasRiemannLeftImproper f a b I ∨ HasRiemannRightImproper f a b I

abbrev HasRiemannPiece := p550_l25_piece

private theorem singularIncompatible (hi : HasRiemannLeftImproper f a b I)
    (hj : HasRiemannIntegral f a c J) : False := by
  obtain ⟨M, hM⟩ := p534_l04 hj
  obtain ⟨x, hx, hm⟩ := (definition_8_28_iff.mp hi).2.1 (c - a) (sub_pos.mpr hj.1) M
  exact hm.not_ge (hM x ⟨hx.1.le, by linarith [hx.2]⟩)

private theorem rightIncompatible (hi : HasRiemannRightImproper f a b I)
    (hj : HasRiemannIntegral f a b J) : False := by
  obtain ⟨M, hM⟩ := p534_l04 hj
  obtain ⟨δ, hδ, h⟩ := exists_between (sub_pos.mpr hi.1)
  obtain ⟨x, hx, hm⟩ := hi.2.1 δ ⟨hδ, h⟩ M
  exact hm.not_ge (hM x ⟨by linarith [hx.1], hx.2.le⟩)

private theorem oppositeEnds (hi : HasRiemannLeftImproper f a b I)
    (hj : HasRiemannRightImproper f a b J) : False := by
  obtain ⟨δ, hδ, h⟩ := exists_between (sub_pos.mpr hi.1)
  obtain ⟨_, hp, _⟩ := hj.2.2
  exact singularIncompatible hi (hp δ ⟨hδ, h⟩)

private theorem pieceUnique (hi : HasRiemannPiece f a b I)
    (hj : HasRiemannPiece f a b J) : I = J := by
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
  · exact exercise_8_2_2 hi hj
  · exact (singularIncompatible hj hi).elim
  · exact (rightIncompatible hj hi).elim
  · exact (singularIncompatible hi hj).elim
  · exact definition_8_28_unique hi hj
  · exact (oppositeEnds hi hj).elim
  · exact (rightIncompatible hi hj).elim
  · exact (oppositeEnds hj hi).elim
  · obtain ⟨F, hp, hF⟩ := hi.2.2
    obtain ⟨G, hq, hG⟩ := hj.2.2
    apply tendsto_nhds_unique_of_eventuallyEq hF hG
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hi.1)] with δ hδ
    exact exercise_8_2_2 (hp δ hδ) (hq δ hδ)

def p550_l25 (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (u : ℕ → ℝ) (I : ℝ) : Prop :=
  IntervalPartition a b n u ∧ ∃ F : ℕ → ℝ,
    (∀ i < n, HasRiemannPiece f (u i) (u (i + 1)) (F i)) ∧ ∑ i ∈ Finset.range n, F i = I

abbrev HasFiniteSplitRiemannIntegral := p550_l25

theorem p550_l25_total {n : ℕ} {u : ℕ → ℝ} (hu : IntervalPartition a b n u) :
    (∃! I, HasFiniteSplitRiemannIntegral f a b n u I) ↔
      ∀ i < n, ∃ J, HasRiemannPiece f (u i) (u (i + 1)) J := by
  constructor
  · rintro ⟨_, ⟨_, F, hp, _⟩, _⟩ i hi
    exact ⟨F i, hp i hi⟩
  · intro h
    choose! F hF using h
    refine ⟨∑ i ∈ Finset.range n, F i, ⟨hu, F, hF, rfl⟩, ?_⟩
    rintro _ ⟨_, G, hG, rfl⟩
    exact Finset.sum_congr rfl fun i hi =>
      pieceUnique (hG i (Finset.mem_range.mp hi)) (hF i (Finset.mem_range.mp hi))

abbrev IndependentConvergenceGivesUniqueFiniteTotal := @p550_l25_total

private theorem taggedOverLine (hl : HasRiemannLowerTailIntegral f a I)
    (hr : HasRiemannTailIntegral f a J) (u v : ℝ) (huv : u < v) :
    RiemannIntegrable f u v := by
  obtain ⟨p, hp⟩ := exists_lt (min a u)
  obtain ⟨q, hq⟩ := exists_gt (max a v)
  obtain ⟨hpa, hpu⟩ := lt_min_iff.mp hp
  obtain ⟨haq, hvq⟩ := max_lt_iff.mp hq
  have h := (theorem_8_22 ((p551_l27_iff.mp hl).1 p hpa)
    ((definition_8_29_iff.mp hr).1 q haq)).1
  have hs := Icc_subset_Icc hpu.le hvq.le
  obtain ⟨⟨M, hM⟩, hn⟩ := (theorem_8_17 (hpa.trans haq)).mp h
  refine (theorem_8_17 huv).mpr ⟨⟨M, fun x hx => hM x (hs hx)⟩, ?_⟩
  apply (Chapter06.definition_6_30_iff _).mpr
  apply measure_mono_null _ ((Chapter06.definition_6_30_iff _).mp hn)
  intro x hx
  exact ⟨hs hx.1, fun hc => hx.2 (hc.mono hs)⟩

theorem p551_l28_cut (b : ℝ) :
    HasRiemannWholeIntegral f I ↔
      ∃ L R, HasRiemannLowerTailIntegral f b L ∧ HasRiemannTailIntegral f b R ∧ L + R = I := by
  constructor
  · rintro ⟨a, L, R, hl, hr, rfl⟩
    have hp := taggedOverLine hl hr
    have hi (u v : ℝ) : IntervalIntegrable f volume u v := by
      rcases lt_trichotomy u v with h | rfl | h
      · obtain ⟨_, hu⟩ := hp u v h
        exact (theorem_8_17_value hu).1
      · exact IntervalIntegrable.refl
      · obtain ⟨_, hv⟩ := hp v u h
        exact (theorem_8_17_value hv).1.symm
    let K := ∫ x in a..b, f x
    refine ⟨L + K, R - K, p551_l27_iff.mpr ⟨fun x => hp x b, ?_⟩,
      definition_8_29_iff.mpr ⟨hp b, ?_⟩, by ring⟩
    · apply ((p551_l27_iff.mp hl).2.add_const K).congr
      intro x
      exact intervalIntegral.integral_add_adjacent_intervals (hi x a) (hi a b)
    · apply ((definition_8_29_iff.mp hr).2.sub_const K).congr
      intro x
      exact sub_eq_iff_eq_add'.mpr
        (intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b x)).symm
  · rintro ⟨L, R, hl, hr, he⟩
    exact ⟨b, L, R, hl, hr, he⟩

abbrev WholeTaggedIntegralAtAnySplitPoint := @p551_l28_cut

theorem p551_l28_unique (hi : HasRiemannWholeIntegral f I)
    (hj : HasRiemannWholeIntegral f J) : I = J := by
  obtain ⟨L, R, hl, hr, rfl⟩ := (p551_l28_cut 0).mp hi
  obtain ⟨U, V, hu, hv, rfl⟩ := (p551_l28_cut 0).mp hj
  rw [tendsto_nhds_unique (p551_l27_iff.mp hl).2 (p551_l27_iff.mp hu).2,
    definition_8_29_unique hr hv]

abbrev UniqueWholeTaggedIntegral := @p551_l28_unique

end
end Bruckner.ElementaryRealAnalysis.Chapter08
