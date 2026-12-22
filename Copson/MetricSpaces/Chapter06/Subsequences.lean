import Copson.MetricSpaces.Chapter06.Covers
import Mathlib.Topology.Perfect

open Set Filter Topology Metric
namespace Copson.MetricSpaces.Chapter06
variable {X : Type*} [MetricSpace X] {A : Set X} {terms : ℕ → X} {point : X}

abbrev p079_l08 (X : Type*) [MetricSpace X] := SeqCompactSpace X
abbrev SequentialCompactness := p079_l08

theorem p079_l08_b : SeqCompactSpace X ↔ ∀ terms : ℕ → X,
    ∃ limit : X, ∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (terms ∘ indices) atTop (𝓝 limit) := by
  constructor
  · intro compact
    exact SeqCompactSpace.tendsto_subseq
  · intro extract
    apply isSeqCompact_univ_iff.mp
    intro terms _
    obtain ⟨limit, indices, increasing, converges⟩ := extract terms
    exact ⟨limit, mem_univ _, indices, increasing, converges⟩
abbrev SequentialSelectionCriterion := @p079_l08_b

abbrev p079_l10 (A : Set X) := IsSeqCompact A
abbrev SequentiallyCompactSubset (A : Set X) := p079_l10 A

theorem p079_l11 (A : Set X) : SequentiallyCompactSubset A ↔ SeqCompactSpace A :=
  isSeqCompact_iff_seqCompactSpace
abbrev SequentialCompactnessInSubspace := @p079_l11

def p079_l31 (X : Type*) [MetricSpace X] :=
  ∀ A : Set X, A.Infinite → ∃ point, AccPt point (𝓟 A)
abbrev BolzanoWeierstrass := p079_l31

theorem p079_l13 : SeqCompactSpace X ↔ BolzanoWeierstrass X := by
  rw [← isSeqCompact_univ_iff, ← isCountablyCompact_iff_isSeqCompact,
    isCountablyCompact_iff_infinite_subset_has_accPt]
  simp only [BolzanoWeierstrass, p079_l31, subset_univ, mem_univ, true_and, forall_true_left]
abbrev SequentialIffBolzanoWeierstrass := @p079_l13

theorem p079_l15 (infinite : A.Infinite) :
    ∃ terms : ℕ → X, Function.Injective terms ∧ ∀ n, terms n ∈ A := by
  let embed := Set.Infinite.natEmbedding A infinite
  exact ⟨Subtype.val ∘ embed, Subtype.val_injective.comp embed.injective, fun n => (embed n).2⟩
abbrev DistinctTermsInInfiniteSet := @p079_l15

theorem p079_l17 (inside : ∀ n, terms n ∈ A) (distinct : Function.Injective terms)
    {indices : ℕ → ℕ} (increasing : StrictMono indices)
    (converges : Tendsto (terms ∘ indices) atTop (𝓝 point)) : AccPt point (𝓟 A) := by
  apply (Chapter03.p038_l21 point A).mpr
  intro radius positive
  obtain ⟨start, bound⟩ := (Chapter04.p052_l06 _ _).mp converges radius positive
  by_cases same : terms (indices start) = point
  · refine ⟨_, ⟨mem_ball.mpr (bound (start + 1) (Nat.le_succ _)).2, inside _⟩, ?_⟩
    exact fun equal => (Nat.lt_succ_self start).ne'
      (increasing.injective (distinct (equal.trans same.symm)))
  · exact ⟨_, ⟨mem_ball.mpr (bound start le_rfl).2, inside _⟩, same⟩
abbrev DistinctSubsequenceAccumulates := @p079_l17

theorem p079_l22 (repeats : {n | terms n = point}.Infinite) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ (∀ n, terms (indices n) = point) ∧
      Tendsto (terms ∘ indices) atTop (𝓝 point) := by
  obtain ⟨indices, increasing, constant⟩ :=
    extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr repeats)
  exact ⟨indices, increasing, constant, tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (constant n).symm)⟩
abbrev ConstantSubsequenceOfInfiniteFiber := @p079_l22

theorem p079_l24 (finiteFibers : ∀ x, {n | terms n = x}.Finite) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ Function.Injective (terms ∘ indices) := by
  have step : ∀ past : Set ℕ, past.Finite →
      ∃ k, ∀ j ∈ past, j < k ∧ terms j ≠ terms k := by
    intro past finite
    have forbidden := finite.biUnion (fun j _ => finiteFibers (terms j))
    obtain ⟨bound, upper⟩ := forbidden.bddAbove
    refine ⟨bound + 1, fun j member => ⟨?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (upper (mem_iUnion₂.mpr ⟨j, member, rfl⟩))
    · exact fun same => (Nat.not_succ_le_self bound)
        (upper (mem_iUnion₂.mpr ⟨j, member, same.symm⟩))
  obtain ⟨indices, chosen⟩ := seq_of_forall_finite_exists
    (P := fun k past => ∀ j ∈ past, j < k ∧ terms j ≠ terms k) step
  have different {i j : ℕ} (before : i < j) :=
    chosen j (indices i) ⟨i, before, rfl⟩
  refine ⟨indices, fun _ _ before => (different before).1, ?_⟩
  intro i j same
  exact le_antisymm (le_of_not_gt fun lt => (different lt).2 same.symm)
    (le_of_not_gt fun lt => (different lt).2 same)
abbrev SelectDistinctTermsWhenFibersFinite := @p079_l24

theorem p079_l25 (distinct : Function.Injective terms) : (range terms).Infinite :=
  infinite_range_of_injective distinct
abbrev InjectiveSequenceHasInfiniteRange := @p079_l25

theorem p079_l27 (accumulates : AccPt point (𝓟 (range terms))) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ Tendsto (terms ∘ indices) atTop (𝓝 point) := by
  suffices MapClusterPt point atTop terms from this.tendsto_subseq
  apply mapClusterPt_iff_frequently.mpr
  intro U neighborhood
  have visits := Set.Infinite.of_accPt (accumulates.nhds_inter neighborhood)
  apply frequently_atTop.mpr
  intro start
  obtain ⟨_, ⟨inside, ⟨n, rfl⟩⟩, new⟩ :=
    visits.exists_notMem_finite ((finite_lt_nat start).image terms)
  exact ⟨n, le_of_not_gt fun early => new ⟨n, early, rfl⟩, inside⟩
abbrev ExtractInOrderAtRangeAccumulationPoint := @p079_l27

theorem p079_l32 [CompactSpace X] : SeqCompactSpace X :=
  compactSpace_iff_seqCompactSpace.mp inferInstance
abbrev CompactImpliesSequentiallyCompact := @p079_l32

theorem p079_l34 (none : ¬ ∃ x, AccPt x (𝓟 A)) :
    ∃ radius : X → ℝ, (∀ x, 0 < radius x ∧ ball x (radius x) ∩ A ⊆ {x}) ∧
      OpenCover (fun x => ball x (radius x)) := by
  have isolated (x : X) : ∃ r > 0, ball x r ∩ A ⊆ {x} := by
    have noPoint := mt (Chapter03.p038_l21 x A).mpr (fun accumulated => none ⟨x, accumulated⟩)
    push Not at noPoint
    obtain ⟨r, positive, unique⟩ := noPoint
    exact ⟨r, positive, fun y inside => unique y inside⟩
  choose radius positive unique using isolated
  exact ⟨radius, fun x => ⟨positive x, unique x⟩, fun _ => isOpen_ball,
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (positive x)⟩⟩
abbrev CoverByIsolatingBalls := @p079_l34

theorem p080_l02_b (infinite : A.Infinite) {radius : X → ℝ}
    (isolates : ∀ x, 0 < radius x ∧ ball x (radius x) ∩ A ⊆ {x}) :
    InfiniteOpenCover (fun x => ball x (radius x)) := by
  refine ⟨⟨fun _ => isOpen_ball, fun x _ =>
    mem_iUnion.mpr ⟨x, mem_ball_self (isolates x).1⟩⟩, ?_⟩
  refine infinite_of_injOn_mapsTo (f := fun x => ball x (radius x)) ?_ ?_ infinite
  · intro x inA y _ same
    change ball x (radius x) = ball y (radius y) at same
    have near : x ∈ ball y (radius y) := by
      rw [← same]
      exact mem_ball_self (isolates x).1
    exact (isolates y).2 ⟨near, inA⟩
  · exact fun x _ => mem_range_self x
abbrev InfiniteFamilyOfIsolatingBalls := @p080_l02_b

theorem p080_l02 [CompactSpace X] (none : ¬ ∃ x, AccPt x (𝓟 A)) : A.Finite := by
  obtain ⟨radius, isolates, cover⟩ := p079_l34 none
  obtain ⟨chosen, covers⟩ := isCompact_univ.elim_finite_subcover _ cover.1 cover.2
  apply chosen.finite_toSet.subset
  intro x member
  obtain ⟨center, selected, near⟩ := mem_iUnion₂.mp (covers (mem_univ x))
  have same : x = center := (isolates center).2 ⟨near, member⟩
  exact same.symm ▸ selected
abbrev NoAccumulationInCompactImpliesFinite := @p080_l02

theorem p080_l07 (compact : IsCompact A) : Bornology.IsBounded A ∧ IsClosed A :=
  ⟨compact.isBounded, compact.isClosed⟩
abbrev CompactSubsetBoundedAndClosed := @p080_l07

theorem p080_l12 (unbounded : ¬ Bornology.IsBounded A) (bound : ℝ) :
    ∃ x ∈ A, ∃ y ∈ A, bound < dist x y := by
  by_contra! bounded
  exact unbounded (Metric.isBounded_iff.mpr ⟨bound, bounded⟩)
abbrev ArbitrarilyDistantPairs := @p080_l12

theorem p080_l15 (unbounded : ¬ Bornology.IsBounded A) {first : X} (member : first ∈ A) :
    ∃ terms : ℕ → X, terms 0 = first ∧ (∀ n, terms n ∈ A) ∧
      ∀ n, 1 + dist first (terms n) < dist first (terms (n + 1)) := by
  have farther (x : X) : ∃ y ∈ A, 1 + dist first x < dist first y := by
    by_contra! bounded
    exact unbounded ((isBounded_iff_subset_closedBall first).mpr
      ⟨1 + dist first x, fun y inside => mem_closedBall.mpr (by rw [dist_comm]; exact bounded y inside)⟩)
  choose nextPoint stays grows using farther
  let terms : ℕ → X := Nat.rec (motive := fun _ => X) first (fun _ x => nextPoint x)
  refine ⟨terms, rfl, ?_, fun n => grows (terms n)⟩
  intro n
  cases n with
  | zero => exact member
  | succ n => exact stays (terms n)
abbrev EscapingSequenceFromAnyMember := @p080_l15

theorem p080_l20 {first : X} (grows : ∀ n, 1 + dist first (terms n) <
    dist first (terms (n + 1))) {m n : ℕ} (later : n < m) :
    1 + dist first (terms n) < dist first (terms m) ∧
    1 < |dist first (terms m) - dist first (terms n)| ∧
    |dist first (terms m) - dist first (terms n)| ≤ dist (terms m) (terms n) := by
  have increasing : StrictMono (fun n => dist first (terms n)) :=
    strictMono_nat_of_lt_succ fun n => (lt_add_of_pos_left _ one_pos).trans (grows n)
  have gap := (grows n).trans_le (increasing.monotone (Nat.succ_le_of_lt later))
  exact ⟨gap, (lt_sub_iff_add_lt.mpr gap).trans_le (le_abs_self _), Chapter04.p053_l11 _ _ _⟩
abbrev RadialGrowthSeparatesAllPairs := @p080_l20

theorem p080_l23 {ε : ℝ} (positive : 0 < ε)
    (apart : ∀ n m, n < m → ε ≤ dist (terms m) (terms n)) :
    ¬ ∃ point, ∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (terms ∘ indices) atTop (𝓝 point) := by
  rintro ⟨point, indices, increasing, converges⟩
  obtain ⟨start, bound⟩ := (Chapter04.p054_l02 _).mp converges.cauchySeq ε positive
  exact (apart _ _ (increasing (Nat.lt_succ_self start))).not_gt
    (bound start le_rfl _ (Nat.lt_succ_self start))
abbrev SeparatedTermsHaveNoConvergentSubsequence := @p080_l23

theorem p080_l25 (compact : IsCompact A) (adherent : point ∈ closure A) :
    ∃ terms : ℕ → X, (∀ n, terms n ∈ A) ∧ Tendsto terms atTop (𝓝 point) ∧
      (∀ indices : ℕ → ℕ, StrictMono indices → Tendsto (terms ∘ indices) atTop (𝓝 point)) ∧
      point ∈ A := by
  obtain ⟨terms, stays, converges⟩ := mem_closure_iff_seq_limit.mp adherent
  obtain ⟨limit, member, indices, increasing, selected⟩ := compact.tendsto_subseq stays
  have same := tendsto_nhds_unique selected (converges.comp increasing.tendsto_atTop)
  exact ⟨terms, stays, converges, fun _ mono => converges.comp mono.tendsto_atTop, same ▸ member⟩
abbrev AdherentLimitBelongsToCompactSet := @p080_l25

end Copson.MetricSpaces.Chapter06
