import Copson.MetricSpaces.Chapter06.Subsequences
import Mathlib.Order.Zorn

noncomputable section
open Set Metric Topology Filter TopologicalSpace
namespace Copson.MetricSpaces.Chapter06
variable {X : Type*} [MetricSpace X] {ε : ℝ}

abbrev p080_l31 (X : Type*) [MetricSpace X] := TotallyBounded (univ : Set X)
abbrev TotallyBoundedSpace := p080_l31

theorem p080_l32 : TotallyBoundedSpace X ↔
    ∀ ε > 0, ∃ centers : Set X, centers.Finite ∧ univ ⊆ ⋃ x ∈ centers, ball x ε :=
  Metric.totallyBounded_iff
abbrev FiniteBallCoverCriterion := @p080_l32

theorem p080_l33 (total : TotallyBoundedSpace X) : Bornology.IsBounded (univ : Set X) :=
  total.isBounded
abbrev TotalBoundednessImpliesBoundedness := @p080_l33

theorem p081_l02 [SeqCompactSpace X] : TotallyBoundedSpace X ∧ CompleteSpace X := by
  have compact := isCompact_univ_iff.mpr (p078_l21.mpr (inferInstance : SeqCompactSpace X))
  exact ⟨compact.totallyBounded, completeSpace_iff_isComplete_univ.mpr compact.isComplete⟩
abbrev SequentiallyCompactIsTotallyBoundedAndComplete := @p081_l02

theorem p081_l09 (bounded : Bornology.IsBounded (univ : Set X)) :
    ∃ threshold : ℝ, ∀ ε > threshold, ∀ x : X, ball x ε = univ := by
  obtain ⟨threshold, upper⟩ := Metric.isBounded_iff.mp bounded
  exact ⟨threshold, fun _ large x => eq_univ_of_forall fun y =>
    mem_ball.mpr ((upper (mem_univ y) (mem_univ x)).trans_lt large)⟩
abbrev LargeRadiusStopsAtFirstPoint := @p081_l09

theorem p081_l12 [SeqCompactSpace X] (positive : 0 < ε) {points : Set X}
    (apart : points.Pairwise fun x y => ε ≤ dist x y) : points.Finite := by
  by_contra infinite
  obtain ⟨terms, distinct, inside⟩ := p079_l15 infinite
  refine p080_l23 (terms := terms) positive ?_ (SeqCompactSpace.tendsto_subseq terms)
  exact fun n m later => apart (inside m) (inside n) (fun equal => later.ne' (distinct equal))
abbrev PositiveSeparationForcesFiniteness := @p081_l12

def p081_l20 (ε : ℝ) (centers : Set X) : Prop :=
  centers.Finite ∧ univ ⊆ ⋃ x ∈ centers, ball x ε
abbrev EpsilonNet (ε : ℝ) (centers : Set X) := p081_l20 ε centers

theorem p081_l04 [SeqCompactSpace X] (first : X) (positive : 0 < ε) :
    ∃ centers : Set X, first ∈ centers ∧ (centers.Pairwise fun x y => ε ≤ dist x y) ∧
      EpsilonNet ε centers := by
  let candidates : Set (Set X) := {s | s.Pairwise fun x y => ε ≤ dist x y}
  have chains : ∀ chain ⊆ candidates, IsChain (· ⊆ ·) chain → chain.Nonempty →
      ∃ upper ∈ candidates, ∀ s ∈ chain, s ⊆ upper := by
    intro chain valid ordered _
    refine ⟨⋃₀ chain, ?_, fun _ member => subset_sUnion_of_mem member⟩
    intro x left y right different
    obtain ⟨A, inChainA, inA⟩ := mem_sUnion.mp left
    obtain ⟨B, inChainB, inB⟩ := mem_sUnion.mp right
    by_cases same : A = B
    · subst B
      exact valid inChainA inA inB different
    rcases ordered inChainA inChainB same with smaller | larger
    · exact valid inChainB (smaller inA) inB different
    · exact valid inChainA inA (larger inB) different
  have initial : ({first} : Set X) ∈ candidates := by
    intro x left y right distinct
    exact (distinct ((mem_singleton_iff.mp left).trans (mem_singleton_iff.mp right).symm)).elim
  obtain ⟨centers, includes, separated, maximal⟩ :=
    zorn_subset_nonempty candidates chains {first} initial
  refine ⟨centers, includes (mem_singleton _), separated, p081_l12 positive separated, ?_⟩
  intro x _
  by_contra uncovered
  have far : ∀ y ∈ centers, ε ≤ dist x y := fun y member => le_of_not_gt fun near =>
    uncovered (mem_iUnion₂.mpr ⟨y, member, mem_ball.mpr near⟩)
  have extended : insert x centers ∈ candidates := by
    intro a left b right different
    rcases left with rfl | inA <;> rcases right with rfl | inB
    · exact (different rfl).elim
    · exact far _ inB
    · rw [dist_comm]; exact far _ inA
    · exact separated inA inB different
  have included : x ∈ centers := maximal extended (subset_insert _ _) (mem_insert _ _)
  exact uncovered (mem_iUnion₂.mpr ⟨x, included, mem_ball_self positive⟩)
abbrev FiniteSeparatedNetContainingFirstPoint := @p081_l04

theorem p081_l20_b [SeqCompactSpace X] (positive : 0 < ε) :
    ∃ centers : Set X, EpsilonNet ε centers :=
  p080_l32.mp (p081_l02 (X := X)).1 ε positive
abbrev SequentiallyCompactHasNets := @p081_l20_b

theorem p081_l26 [SeqCompactSpace X] {terms : ℕ → X} (cauchy : CauchySeq terms) :
    ∃ limit : X, ∃ indices : ℕ → ℕ, StrictMono indices ∧ (∀ n, n ≤ indices n) ∧
      Tendsto (fun n => dist (terms (indices n)) limit) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ start, ∀ n ≥ start, (∀ m > n, dist (terms (indices m)) (terms n) < ε) ∧
        dist limit (terms n) ≤ ε) ∧ Tendsto terms atTop (𝓝 limit) := by
  obtain ⟨limit, indices, increasing, selected⟩ := SeqCompactSpace.tendsto_subseq terms
  exact ⟨limit, indices, increasing, increasing.id_le, tendsto_iff_dist_tendsto_zero.mp selected,
    fun _ positive => Chapter04.p055_l11 cauchy increasing selected positive,
    Chapter04.p055_l04 cauchy increasing selected⟩
abbrev CauchyLimitWithSelectedTailBounds := @p081_l26

theorem p082_l02 : TotallyBoundedSpace (Ioo (0 : ℝ) 1) ∧ ¬ SeqCompactSpace (Ioo (0 : ℝ) 1) := by
  have total : TotallyBounded (Ioo (0 : ℝ) 1) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded.subset Ioo_subset_Icc_self
  constructor
  · apply p080_l32.mpr
    intro ε positive
    obtain ⟨centers, inside, finite, covered⟩ := finite_approx_of_totallyBounded total ε positive
    refine ⟨Subtype.val ⁻¹' centers, finite.preimage Subtype.val_injective.injOn, ?_⟩
    intro x _
    obtain ⟨y, member, near⟩ := mem_iUnion₂.mp (covered x.property)
    exact mem_iUnion₂.mpr ⟨⟨y, inside member⟩, member, near⟩
  · intro compact
    obtain ⟨cauchy, diverges⟩ := Chapter04.p054_l23_corrected
    obtain ⟨limit, _, _, _, _, _, converges⟩ := p081_l26 cauchy
    exact diverges ⟨limit, converges⟩
abbrev OpenUnitIntervalIsTotallyBoundedNotSequentiallyCompact := p082_l02

theorem p082_l04 [CompleteSpace X] (total : TotallyBoundedSpace X) : SeqCompactSpace X :=
  p078_l21.mp (isCompact_univ_iff.mp (total.isCompact_of_isClosed isClosed_univ))
abbrev CompleteAndTotallyBoundedImpliesSequentiallyCompact := @p082_l04

theorem p082_l05 (total : TotallyBoundedSpace X) (terms : ℕ → X) (positive : 0 < ε) :
    ∃ center : X, {n | terms n ∈ ball center ε}.Infinite ∧
      ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∀ n, terms (indices n) ∈ ball center ε := by
  obtain ⟨centers, finite, covered⟩ := p080_l32.mp total ε positive
  have frequent : ∃ x ∈ centers, {n | terms n ∈ ball x ε}.Infinite := by
    by_contra none
    have allFinite (x : X) (member : x ∈ centers) : {n | terms n ∈ ball x ε}.Finite :=
      not_not.mp fun infinite => none ⟨x, member, infinite⟩
    apply (infinite_univ : (univ : Set ℕ).Infinite)
    refine (finite.biUnion allFinite).subset fun n _ => ?_
    obtain ⟨x, member, near⟩ := mem_iUnion₂.mp (covered (mem_univ (terms n)))
    exact mem_iUnion₂.mpr ⟨x, member, near⟩
  obtain ⟨center, _, visits⟩ := frequent
  exact ⟨center, visits, extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr visits)⟩
abbrev SomeBallContainsASubsequence := @p082_l05

def p082_l27 (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
abbrev MeshRadius := p082_l27

lemma meshPositive (n : ℕ) : 0 < MeshRadius n := by unfold MeshRadius p082_l27; positivity

lemma meshDescending : Antitone MeshRadius := by
  intro m n before
  exact one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) + 1)
    (add_le_add (Nat.cast_le.mpr before) le_rfl)

theorem p082_l30 {centers : ℕ → Set X} (nets : ∀ n, EpsilonNet (MeshRadius n) (centers n)) :
    (⋃ n, centers n).Countable ∧ Dense (⋃ n, centers n) := by
  refine ⟨countable_iUnion fun n => (nets n).1.countable, Metric.dense_iff.mpr ?_⟩
  intro x radius positive
  obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
  obtain ⟨y, member, near⟩ := mem_iUnion₂.mp ((nets n).2 (mem_univ x))
  exact ⟨y, mem_ball.mpr (by rw [dist_comm]; exact (mem_ball.mp near).trans small),
    mem_iUnion.mpr ⟨n, member⟩⟩
abbrev UnionOfReciprocalNetsCountableDense := @p082_l30

theorem p082_l26 (total : TotallyBoundedSpace X) : SeparableSpace X := by
  have available (n : ℕ) : ∃ centers : Set X, EpsilonNet (MeshRadius n) centers :=
    p080_l32.mp total _ (meshPositive n)
  choose centers nets using available
  exact ⟨⟨_, p082_l30 nets⟩⟩
abbrev TotallyBoundedImpliesSeparable := @p082_l26

end Copson.MetricSpaces.Chapter06
