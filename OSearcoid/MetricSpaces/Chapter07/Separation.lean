import OSearcoid.MetricSpaces.Chapter07.Sequences
import OSearcoid.MetricSpaces.Chapter07.Total

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Filter Bornology TopologicalSpace Chapter02 Chapter06
open scoped Topology

def oppositeSigns (rows : ℕ → BoundedSequences) (i : ℕ) : ℝ :=
  if rows i i < 0 then 1 else -1

theorem p301_l14 (rows : ℕ → BoundedSequences) :
    ∃ x : BoundedSequences, (∀ i, x i = oppositeSigns rows i) ∧ ∀ n, 1 ≤ dist x (rows n) := by
  let x : BoundedSequences := ⟨oppositeSigns rows, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    by_cases negative : rows i i < 0 <;> norm_num [oppositeSigns, negative]⟩⟩
  refine ⟨x, fun _ => rfl, fun n => ?_⟩
  rw [dist_eq_norm]
  apply le_trans _ (lp.norm_apply_le_norm (by simp) (x - rows n) n)
  change 1 ≤ ‖oppositeSigns rows n - rows n n‖
  rw [Real.norm_eq_abs]
  unfold oppositeSigns
  split
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith) (neg_le_abs _)
abbrev OppositeDiagonalSignsAvoidEveryEnumeratedSequence := p301_l14

theorem p301_l18 {D : Set BoundedSequences} (countable : D.Countable) (inhabited : D.Nonempty) :
    ∃ x, 1 ≤ infDist x D := by
  obtain ⟨rows, rfl⟩ := countable.exists_eq_range inhabited
  obtain ⟨x, _, separation⟩ := p301_l14 rows
  exact ⟨x, (le_infDist (range_nonempty _)).mpr (by rintro _ ⟨i, rfl⟩; exact separation i)⟩
abbrev EveryCountableNonemptyFamilyMissesAUnitBall := @p301_l18

theorem exercise_7_18 : ¬ SeparableSpace BoundedSequences := by
  intro separable
  obtain ⟨x, _, separation⟩ := p301_l14 (denseSeq BoundedSequences)
  obtain ⟨_, ⟨n, rfl⟩, close⟩ :=
    (show Dense (range (denseSeq BoundedSequences)) from denseRange_denseSeq _).exists_dist_lt
      x zero_lt_one
  exact close.not_ge (separation n)
abbrev SupremumSequenceSpaceIsNotSeparable := exercise_7_18

variable {X : Type*} [MetricSpace X]

theorem p301_l20 (total : TotallyBounded (univ : Set X)) :
    ∃ centers : ℕ → Set X, (∀ n, (centers n).Finite) ∧
      (∀ n x, ∃ y ∈ centers n, dist x y ≤ reciprocal n) ∧
      (⋃ n, centers n).Countable ∧ Dense (⋃ n, centers n) := by
  choose centers finite covers using fun n => p132_l25.mp total _ (reciprocalBounds n).1
  have near (n : ℕ) (x : X) : ∃ y ∈ centers n, dist x y ≤ reciprocal n := by
    obtain ⟨y, member, close⟩ := mem_iUnion₂.mp (covers n (mem_univ x))
    exact ⟨y, member, mem_closedBall.mp close⟩
  refine ⟨centers, finite, near, countable_iUnion fun n => (finite n).countable,
    fun x => Metric.mem_closure_iff.mpr fun r positive => ?_⟩
  obtain ⟨n, small⟩ := (example_6_1_7.eventually (gt_mem_nhds positive)).exists
  obtain ⟨y, member, close⟩ := near n x
  exact ⟨y, mem_iUnion.mpr ⟨n, member⟩, close.trans_lt small⟩
abbrev ReciprocalMeshCentersFormACountableDenseSet := @p301_l20

theorem exercise_7_19 (total : TotallyBounded (univ : Set X)) : SeparableSpace X := by
  obtain ⟨centers, _, _, countable, dense⟩ := p301_l20 total
  exact ⟨⟨_, countable, dense⟩⟩
abbrev TotallyBoundedSpacesAreSeparable := @exercise_7_19

theorem exercise_7_20 {family : Set (Set X)} (countable : family.Countable)
    (cover : (univ : Set X) ⊆ ⋃₀ family) (total : ∀ A ∈ family, TotallyBounded A) :
    SeparableSpace X := by
  letI := countable.to_subtype
  apply isSeparable_univ_iff.mp
  apply IsSeparable.mono _ cover
  rw [sUnion_eq_iUnion]
  exact IsSeparable.iUnion fun A => (total A.val A.property).isSeparable
abbrev CountableTotallyBoundedCoversGiveSeparability := @exercise_7_20

theorem p301_l29 (unbounded : ¬ IsBounded (univ : Set X)) :
    (univ : Set X).Infinite ∧ ∀ w : X, ∃ x : ℕ → X, ∀ n : ℕ, (n : ℝ)+1 < dist (x n) w := by
  refine ⟨fun finite => unbounded finite.isBounded, fun w => ?_⟩
  have escape (n : ℕ) : ∃ a : X, (n : ℝ)+1 < dist a w := by
    by_contra! bounded
    exact unbounded (isBounded_closedBall.subset
      (show (univ : Set X) ⊆ closedBall w ((n : ℝ)+1) from fun x _ => bounded x))
  exact Classical.axiomOfChoice escape
abbrev UnboundedSpacesAdmitRadiallyEscapingSequences := @p301_l29

theorem p301_l33 {x : ℕ → X} {w : X} (escape : ∀ n : ℕ, (n : ℝ)+1 < dist (x n) w)
    (z : X) {k : ℕ} (large : 1 + dist w z ≤ k) :
    ∀ y ∈ SequenceTail x k, 1 ≤ dist y z := by
  rintro _ ⟨n, later, rfl⟩
  have order : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n from later)
  linarith [escape n, dist_triangle_right (x n) w z]
abbrev EveryCandidateLimitStaysAwayFromAnEscapingTail := @p301_l33

theorem exercise_7_21 (unbounded : ¬ IsBounded (univ : Set X)) :
    ∃ x : ℕ → X, ¬ ∃ z, subsequenceLimit x z := by
  obtain ⟨infinite, escape⟩ := p301_l29 unbounded
  obtain ⟨w, _⟩ := infinite.nonempty
  obtain ⟨x, far⟩ := escape w
  refine ⟨x, ?_⟩
  rintro ⟨z, cluster⟩
  obtain ⟨k, large⟩ := exists_nat_gt (1 + dist w z)
  obtain ⟨y, member, small⟩ :=
    Metric.mem_closure_iff.mp (theorem_6_7_2_iii.mp cluster k) 1 zero_lt_one
  exact small.not_ge ((p301_l33 far z large.le y member).trans_eq (dist_comm _ _))
abbrev UnboundedSpacesHaveSequencesWithoutConvergentSubsequences := @exercise_7_21

end OSearcoid.MetricSpaces.Chapter07
