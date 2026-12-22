import OSearcoid.MetricSpaces.Chapter06.Convergence

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter Metric Chapter02 Chapter03
open scoped Topology
variable {X : Type*} [MetricSpace X] {x : ℕ → X} {z : X}

def subsequenceLimit (x : ℕ → X) (z : X) :=
  ∃ selection : ℕ → ℕ, StrictMono selection ∧ Tendsto (x ∘ selection) atTop (𝓝 z)

theorem p108_l27 {selection : ℕ → ℕ} (increasing : StrictMono selection) (m : ℕ) :
    SequenceTail (x ∘ selection) m ⊆ SequenceTail x m := by
  rintro _ ⟨n, later, rfl⟩
  exact ⟨selection n, le_trans later (increasing.id_le n), rfl⟩
abbrev SubsequenceTailsRefineParentTails := @p108_l27

theorem theorem_6_7_1 (limit : Tendsto x atTop (𝓝 z)) {selection : ℕ → ℕ}
    (increasing : StrictMono selection) : Tendsto (x ∘ selection) atTop (𝓝 z) :=
  limit.comp increasing.tendsto_atTop
abbrev SubsequencesRetainTheParentLimit := @theorem_6_7_1

theorem p108_l30 :
    let signs : ℕ → ℝ := fun n => (-1 : ℝ)^(n+1)
    subsequenceLimit signs (-1) ∧ subsequenceLimit signs 1 ∧ ¬ ∃ z, Tendsto signs atTop (𝓝 z) := by
  let signs : ℕ → ℝ := fun n => (-1 : ℝ)^(n+1)
  have oddTerms : subsequenceLimit signs (-1) := by
    refine ⟨fun n => 2*n, by intro i j less; dsimp; omega, ?_⟩
    simpa [Function.comp_def, signs, pow_succ, pow_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1)))
  have evenTerms : subsequenceLimit signs 1 := by
    refine ⟨fun n => 2*n+1, by intro i j less; dsimp; omega, ?_⟩
    simpa [Function.comp_def, signs, pow_succ, pow_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  refine ⟨oddTerms, evenTerms, ?_⟩
  rintro ⟨z, limit⟩
  obtain ⟨_, first, negative⟩ := oddTerms
  obtain ⟨_, second, positive⟩ := evenTerms
  have left := tendsto_nhds_unique negative (theorem_6_7_1 limit first)
  have right := tendsto_nhds_unique positive (theorem_6_7_1 limit second)
  linarith
abbrev AlternatingSignsHaveTwoSubsequenceLimits := p108_l30

theorem theorem_6_7_2_i : subsequenceLimit x z ↔ MapClusterPt z atTop x := by
  refine ⟨?_, fun cluster => cluster.tendsto_subseq⟩
  rintro ⟨_, increasing, limit⟩
  exact limit.mapClusterPt.of_comp increasing.tendsto_atTop
abbrev ClusterPointsAreStrictSubsequenceLimits := @theorem_6_7_2_i

theorem theorem_6_7_2_ii : subsequenceLimit x z ↔
    ∀ r > 0, {n | x n ∈ ball z r}.Infinite := by
  rw [theorem_6_7_2_i, mapClusterPt_iff_frequently]
  constructor
  · exact fun often _ positive => Nat.frequently_atTop_iff_infinite.mp
      (often _ (ball_mem_nhds _ positive))
  intro balls U neighborhood
  obtain ⟨r, positive, fits⟩ := Metric.mem_nhds_iff.mp neighborhood
  exact (Nat.frequently_atTop_iff_infinite.mpr (balls r positive)).mono fun _ inside => fits inside
abbrev InfiniteIndexVisitsToEveryCenteredBall := @theorem_6_7_2_ii

theorem theorem_6_7_2_iii : subsequenceLimit x z ↔
    ∀ m, z ∈ closure (SequenceTail x m) :=
  theorem_6_7_2_i.trans mapClusterPt_atTop_iff_forall_mem_closure
abbrev SubsequenceLimitsInAllTailClosures := @theorem_6_7_2_iii

theorem p109_l35 (often : {n | x n = z}.Infinite) :
    ∃ selection : ℕ → ℕ, StrictMono selection ∧ ∀ n, x (selection n) = z :=
  extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr often)
abbrev RepeatedValueGivesConstantSubsequence := @p109_l35

theorem p109_l29 : (∀ m, z ∈ SequenceTail x m) ↔ {n | x n = z}.Infinite := by
  rw [← Nat.frequently_atTop_iff_infinite, frequently_atTop]
  rfl
abbrev InfiniteRepetitionExactlyMembershipInEveryTail := @p109_l29

theorem theorem_6_7_2_iv : subsequenceLimit x z ↔
    {n | x n = z}.Infinite ∨ ∀ m, z ∈ AccumulationPoints (SequenceTail x m) := by
  rw [theorem_6_7_2_iii, ← p109_l29]
  constructor
  · intro adherent
    by_cases always : ∀ m, z ∈ SequenceTail x m
    · exact Or.inl always
    obtain ⟨k, misses⟩ := not_forall.mp always
    right
    intro m
    have near := adherent (max k m)
    rw [theorem_3_6_8_i] at near
    exact theorem_2_6_5 (laterTail x (le_max_right k m))
      (near.resolve_left fun member => misses (laterTail x (le_max_left k m) member))
  intro condition m
  rw [theorem_3_6_8_i]
  exact condition.imp (fun always => always m) (fun adjacent => adjacent m)
abbrev RepetitionOrAccumulationOfEveryTail := @theorem_6_7_2_iv

private theorem firstHit (near : z ∈ AccumulationPoints (range x)) (r : ℝ) (positive : 0 < r) :
    ∃ n, 0 < dist (x n) z ∧ dist (x n) z < r := by
  obtain ⟨_, ⟨n, rfl⟩, different, close⟩ := accumulation_iff.mp near r positive
  exact ⟨n, dist_pos.mpr different, by rwa [dist_comm]⟩

theorem p109_l43 (near : z ∈ AccumulationPoints (range x)) :
    ∃ selection : ℕ → ℕ, StrictMono selection ∧
      IsLeast {i | x i ≠ z} (selection 0) ∧
      (∀ n, IsLeast {i | 0 < dist (x i) z ∧ dist (x i) z <
        min (reciprocal (n+1)) (dist (x (selection n)) z)} (selection (n+1))) ∧
      Tendsto (x ∘ selection) atTop (𝓝 z) := by
  classical
  obtain ⟨i, different, _⟩ := firstHit near 1 zero_lt_one
  have start : ∃ i, x i ≠ z := ⟨i, dist_pos.mp different⟩
  let candidates := {i : ℕ // x i ≠ z}
  let radius (n : ℕ) (j : candidates) := min (reciprocal (n+1)) (dist (x j.val) z)
  have available (n : ℕ) (j : candidates) := firstHit near (radius n j)
    (lt_min (by unfold reciprocal; positivity) (dist_pos.mpr j.property))
  let step (n : ℕ) (j : candidates) : candidates :=
    ⟨Nat.find (available n j), dist_pos.mp (Nat.find_spec (available n j)).1⟩
  let picks : ℕ → candidates := Nat.rec ⟨Nat.find start, Nat.find_spec start⟩ step
  let chooseIndex (n : ℕ) := (picks n).val
  have first : IsLeast {i | x i ≠ z} (chooseIndex 0) :=
    ⟨Nat.find_spec start, fun _ eligible => Nat.find_min' start eligible⟩
  have next (n : ℕ) : IsLeast {i | 0 < dist (x i) z ∧ dist (x i) z <
      min (reciprocal (n+1)) (dist (x (chooseIndex n)) z)} (chooseIndex (n+1)) :=
    ⟨Nat.find_spec (available n (picks n)), fun _ eligible =>
      Nat.find_min' (available n (picks n)) eligible⟩
  have increasing : StrictMono chooseIndex := by
    apply strictMono_nat_of_lt_succ
    intro n
    have closer := (lt_min_iff.mp (next n).1.2).2
    refine lt_of_le_of_ne ?_ (fun equal => by rw [equal] at closer; exact lt_irrefl _ closer)
    cases n with
    | zero => exact first.2 (picks 1).property
    | succ k => exact (next k).2 ⟨(next (k+1)).1.1, closer.trans (next k).1.2⟩
  refine ⟨chooseIndex, increasing, first, next, Metric.tendsto_nhds.mpr ?_⟩
  intro r positive
  filter_upwards [Nat.eventually_pos, example_6_1_7.eventually (gt_mem_nhds positive)]
    with n nonzero small
  cases n with
  | zero => exact (lt_irrefl _ nonzero).elim
  | succ k => exact ((lt_min_iff.mp (next k).1.2).1).trans small
abbrev LeastIndexRecursionGivesStrictlyCloserSubsequence := @p109_l43

theorem theorem_6_7_2_v : subsequenceLimit x z ↔
    {n | x n = z}.Infinite ∨ z ∈ AccumulationPoints (range x) := by
  refine ⟨fun limit => (theorem_6_7_2_iv.mp limit).imp_right fun near =>
    theorem_2_6_5 (image_subset_range x _) (near 0), ?_⟩
  rintro (often | adjacent)
  · exact theorem_6_7_2_iv.mpr (Or.inl often)
  obtain ⟨selection, increasing, _, _, limit⟩ := p109_l43 adjacent
  exact ⟨selection, increasing, limit⟩
abbrev RepetitionOrAccumulationOfRange := @theorem_6_7_2_v

theorem theorem_6_7_2_vi : subsequenceLimit x z ↔
    {n | x n = z}.Infinite ∨ ∃ S ⊆ range x, z ∈ AccumulationPoints S := by
  rw [theorem_6_7_2_v]
  exact or_congr_right' fun _ => ⟨fun adjacent => ⟨_, Subset.rfl, adjacent⟩,
    fun ⟨_, subset, adjacent⟩ => theorem_2_6_5 subset adjacent⟩
abbrev RepetitionOrAccumulationOfSomeRangeSubset := @theorem_6_7_2_vi

theorem corollary_6_7_3 (noLimit : ¬ ∃ z, subsequenceLimit x z) {S : Set X}
    (subset : S ⊆ range x) : (∀ z ∈ S, z ∈ IsolatedPoints S) ∧ IsClosed S := by
  have absent (w : X) : w ∉ AccumulationPoints S := fun adjacent =>
    noLimit ⟨w, theorem_6_7_2_vi.mpr (Or.inr ⟨S, subset, adjacent⟩)⟩
  refine ⟨fun w member => Classical.byContradiction fun nonisolated =>
    absent w ((theorem_2_6_4_ii member).mpr nonisolated), isClosed_of_closure_subset ?_⟩
  rw [theorem_3_6_8_i]
  exact fun w inside => inside.resolve_right (absent w)
abbrev NoSubsequenceLimitForcesClosedIsolatedRangeSubsets := @corollary_6_7_3

theorem exercise_6_11 (limit : subsequenceLimit x z) : PointDistance z (range x) = 0 :=
  mem_closure_iff_infEDist_zero.mp
    (closure_mono (image_subset_range x _) (theorem_6_7_2_iii.mp limit 0))
abbrev SubsequenceLimitsHaveZeroGapToRange := @exercise_6_11

theorem exercise_6_11_converse :
    ∃ x : ℕ → ℝ, PointDistance 0 (range x) = 0 ∧ ¬ subsequenceLimit x 0 := by
  let x : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  refine ⟨x, p045_l41 ⟨0, rfl⟩, ?_⟩
  have limit : Tendsto x atTop (𝓝 1) := example_6_1_5 (singletonTail.mpr
    (Nat.eventually_pos.mono fun n positive => if_neg positive.ne'))
  rintro ⟨_, increasing, zero⟩
  exact zero_ne_one (tendsto_nhds_unique zero (theorem_6_7_1 limit increasing))
abbrev OneOccurrenceGivesZeroGapButNoLimitingSubsequence := exercise_6_11_converse

end OSearcoid.MetricSpaces.Chapter06
