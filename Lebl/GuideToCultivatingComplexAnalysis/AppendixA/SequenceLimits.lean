import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.BoundedSets

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*}

/-- A subsequence selects terms in strictly increasing order.
Index n in Lean denotes term n + 1 in the Guide. -/
def IsSubsequence (u v : ℕ → X) : Prop :=
  ∃ indices : ℕ → ℕ, StrictMono indices ∧ v = u ∘ indices

variable [MetricSpace X]

/-- Definition A.3.1. A bound on the range is the same bound
on every term. For the index map, strict increase is equivalent
to the successive inequalities on p. 246. -/
theorem definition_A_3_1 (u : ℕ → X) :
    (BoundedAboutSomePoint (Set.range u) ↔ ∃ p : X, ∃ B : ℝ, ∀ i, dist p (u i) ≤ B) ∧
    ∀ v : ℕ → X, IsSubsequence u v ↔
      ∃ indices : ℕ → ℕ, (∀ i, indices i < indices (i + 1)) ∧ ∀ i, v i = u (indices i) := by
  constructor
  · constructor
    · rintro ⟨p, B, bound⟩
      exact ⟨p, B, fun i => bound (u i) ⟨i, rfl⟩⟩
    · rintro ⟨p, B, bound⟩
      refine ⟨p, B, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact bound i
  · intro v
    constructor
    · rintro ⟨indices, increasing, rfl⟩
      exact ⟨indices, fun i => increasing (Nat.lt_succ_self i), fun _ => rfl⟩
    · rintro ⟨indices, successive, terms⟩
      exact ⟨indices, strictMono_nat_of_lt_succ successive, funext terms⟩
abbrev BoundedRangeAndSubsequences := @definition_A_3_1 -- 245:24-246:6

/-- Convergence in the metric topology, with indices tending
to infinity. -/
abbrev SequenceLimit (u : ℕ → X) (p : X) : Prop :=
  Filter.Tendsto u Filter.atTop (nhds p)

/-- The tail condition on p. 246, written with the distance
as a parameter so the same sequence can be tested in two metrics. -/
def LimitByDistance {Y : Type*} (distance : Y → Y → ℝ) (u : ℕ → Y) (p : Y) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, distance (u n) p < ε

/-- Definition A.3.2. Each positive tolerance gives a ball at
the proposed limit. Conversely, each neighborhood contains
such a ball and hence contains the corresponding tail. -/
theorem definition_A_3_2 {u : ℕ → X} {p : X} :
    SequenceLimit u p ↔ LimitByDistance dist u p := by
  rw [SequenceLimit, Filter.tendsto_def]
  constructor
  · intro converges ε positive
    obtain ⟨M, tail⟩ := Filter.mem_atTop_sets.mp
      (converges (Metric.ball p ε) (Metric.ball_mem_nhds p positive))
    exact ⟨M, fun n later => Metric.mem_ball.mp (tail n later)⟩
  · intro condition U neighborhood
    obtain ⟨ε, positive, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨M, tail⟩ := condition ε positive
    apply Filter.mem_atTop_sets.mpr
    exact ⟨M, fun n later => inside (Metric.mem_ball.mpr (tail n later))⟩
abbrev LimitByTails := @definition_A_3_2 -- 246:9-15

/-- A convergent sequence has a limit in the ambient space.
The negation of this condition is divergence. -/
def p246_l16 (u : ℕ → X) : Prop := ∃ p, SequenceLimit u p

/-- Supplied explanation of divergence on p. 246. For each
proposed limit there is one positive tolerance that fails
on every tail. -/
theorem divergence_iff_every_tail_fails (u : ℕ → X) :
    ¬ p246_l16 u ↔ ∀ p : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ M : ℕ, ∃ n ≥ M, ε ≤ dist (u n) p := by
  constructor
  · intro diverges p
    have fails : ¬ LimitByDistance dist u p :=
      fun condition => diverges ⟨p, LimitByTails.mpr condition⟩
    unfold LimitByDistance at fails
    obtain ⟨ε, obstruction⟩ := not_forall.mp fails
    obtain ⟨positive, noTail⟩ := Classical.not_imp.mp obstruction
    refine ⟨ε, positive, ?_⟩
    intro M
    have failure : ¬ ∀ n ≥ M, dist (u n) p < ε :=
      fun tail => noTail ⟨M, tail⟩
    obtain ⟨n, bad⟩ := not_forall.mp failure
    obtain ⟨later, far⟩ := Classical.not_imp.mp bad
    exact ⟨n, later, le_of_not_gt far⟩
  · rintro failures ⟨p, converges⟩
    obtain ⟨ε, positive, misses⟩ := failures p
    obtain ⟨M, close⟩ := LimitByTails.mp converges ε positive
    obtain ⟨n, later, far⟩ := misses M
    exact far.not_gt (close n later)
abbrev ExistenceOfLimit := @p246_l16 -- 246:16-17

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
