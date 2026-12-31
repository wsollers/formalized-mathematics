import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.SequenceLimits

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- The common tail in Definition A.4.1, expressed for a
specified distance. Both indices may equal the threshold. -/
def CauchyByDistance {X : Type*} (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ k ≥ M, d (u n) (u k) < ε

variable {X : Type*} [MetricSpace X]

/-- Definition A.4.1. A small set in the sequence filter
contains a whole tail. Conversely the set of values on the
given tail is itself such a small set. -/
theorem definition_A_4_1 {u : ℕ → X} :
    CauchySeq u ↔ CauchyByDistance dist u := by
  rw [CauchySeq, Metric.cauchy_iff]
  constructor
  · rintro ⟨_, smallSets⟩ ε positive
    obtain ⟨S, eventual, close⟩ := smallSets ε positive
    obtain ⟨M, tail⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp eventual)
    exact ⟨M, fun n later k further => close (u n) (tail n later) (u k) (tail k further)⟩
  · intro tails
    refine ⟨inferInstance, ?_⟩
    intro ε positive
    obtain ⟨M, close⟩ := tails ε positive
    refine ⟨u '' Set.Ici M, ?_, ?_⟩
    · apply Filter.mem_map.mpr
      exact Filter.mem_atTop_sets.mpr ⟨M, fun n later => ⟨n, later, rfl⟩⟩
    · rintro _ ⟨n, later, rfl⟩ _ ⟨k, further, rfl⟩
      exact close n later k further
abbrev CauchyTailTest := @definition_A_4_1 -- 250:5-8

/-- Proposition A.4.2. Beyond the same threshold both terms
lie within ε/2 of the limit. Apply the triangle inequality
through that limit. -/
theorem proposition_A_4_2 {u : ℕ → X} {p : X} (converges : SequenceLimit u p) :
    CauchySeq u := by
  apply CauchyTailTest.mpr
  intro ε positive
  obtain ⟨M, close⟩ := LimitByTails.mp converges (ε / 2) (half_pos positive)
  refine ⟨M, ?_⟩
  intro n later k further
  calc
    dist (u n) (u k) ≤ dist (u n) p + dist p (u k) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm p (u k)]
      exact add_lt_add (close n later) (close k further)
    _ = ε := add_halves ε
abbrev ConvergenceGivesCauchy := @proposition_A_4_2 -- 250:9-12

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
