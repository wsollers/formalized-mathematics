import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.SequenceLimits
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- A supplied illustration of the remark on p. 231. No metric
on all real functions on a nondegenerate segment describes
pointwise convergence. Distinct unit spikes tend pointwise to
zero, so only finitely many spikes can stay beyond any fixed
positive distance from zero. This would make the segment
countable. -/
theorem p231_l11 {a b : ℝ} (ordered : a < b) :
    ¬ ∃ d : (Set.Icc a b → ℝ) → (Set.Icc a b → ℝ) → ℝ, MetricConditions d ∧
      ∀ (u : ℕ → Set.Icc a b → ℝ) (f : Set.Icc a b → ℝ),
        LimitByDistance d u f ↔ ∀ x, SequenceLimit (fun n => u n x) (f x) := by
  classical
  rintro ⟨d, metric, describes⟩
  let spike (x y : Set.Icc a b) : ℝ := if y = x then 1 else 0
  let far (n : ℕ) : Set (Set.Icc a b) := {x | 1 / ((n : ℝ) + 1) ≤ d (spike x) 0}
  have finite (n : ℕ) : (far n).Finite := by
    by_contra infinite
    let sites := Set.Infinite.natEmbedding (far n) infinite
    let u (j : ℕ) := spike (sites j).val
    have pointwise (x : Set.Icc a b) : SequenceLimit (fun j => u j x) 0 := by
      apply LimitByTails.mpr
      intro ε positive
      have avoid : ∃ M : ℕ, ∀ j ≥ M, x ≠ (sites j).val := by
        by_cases hit : ∃ k, x = (sites k).val
        · obtain ⟨k, atSite⟩ := hit
          refine ⟨k+1, ?_⟩
          intro j later same
          have equal := sites.injective (Subtype.ext (atSite.symm.trans same))
          exact (Nat.ne_of_lt later) equal
        · exact ⟨0, fun j _ same => hit ⟨j, same⟩⟩
      obtain ⟨M, absent⟩ := avoid
      refine ⟨M, ?_⟩
      intro j later
      simp [u, spike, absent j later, positive]
    have close := (describes u 0).mpr pointwise
    obtain ⟨M, tail⟩ := close (1 / ((n : ℝ) + 1)) (by positivity)
    exact (not_lt_of_ge (sites M).property) (tail M le_rfl)
  have cover : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ n, far n := by
    intro x _
    have nonzero : spike x ≠ 0 := by
      intro vanishes
      have atSite := congrFun vanishes x
      simp [spike] at atSite
    have positive : 0 < d (spike x) 0 :=
      lt_of_le_of_ne (metric.1 _ _) (Ne.symm (mt (metric.2.1 _ _).mp nonzero))
    obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
    exact Set.mem_iUnion.mpr ⟨n, small.le⟩
  have countable := Set.countable_univ_iff.mp
    ((Set.countable_iUnion fun n => (finite n).countable).mono cover)
  exact ordered.not_ge (Cardinal.Real.Icc_countable_iff.mp countable.to_set)
abbrev PointwiseLimitsBeyondMetrics := @p231_l11 -- 231:9-12

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
