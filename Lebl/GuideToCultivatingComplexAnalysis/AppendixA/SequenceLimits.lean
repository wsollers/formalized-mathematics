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

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
