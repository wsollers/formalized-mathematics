import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.OrderIsoNat
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology BoundedContinuousFunction
universe u v

theorem reciprocalSubsequence :
    StrictMono (fun n : ℕ => 2 * n) ∧
      ∀ n : ℕ, (if (2 * n) % 2 = 0 then (1 : ℝ) / ((2 * n / 2 : ℕ) + 1) else 0) =
        1 / ((n : ℝ) + 1) := by
  constructor
  · intro m n h; change 2 * m < 2 * n; omega
  · intro n; simp
abbrev ReciprocalSubsequence := reciprocalSubsequence

theorem zeroSubsequence :
    StrictMono (fun n : ℕ => 2 * n + 1) ∧
      ∀ n : ℕ, (if (2 * n + 1) % 2 = 0 then (1 : ℝ) / (((2 * n + 1) / 2 : ℕ) + 1) else 0) = 0 := by
  constructor
  · intro m n h; change 2 * m + 1 < 2 * n + 1; omega
  · intro n; simp
abbrev ZeroSubsequence := zeroSubsequence

theorem boundedMonotoneRealSequenceConverges (s : ℕ → ℝ)
    (hb : Bornology.IsBounded (range s)) (hm : Monotone s ∨ Antitone s) :
    ∃ x, Tendsto s atTop (nhds x) := by
  rcases hm with hm | hm
  · exact ⟨_, tendsto_atTop_ciSup hm hb.bddAbove⟩
  · exact ⟨_, tendsto_atTop_ciInf hm hb.bddBelow⟩
abbrev BoundedMonotoneRealSequenceConverges := boundedMonotoneRealSequenceConverges

theorem monotoneSubsequenceWithRepetitions {α : Type u} [LinearOrder α] (s : ℕ → α) :
    ∃ φ : ℕ ↪o ℕ, Monotone (s ∘ φ) ∨ Antitone (s ∘ φ) := by
  obtain ⟨φ, hp | hn⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) s
  · exact ⟨φ, Or.inl (show StrictMono (s ∘ φ) from hp).monotone⟩
  · refine ⟨φ, Or.inr ?_⟩
    intro m n h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact le_of_not_gt (hn m n h)
abbrev MonotoneSubsequenceWithRepetitions := @monotoneSubsequenceWithRepetitions

theorem uniformContinuityImpliesContinuity {α : Type u} {β : Type v}
    [UniformSpace α] [UniformSpace β] {f : α → β} (h : UniformContinuous f) :
    Continuous f := h.continuous
abbrev UniformContinuityImpliesContinuity := @uniformContinuityImpliesContinuity

theorem boundedFunctionMetricSup {α : Type u} {β : Type v}
    [TopologicalSpace α] [PseudoMetricSpace β] (f g : α →ᵇ β) :
    dist f g = ⨆ x, dist (f x) (g x) := BoundedContinuousFunction.dist_eq_iSup
abbrev BoundedFunctionMetricSup := @boundedFunctionMetricSup

theorem boundedFunctionMetricConvergence {α : Type u} {β : Type v}
    [TopologicalSpace α] [PseudoMetricSpace β] (s : ℕ → α →ᵇ β) (f : α →ᵇ β) :
    Tendsto s atTop (nhds f) ↔ TendstoUniformly (fun n => s n) f atTop :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly
abbrev BoundedFunctionMetricConvergence := @boundedFunctionMetricConvergence

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1

