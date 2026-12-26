import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {X E ι : Type*} [NormedAddCommGroup E]

def definition_6_1_1 (F : ι → X → E) : Prop := ∀ x, ∃ M : ℝ, ∀ i, ‖F i x‖ ≤ M
abbrev PointBound := @definition_6_1_1

def p148_l21 (F : ι → X → E) : Prop := ∃ M : ℝ, ∀ i x, ‖F i x‖ ≤ M
abbrev JointBound := @p148_l21

/-- Lebl's diagonal selection on p. 149. A nonempty finite set can
be enumerated with repetitions. The empty set needs no selections. -/
theorem proposition_6_1_2 [Countable X] [ProperSpace E] {F : ℕ → X → E} (h : PointBound F) :
    ∃ (g : X → E) (s : ℕ → ℕ), StrictMono s ∧
      ∀ x, Tendsto (fun n => F (s n) x) atTop (𝓝 (g x)) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨fun _ => 0, id, strictMono_id, fun x => (empty.false x).elim⟩
  | inr inhabited =>
    obtain ⟨point, onto⟩ := exists_surjective_nat X
    -- Select a further subsequence converging at the next point.
    have select (m : ℕ) (s : ℕ → ℕ) :
        ∃ r : ℕ → ℕ, StrictMono r ∧
          ∃ z : E, Tendsto (fun k => F (s (r k)) (point m)) atTop (𝓝 z) := by
      obtain ⟨M, bound⟩ := h (point m)
      obtain ⟨z, _, r, inc, limit⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq
        (x := fun k => F (s k) (point m)) fun k => mem_closedBall.mpr
          (by simpa using bound (s k))
      exact ⟨r, inc, z, limit⟩
    choose next inc converges using select
    let row : ℕ → ℕ → ℕ := Nat.rec id fun m s => s ∘ next m s
    have step (m k : ℕ) : row (m + 1) k = row m (next m (row m) k) := rfl
    have increasing (m : ℕ) : StrictMono (row m) := by
      induction m with
      | zero => exact strictMono_id
      | succ m ih => exact ih.comp (inc m (row m))
    -- A later row starts no earlier in row m than its own index.
    have nested (m n : ℕ) (le : m ≤ n) (k : ℕ) :
        ∃ j ≥ k, row n k = row m j := by
      induction n, le using Nat.le_induction generalizing k with
      | base => exact ⟨k, le_rfl, rfl⟩
      | succ n _ ih =>
        obtain ⟨j, late, same⟩ := ih (next n (row n) k)
        exact ⟨j, ((inc n (row n)).id_le k).trans late, (step n k).trans same⟩
    let diagonal (k : ℕ) := row (k + 1) k
    have strict : StrictMono diagonal := by
      intro m n lt
      obtain ⟨j, late, same⟩ := nested (m + 1) (n + 1) (by omega) n
      exact ((increasing (m + 1)) (lt.trans_le late)).trans_eq same.symm
    have limits (x : X) : ∃ z, Tendsto (fun k => F (diagonal k) x) atTop (𝓝 z) := by
      obtain ⟨m, rfl⟩ := onto x
      obtain ⟨z, limit⟩ := converges m (row m)
      refine ⟨z, Metric.tendsto_nhds.mpr fun ε pos => ?_⟩
      obtain ⟨N, close⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp limit ε pos)
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop N] with k past large
      obtain ⟨j, late, same⟩ := nested (m + 1) (k + 1) (by omega) k
      rw [show diagonal k = row (m + 1) j from same, step]
      exact close j (large.trans late)
    choose g limit using limits
    exact ⟨g, diagonal, strict, limit⟩

abbrev CountableSelection := @proposition_6_1_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
