import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u

theorem exercise_12 {α : Type u} [MetricSpace α] [CompactSpace α] (f : α → α)
    (hf : ∀ x y, dist x y ≤ dist (f x) (f y)) : Isometry f ∧ Function.Surjective f := by
  have grow (β : Type u) [MetricSpace β] (g : β → β)
      (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) (n : ℕ) (x y : β) :
      dist x y ≤ dist (g^[n] x) (g^[n] y) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.trans (hg _ _)
  have returns (β : Type u) [MetricSpace β] [CompactSpace β] (g : β → β)
      (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) (x : β) (ε : ℝ) (hε : 0 < ε) :
      ∃ n : ℕ, 0 < n ∧ dist x (g^[n] x) < ε := by
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq (fun n => g^[n] x)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    let p := φ N
    let q := φ (N + 1)
    have hpq : p < q := hφ (Nat.lt_succ_self N)
    refine ⟨q - p, Nat.sub_pos_of_lt hpq, ?_⟩
    have hdist := grow β g hg p x (g^[q - p] x)
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hpq.le] at hdist
    exact hdist.trans_lt (hN N le_rfl (N + 1) (Nat.le_succ N))
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    apply le_antisymm ?_ (hf x y)
    apply le_of_forall_pos_le_add
    intro ε hε
    let g : α × α → α × α := fun p => (f p.1, f p.2)
    have hg : ∀ p q, dist p q ≤ dist (g p) (g q) := by
      intro p q
      exact max_le_max (hf p.1 q.1) (hf p.2 q.2)
    obtain ⟨n, hn, hret⟩ := returns (α × α) g hg (x, y) (ε / 2) (by positivity)
    have he (n : ℕ) : g^[n] (x, y) = (f^[n] x, f^[n] y) := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, g]
    rw [he, Prod.dist_eq, max_lt_iff] at hret
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hgrow := grow α f hf k (f x) (f y)
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at hgrow
    have htri := dist_triangle (f^[k + 1] x) x (f^[k + 1] y)
    have htri' := dist_triangle x y (f^[k + 1] y)
    rw [dist_comm (f^[k + 1] x) x] at htri
    linarith [hret.1, hret.2]
  refine ⟨hi, ?_⟩
  have hd : DenseRange f := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn, hd⟩ := returns α f hf x ε hε
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    refine ⟨f^[k + 1] x, ?_, hd⟩
    exact ⟨f^[k] x, (Function.iterate_succ_apply' f k x).symm⟩
  exact range_eq_univ.mp (by rw [← (isCompact_range hi.continuous).isClosed.closure_eq]; exact hd.closure_range)
abbrev ExpandingCompactSelfMapIsometry := @exercise_12

theorem exercise_13 {α : Type u} [MetricSpace α] [CompactSpace α] (f : α ≃ α)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) : Isometry f := by
  have h := (exercise_12 f.symm (fun x y => by simpa using hf (f.symm x) (f.symm y))).1
  apply Isometry.of_dist_eq
  intro x y
  simpa using (h.dist_eq (f x) (f y)).symm
abbrev NonexpandingCompactBijectionIsometry := @exercise_13

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
