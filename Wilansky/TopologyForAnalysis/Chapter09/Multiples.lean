import Wilansky.TopologyForAnalysis.Chapter09.Refinements
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology Filter

private def returns (G : Set ℝ) (n : ℕ) := {x : ℝ | ∃ k : ℕ, n < k ∧ (k:ℝ) * x ∈ G}

private theorem returnOpen {G : Set ℝ} (opened : IsOpen G) (n : ℕ) : IsOpen (returns G n) := by
  rw [show returns G n = ⋃ k : ℕ, ⋃ _ : n < k, (fun x : ℝ => (k:ℝ)*x) ⁻¹' G by
    ext; simp [returns]]
  exact isOpen_iUnion fun k => isOpen_iUnion fun _ => opened.preimage
    (continuous_const.mul continuous_id)

private theorem approach {G : Set ℝ} (large : ¬ BddAbove G) (n : ℕ) {x : ℝ} (pos : 0 < x) :
    x ∈ closure (returns G n) := by
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨N, beyond⟩ := exists_nat_gt (max (n:ℝ) (x/ε))
  obtain ⟨t, member, high⟩ := not_bddAbove_iff.mp large ((N:ℝ) * x)
  let k := ⌊t / x⌋₊
  have order : N ≤ k := Nat.le_floor ((lt_div_iff₀ pos).mpr high).le
  have past := beyond.trans_le (show (N:ℝ) ≤ k by exact_mod_cast order)
  have later : n < k := by exact_mod_cast (max_lt_iff.mp past).1
  have positiveK : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_le n).trans_lt later
  have lower : (k:ℝ) * x ≤ t :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg
      ((mul_nonneg (Nat.cast_nonneg _) pos.le).trans high.le) pos.le))
  have upper : t < ((k:ℝ)+1) * x := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨t/k, ⟨k, later, by rwa [mul_div_cancel₀ _ positiveK.ne']⟩, ?_⟩
  have notBelow : x ≤ t / k := (le_div_iff₀ positiveK).mpr (by linarith)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr notBelow)]
  have close : t/k < x + ε := (div_lt_iff₀ positiveK).mpr (by
    linarith [(div_lt_iff₀ positive).mp (max_lt_iff.mp past).2])
  linarith

-- `G` is unbounded above and below because of Errata Wilansky-062.
theorem problem_9_3_202_corrected {G : Set ℝ} (opened : IsOpen G)
    (above : ¬ BddAbove G) (below : ¬ BddBelow G) (n : ℕ) :
    IsNowhereDense {x : ℝ | ∀ k : ℕ, k > n → (k:ℝ)*x ∉ G} := by
  have negative : ¬ BddAbove ((fun x : ℝ => -x) ⁻¹' G) := by
    rintro ⟨upper, bound⟩
    exact below ⟨-upper, fun y member => by
      have estimate := bound (show -y ∈ (fun x : ℝ => -x) ⁻¹' G by simpa using member)
      linarith⟩
  have dense : Dense (returns G n) := by
    intro x
    apply closure_minimal _ isClosed_closure (dense_compl_singleton (0:ℝ) x)
    intro y different
    rcases lt_or_gt_of_ne (show y ≠ 0 from different) with smaller | larger
    · have hit := approach negative n (neg_pos.mpr smaller)
      have reflected : -(-y) ∈ closure ((fun x : ℝ => -x) ''
          returns ((fun x : ℝ => -x) ⁻¹' G) n) :=
        image_closure_subset_closure_image continuous_neg (mem_image_of_mem _ hit)
      rw [neg_neg] at reflected
      refine closure_mono ?_ reflected
      rintro _ ⟨z, ⟨k, later, member⟩, rfl⟩
      exact ⟨k, later, by rw [mul_neg]; exact member⟩
    · exact approach above n larger
  have formula : {x : ℝ | ∀ k : ℕ, k > n → (k:ℝ)*x ∉ G} = (returns G n)ᶜ := by
    ext; simp [returns]
  rw [formula]
  exact (isClosed_isNowhereDense_iff_compl.mpr (by
    simpa only [compl_compl] using And.intro (returnOpen opened n) dense)).2
abbrev TwoSidedUnboundednessMakesEventualAvoidanceThin := @problem_9_3_202_corrected

theorem problem_9_3_202_recurrence {G : Set ℝ} (opened : IsOpen G)
    (unbounded : ¬ Bornology.IsBounded G) :
    ∃ x : ℝ, x ≠ 0 ∧ ∀ n : ℕ, ∃ k : ℕ, n < k ∧ (k:ℝ)*x ∈ G := by
  let H := G ∪ (fun x : ℝ => -x) ⁻¹' G
  have above : ¬ BddAbove H := by
    rintro ⟨b, bound⟩
    exact unbounded (isBounded_iff_bddBelow_bddAbove.mpr
      ⟨⟨-b, fun x member => by
          have estimate := bound (show -x ∈ H from .inr (by simpa using member))
          linarith⟩,
        ⟨b, fun x member => bound (.inl member)⟩⟩)
  have below : ¬ BddBelow H := by
    rintro ⟨b, bound⟩
    exact unbounded (isBounded_iff_bddBelow_bddAbove.mpr
      ⟨⟨b, fun x member => bound (.inl member)⟩,
        ⟨-b, fun x member => by
          have estimate := bound (show -x ∈ H from .inr (by simpa using member))
          linarith⟩⟩)
  have large (n : ℕ) : Dense (returns H n) := by
    have small := problem_9_3_202_corrected (opened.union (opened.preimage continuous_neg))
      above below n
    have complement : (returns H n)ᶜ = {x : ℝ | ∀ k : ℕ, k > n → (k:ℝ)*x ∉ H} := by
      ext; simp [returns]
    have closed : IsClosed (returns H n)ᶜ :=
      (returnOpen (opened.union (opened.preimage continuous_neg)) n).isClosed_compl
    rw [← complement] at small
    simpa only [compl_compl] using (isClosed_isNowhereDense_iff_compl.mp ⟨closed, small⟩).2
  obtain ⟨x, positive, hits⟩ := dense_iff_inter_open.mp
    (dense_iInter_of_isOpen_nat (returnOpen (opened.union (opened.preimage continuous_neg))) large)
    (Ioi 0) isOpen_Ioi nonempty_Ioi
  by_cases repeats : ∀ n, x ∈ returns G n
  · exact ⟨x, (mem_Ioi.mp positive).ne', repeats⟩
  obtain ⟨m, misses⟩ := not_forall.mp repeats
  refine ⟨-x, neg_ne_zero.mpr (mem_Ioi.mp positive).ne', fun n => ?_⟩
  obtain ⟨k, later, either⟩ := mem_iInter.mp hits (max n m)
  refine ⟨k, (max_lt_iff.mp later).1, ?_⟩
  rw [mul_neg]
  exact either.resolve_left (fun member => misses ⟨k, (max_lt_iff.mp later).2, member⟩)
abbrev UnboundedOpenSetMeetsOneProgressionArbitrarilyLate := @problem_9_3_202_recurrence

end Wilansky.TopologyForAnalysis.Chapter09
