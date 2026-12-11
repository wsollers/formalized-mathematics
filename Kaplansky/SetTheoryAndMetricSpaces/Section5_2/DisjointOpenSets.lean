import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace
open scoped Topology
universe u

theorem exercise_4 (α : Type u) [MetricSpace α] :
    SeparableSpace α ↔ ∀ C : Set (Set α), (∀ U ∈ C, IsOpen U) →
      C.PairwiseDisjoint id → C.Countable := by
  have indexed : SeparableSpace α ↔ ∀ (ι : Type u) (U : ι → Set α),
      (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → _root_.Countable ι := by
    constructor
    · intro _ ι U ho hn hd
      exact hd.countable_of_isOpen_disjoint ho hn
    · intro h
      have net (r : ℝ) (hr : 0 < r) : ∃ S : Set α, S.Countable ∧ ∀ x, ∃ y ∈ S, dist x y < r := by
        obtain ⟨S, hS⟩ := zorn_subset {S : Set α | S.Pairwise (fun x y => r ≤ dist x y)} (by
          intro C hC hchain
          exact ⟨⋃₀ C, hchain.pairwise_sUnion.mpr hC, fun _ hA => subset_sUnion_of_mem hA⟩)
        have hcount : _root_.Countable S := h S (fun x => Metric.ball (x : α) (r / 2))
          (fun _ => Metric.isOpen_ball) (fun x => ⟨x, Metric.mem_ball_self (by positivity)⟩) (by
            intro x y hxy
            apply Metric.ball_disjoint_ball
            have hd := hS.prop x.property y.property (fun he => hxy (Subtype.ext he))
            linarith)
        refine ⟨S, countable_coe_iff.mp hcount, ?_⟩
        intro x
        by_contra hn
        have hd : ∀ y ∈ S, r ≤ dist x y := by simpa only [not_exists, not_and, not_lt] using hn
        have hp : (insert x S).Pairwise (fun a b => r ≤ dist a b) := by
          rw [Set.pairwise_insert]
          refine ⟨hS.prop, fun y hy _ => ⟨hd y hy, ?_⟩⟩
          simpa only [dist_comm] using hd y hy
        have hx : x ∈ S := hS.2 hp (subset_insert x S) (mem_insert x S)
        exact (not_le_of_gt hr) (by simpa using hd x hx)
      choose S hc hcover using fun n : ℕ => net (1 / (n + 1)) (by positivity)
      refine ⟨⟨⋃ n, S n, countable_iUnion hc, ?_⟩⟩
      intro x
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
      obtain ⟨y, hy, hxy⟩ := hcover N x
      exact ⟨y, mem_iUnion.mpr ⟨N, hy⟩, hxy.trans (hN N le_rfl)⟩
  constructor
  · intro hs C ho hd
    letI := hs
    have hc : (C \ {∅}).Countable :=
      (hd.subset sdiff_subset).countable_of_isOpen
        (fun U hU => ho U hU.1) (fun U hU => by
          exact nonempty_iff_ne_empty.mpr (by simpa only [mem_singleton_iff, id_eq] using hU.2))
    apply (hc.insert ∅).mono
    intro U hU
    by_cases he : U = ∅
    · exact he ▸ mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hU, he⟩
  · intro h
    apply indexed.mpr
    intro ι U ho hn hd
    have hi : Function.Injective U := by
      intro i j he
      by_contra hne
      have hh := hd hne
      change Disjoint (U i) (U j) at hh
      rw [he] at hh
      exact (hn j).ne_empty (disjoint_self.mp hh)
    have hc : (range U).Countable := h (range U) (fun _ hU => by
      obtain ⟨i, rfl⟩ := hU; exact ho i) (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hd (fun he => hne (congrArg U he)))
    letI : _root_.Countable (range U) := hc.to_subtype
    exact (hi.codRestrict (fun i => mem_range_self i)).countable
abbrev SeparableIffDisjointOpenCollectionsCountable := exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
