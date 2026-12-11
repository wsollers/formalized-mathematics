import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_3
open Set Metric TopologicalSpace
universe u

abbrev nowhereDense {α : Type u} [MetricSpace α] (A : Set α) := IsNowhereDense A
abbrev NowhereDense := @nowhereDense
abbrev firstCategory {α : Type u} [MetricSpace α] (A : Set α) := IsMeagre A
abbrev FirstCategory := @firstCategory
abbrev secondCategory {α : Type u} [MetricSpace α] (A : Set α) := ¬ IsMeagre A
abbrev SecondCategory := @secondCategory
abbrev cantorSetDefinition := cantorSet
abbrev CantorSetDefinition := cantorSetDefinition

theorem theorem_78 {α : Type u} [MetricSpace α] (A U : Set α)
    (hA : IsNowhereDense A) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x : α, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧ Disjoint A (closedBall x r) := by
  have hd : Dense (closure A)ᶜ := interior_eq_empty_iff_dense_compl.mp hA
  obtain ⟨x,hx,hax⟩ := hd.inter_open_nonempty U hU hne
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hU.inter isClosed_closure.isOpen_compl) x ⟨hx,hax⟩
  have hs : closedBall x (ε/2) ⊆ U ∩ (closure A)ᶜ :=
    (closedBall_subset_ball (by linarith : ε/2 < ε)).trans hsub
  exact ⟨x,ε/2,by linarith,hs.trans inter_subset_left,
    disjoint_left.mpr (fun y hy hb => (hs hb).2 (subset_closure hy))⟩
abbrev NowhereDenseSetAvoidsBallInNonemptyOpenSet := @theorem_78

theorem theorem_79 (α : Type u) [MetricSpace α] [CompleteSpace α] [Nonempty α] :
    ¬ IsMeagre (univ : Set α) := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
abbrev CompleteMetricSpaceIsSecondCategory := theorem_79

theorem nowhereDenseCriterion {α : Type u} [MetricSpace α] (A : Set α) :
    IsNowhereDense A ↔ ∀ U : Set α, IsOpen U → U.Nonempty → ¬ U ⊆ closure A := by
  constructor
  · intro h U ho hn hs
    have hi := interior_maximal hs ho
    rw [h] at hi
    exact hn.ne_empty (eq_empty_of_subset_empty hi)
  · intro h
    by_contra hn
    exact h (interior (closure A)) isOpen_interior (nonempty_iff_ne_empty.mpr hn) interior_subset
abbrev NowhereDenseCriterion := @nowhereDenseCriterion

theorem nowhereDenseBallCriterion {α : Type u} [MetricSpace α] (A : Set α) :
    (IsNowhereDense A ↔ ∀ x r, 0 < r → ¬ ball x r ⊆ closure A) ∧
    (IsNowhereDense A ↔ ∀ x r, 0 < r → ¬ closedBall x r ⊆ closure A) := by
  have hb : IsNowhereDense A ↔ ∀ x r, 0 < r → ¬ ball x r ⊆ closure A := by
    constructor
    · intro h x r hr
      exact (nowhereDenseCriterion A).mp h _ isOpen_ball ⟨x,mem_ball_self hr⟩
    · intro h
      apply (nowhereDenseCriterion A).mpr
      intro U ho hn hs
      obtain ⟨x,hx⟩ := hn
      obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp ho x hx
      exact h x r hr (hsr.trans hs)
  refine ⟨hb,⟨fun h x r hr hs => hb.mp h x r hr (ball_subset_closedBall.trans hs), ?_⟩⟩
  intro h
  apply hb.mpr
  intro x r hr hs
  exact h x (r/2) (by linarith) ((closedBall_subset_ball (by linarith : r/2<r)).trans hs)
abbrev NowhereDenseBallCriterion := @nowhereDenseBallCriterion

theorem firstCategoryCriterion {α : Type u} [MetricSpace α] (A : Set α) :
    IsMeagre A ↔ ∃ S : Set (Set α), S.Countable ∧ (∀ B ∈ S, IsNowhereDense B) ∧ A = ⋃₀ S := by
  constructor
  · intro h
    obtain ⟨S,hs,hc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    refine ⟨(fun B => A ∩ B) '' S, hc.image _, ?_, ?_⟩
    · rintro _ ⟨B,hB,rfl⟩
      exact (hs B hB).mono inter_subset_right
    · ext x
      constructor
      · intro hx
        obtain ⟨B,hB,hxB⟩ := mem_sUnion.mp (hsub hx)
        exact mem_sUnion.mpr ⟨A∩B,⟨B,hB,rfl⟩,hx,hxB⟩
      · rintro ⟨B,⟨C,hC,rfl⟩,hx⟩
        exact hx.1
  · rintro ⟨S,hc,hs,rfl⟩
    exact isMeagre_iff_countable_union_isNowhereDense.mpr ⟨S,hs,hc,Subset.rfl⟩
abbrev FirstCategoryCriterion := @firstCategoryCriterion
end Kaplansky.SetTheoryAndMetricSpaces.Section6_3
