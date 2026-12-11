import Kaplansky.SetTheoryAndMetricSpaces.Section5_2.Separability

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set TopologicalSpace
universe u

theorem exercise_10 (α : Type u) [MetricSpace α] :
    SeparableSpace α ↔ ∀ (ι : Type u) (F : ι → Set α), (∀ i, IsClosed (F i)) →
      (∀ J : Set ι, J.Countable → (⋂ i ∈ J, F i).Nonempty) → (⋂ i, F i).Nonempty := by
  classical
  constructor
  · intro hsep ι F hF hJ
    haveI : LindelofSpace α := (theorem_59 α).2.mp ((theorem_59 α).1.mp hsep)
    by_contra hn
    have he : (univ : Set α) ∩ ⋂ i, F i = ∅ := by simpa using not_nonempty_iff_eq_empty.mp hn
    obtain ⟨J, hc, hj⟩ := isLindelof_univ.elim_countable_subfamily_closed F hF he
    exact (hJ J hc).ne_empty (by simpa only [univ_inter] using hj)
  · intro h
    have hl : IsLindelof (univ : Set α) := by
      apply isLindelof_iff_countable_subfamily_closed.mpr
      intro ι F hF he
      by_contra hn
      have hne : ∀ J : Set ι, J.Countable → (⋂ i ∈ J, F i).Nonempty := by
        intro J hc
        by_contra hj
        exact hn ⟨J, hc, by simpa only [univ_inter] using not_nonempty_iff_eq_empty.mp hj⟩
      exact (h ι F hF hne).ne_empty (by simpa only [univ_inter] using he)
    exact (theorem_59 α).1.mpr ((theorem_59 α).2.mpr (isLindelof_univ_iff.mp hl))
abbrev SeparableIffCountableClosedIntersectionProperty := exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
