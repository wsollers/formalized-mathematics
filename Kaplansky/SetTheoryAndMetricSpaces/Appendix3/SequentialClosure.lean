import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Filter Topology

theorem sequentiallyClosedNotClosed : ∃ t : TopologicalSpace ℝ, ∃ s : Set ℝ,
    @IsSeqClosed ℝ t s ∧ ¬ @IsClosed ℝ t s := by
  classical
  let t : TopologicalSpace ℝ :=
    { IsOpen := fun U => U = ∅ ∨ Uᶜ.Countable
      isOpen_univ := Or.inr (by simp)
      isOpen_inter := by
        intro U V hU hV
        rcases hU with rfl | hU
        · simp
        rcases hV with rfl | hV
        · simp
        right
        simpa only [compl_inter] using hU.union hV
      isOpen_sUnion := by
        intro S hS
        by_cases he : ⋃₀ S = ∅
        · exact Or.inl he
        right
        obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
        obtain ⟨U,hUS,hxU⟩ := hx
        have hUc := (hS U hUS).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,hxU⟩)
        exact hUc.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hUS)) }
  letI : TopologicalSpace ℝ := t
  let s : Set ℝ := {0}ᶜ
  refine ⟨t,s,?_,?_⟩
  · intro u x hu hx
    by_contra hxs
    have hopen : IsOpen (Set.range u)ᶜ := Or.inr (by simpa using Set.countable_range u)
    have hxn : x ∈ (Set.range u)ᶜ := by
      rintro ⟨n,rfl⟩
      exact hxs (hu n)
    have hev : ∀ᶠ n in atTop, u n ∈ (Set.range u)ᶜ := hx (hopen.mem_nhds hxn)
    obtain ⟨n,hn⟩ := hev.exists
    exact hn (Set.mem_range_self n)
  · intro hs
    have h : sᶜ = ∅ ∨ (sᶜ)ᶜ.Countable := hs.isOpen_compl
    rcases h with he | hc
    · have hz : (0 : ℝ) ∈ sᶜ := by simp [s]
      rw [he] at hz
      exact hz
    · have hc' : s.Countable := by simpa using hc
      have hu : (univ : Set ℝ).Countable := by
        have hc'' : (s ∪ {(0 : ℝ)}).Countable := hc'.union (Set.countable_singleton _)
        rw [show s ∪ {(0 : ℝ)} = univ from compl_union_self _] at hc''
        exact hc''
      exact not_countable (Set.countable_univ_iff.mp hu)
abbrev SequentiallyClosedNotClosed := sequentiallyClosedNotClosed
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3

