import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Tactic.Push

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
universe u

theorem exercise_16 (α : Type u) [MetricSpace α] :
    CompactSpace α ↔ ∀ C : Set (Set α), C.Infinite → (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = univ → ∃ D ⊂ C, ⋃₀ D = univ := by
  classical
  constructor
  · intro h C hi ho hc
    letI := h
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun U : C => U.val)
      (fun U => ho U U.property) (by
        intro x _
        obtain ⟨U, hU, hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ C by rw [hc]; trivial)
        exact mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
    let D : Set (Set α) := Subtype.val '' (J : Set C)
    have hDC : D ⊆ C := by rintro U ⟨j, _, rfl⟩; exact j.property
    have hDf : D.Finite := J.finite_toSet.image _
    refine ⟨D, hDC.ssubset_of_ne ?_, ?_⟩
    · intro he
      exact hi (he ▸ hDf)
    · apply eq_univ_of_forall
      intro x
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
      exact mem_sUnion.mpr ⟨j.val, mem_image_of_mem _ hj, hx⟩
  · intro h
    by_contra hn
    have hbad : ¬ ∀ S : Set α, S.Infinite → ∃ x, AccPt x (𝓟 S) := by
      intro hh
      exact hn ((compactSequenceCriterion α).mpr ((theorem_64 α).mpr hh))
    push Not at hbad
    obtain ⟨S, hS, hacc⟩ := hbad
    let U : S → Set α := fun x => (S \ {x.val})ᶜ
    have ho (x : S) : IsOpen (U x) := by
      have hc : IsClosed (S \ {x.val}) := isClosed_iff_accPt.mpr (fun y hy =>
        (hacc y (hy.mono (Filter.principal_mono.mpr sdiff_subset))).elim)
      exact hc.isOpen_compl
    have hx (x : S) : x.val ∈ U x := by simp [U]
    have unique (x y : S) (hxy : x.val ∈ U y) : x = y := by
      apply Subtype.ext
      by_contra hne
      exact hxy ⟨x.property, hne⟩
    have hu : Function.Injective U := by
      intro x y he
      exact unique x y (he ▸ hx x)
    let C := range U
    have hi : C.Infinite := by
      letI : Infinite S := hS.to_subtype
      exact infinite_range_of_injective hu
    have hc : ⋃₀ C = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hs : x ∈ S
      · exact mem_sUnion.mpr ⟨U ⟨x, hs⟩, mem_range_self _, hx _⟩
      · obtain ⟨y, hy⟩ := hS.nonempty
        exact mem_sUnion.mpr ⟨U ⟨y, hy⟩, mem_range_self _, fun hh => hs hh.1⟩
    obtain ⟨D, hDC, hD⟩ := h C hi (by rintro _ ⟨x, rfl⟩; exact ho x) hc
    obtain ⟨V, hVC, hVD⟩ := exists_of_ssubset hDC
    obtain ⟨x, rfl⟩ := hVC
    obtain ⟨W, hWD, hxW⟩ := mem_sUnion.mp (show x.val ∈ ⋃₀ D by rw [hD]; trivial)
    obtain ⟨y, rfl⟩ := hDC.subset hWD
    have he := unique x y hxW
    exact hVD (he ▸ hWD)
abbrev CompactIffInfiniteCoverRedundant := exercise_16

theorem exercise_17 {α : Type u} [MetricSpace α] (A B : Set α)
    (ha : IsCompact A) (hb : IsCompact B) : IsCompact (A ∪ B) := ha.union hb
abbrev CompactUnion := @exercise_17

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
