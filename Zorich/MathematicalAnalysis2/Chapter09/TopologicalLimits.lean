import Zorich.MathematicalAnalysis2.Chapter09.Germs

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set

variable {X : Type*} [TopologicalSpace X]

-- PDF 30:3–8. Repeat the neighborhood definitions. The first
-- clause uses the correction to §9.1 Definition 6 recorded there.
theorem p030_l05_interior (E : Set X) (x : X) :
    x ∈ interior E ↔ ∃ U ⊆ E, definition_9_2_5 x U := mem_interior

theorem p030_l05_exterior (E : Set X) (x : X) :
    x ∈ interior Eᶜ ↔ ∃ U ⊆ Eᶜ, definition_9_2_5 x U := p030_l05_interior Eᶜ x

theorem p030_l06_boundary (E : Set X) (x : X) :
    x ∈ frontier E ↔ ∀ U, definition_9_2_5 x U →
      (U ∩ E).Nonempty ∧ (U ∩ Eᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff, mem_closure_iff]
  constructor
  · rintro ⟨inside, outside⟩ U ⟨opened, member⟩
    exact ⟨inside U opened member, outside U opened member⟩
  · exact fun meets => ⟨fun U opened member => (meets U ⟨opened, member⟩).1,
      fun U opened member => (meets U ⟨opened, member⟩).2⟩

-- The author's limit point requires infinitely many points in every
-- neighborhood. This definition and the following union make sense
-- for any topology, before imposing the Hausdorff axiom.
def p030_l06_limit (E : Set X) (x : X) :=
  ∀ U, definition_9_2_5 x U → (E ∩ U).Infinite

def p030_l06_closure (E : Set X) := E ∪ {x | p030_l06_limit E x}

-- PDF 30:9–11. Follow the proof of Volume I §7.1 Proposition 2.
-- The separation assumption allows removal of a finite set while
-- keeping an open neighborhood of any point outside the set.
private theorem clearNeighborhood [T2Space X] {x : X} {E : Set X} (outside : x ∉ E)
    (isolated : ¬ p030_l06_limit E x) :
    ∃ U ⊆ Eᶜ, definition_9_2_5 x U := by
  unfold p030_l06_limit at isolated
  push Not at isolated
  obtain ⟨U, ⟨opened, contains⟩, finite⟩ := isolated
  exact ⟨U \ (E ∩ U), fun _ member inside => member.2 ⟨inside, member.1⟩,
    opened.sdiff finite.isClosed, contains, fun both => outside both.1⟩

theorem p030_l09 [T2Space X] (E : Set X) :
    IsClosed E ↔ ∀ x, p030_l06_limit E x → x ∈ E := by
  constructor
  · intro closed x limit
    by_contra missing
    have infinite := limit Eᶜ ⟨closed.isOpen_compl, missing⟩
    rw [inter_compl_self] at infinite
    exact infinite finite_empty
  · intro contains
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x outside
    exact clearNeighborhood outside (fun limit => outside (contains x limit))

theorem p030_l08 [T2Space X] (E : Set X) : p030_l06_closure E = closure E := by
  ext x
  constructor
  · rintro (member | limit)
    · exact subset_closure member
    · apply mem_closure_iff.mpr
      intro U opened contains
      rw [inter_comm]
      exact (limit U ⟨opened,contains⟩).nonempty
  · intro near
    by_cases member : x ∈ E
    · exact Or.inl member
    right
    by_contra isolated
    obtain ⟨U, sub, opened, contains⟩ := clearNeighborhood member isolated
    obtain ⟨y, inside, belongs⟩ := mem_closure_iff.mp near U opened contains
    exact sub inside belongs

abbrev TopologicalInterior := @p030_l05_interior
abbrev TopologicalExterior := @p030_l05_exterior
abbrev TopologicalBoundary := @p030_l06_boundary
abbrev InfiniteIntersectionLimitPoint := @p030_l06_limit
abbrev ClosureByLimitPoints := @p030_l06_closure
abbrev HausdorffClosedSetCriterion := @p030_l09
abbrev HausdorffClosureByLimits := @p030_l08

end
end Zorich.MathematicalAnalysis2.Chapter09
