import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Balls
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.12. Work in the subspace S. A clopen set
and its complement give a disjoint open cover. Conversely, if
the two members of an open cover are disjoint, each is the
complement of the other and hence clopen. -/
theorem definition_A_2_12 (S : Set X) :
    IsConnected S ↔ S.Nonempty ∧ ∀ V : Set S, IsClopen V → V = ∅ ∨ V = Set.univ := by
  rw [IsConnected, isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ]
  constructor
  · rintro ⟨nonempty, connected⟩
    refine ⟨nonempty, ?_⟩
    intro V clopen
    by_cases empty : V = ∅
    · exact Or.inl empty
    right
    obtain ⟨x, member⟩ := Set.nonempty_iff_ne_empty.mpr empty
    apply Set.eq_univ_of_forall
    intro y
    by_contra outside
    have cover : (Set.univ : Set S) ⊆ V ∪ Vᶜ := by
      intro z _
      exact Classical.em (z ∈ V)
    obtain ⟨z, _, inside, missing⟩ := connected V Vᶜ clopen.2 clopen.1.isOpen_compl cover
      ⟨x, Set.mem_univ _, member⟩ ⟨y, Set.mem_univ _, outside⟩
    exact missing inside
  · rintro ⟨nonempty, trivialClopens⟩
    refine ⟨nonempty, ?_⟩
    rintro U V openU openV cover ⟨x, _, inU⟩ ⟨y, _, inV⟩
    by_contra disjoint
    have complement : Uᶜ = V := by
      ext z
      constructor
      · intro outside
        exact (cover (Set.mem_univ z)).resolve_left outside
      · intro member inside
        exact disjoint ⟨z, Set.mem_univ _, inside, member⟩
    have closedU : IsClosed U := by
      rw [(OpenAndClosedCriteria U).2, complement]
      exact openV
    rcases trivialClopens U ⟨closedU, openU⟩ with empty | full
    · exact (Set.nonempty_iff_ne_empty.mp ⟨x, inU⟩) empty
    · exact disjoint ⟨y, Set.mem_univ _, full.symm ▸ Set.mem_univ y, inV⟩
abbrev ClopenCharacterization := @definition_A_2_12 -- 241:12-17

/-- On p. 241 Lebl calls a nonempty set disconnected when it
fails to be connected in the subspace topology. -/
def p241_l15 (S : Set X) : Prop := S.Nonempty ∧ ¬IsConnected S
abbrev DisconnectedNonempty := @p241_l15 -- 241:14-17

/-- Definition A.2.12 detects disconnection by a nontrivial
clopen subset. Such a subset supplies a point of S, so the
criterion does not classify the empty set as disconnected. -/
theorem disconnected_iff_exists_nontrivial_clopen (S : Set X) :
    DisconnectedNonempty S ↔ ∃ V : Set S, IsClopen V ∧ V ≠ ∅ ∧ V ≠ Set.univ := by
  constructor
  · rintro ⟨nonempty, disconnected⟩
    by_contra missing
    apply disconnected
    apply (ClopenCharacterization S).mpr
    refine ⟨nonempty, ?_⟩
    intro V clopen
    by_cases empty : V = ∅
    · exact Or.inl empty
    · right
      by_contra proper
      exact missing ⟨V, clopen, empty, proper⟩
  · rintro ⟨V, clopen, nonempty, proper⟩
    obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr nonempty
    refine ⟨⟨x.val, x.property⟩, ?_⟩
    intro connected
    exact ((ClopenCharacterization S).mp connected).2 V clopen |>.elim nonempty proper

/-- Page 241, before Proposition A.2.13. For a cover of the whole space,
nonempty traces are just nonempty sets, and an empty common
trace means that the two open sets are disjoint. -/
theorem p241_l18 [Nonempty X] :
    DisconnectedNonempty (Set.univ : Set X) ↔
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∩ V = ∅ ∧
        U.Nonempty ∧ V.Nonempty ∧ Set.univ = U ∪ V := by
  constructor
  · rintro ⟨nonempty, disconnected⟩
    by_contra noPartition
    apply disconnected
    refine ⟨nonempty, ?_⟩
    rintro U V openU openV cover ⟨x, _, inU⟩ ⟨y, _, inV⟩
    by_contra noOverlap
    have disjoint : U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z both
      exact noOverlap ⟨z, Set.mem_univ _, both⟩
    exact noPartition ⟨U, V, openU, openV, disjoint, ⟨x, inU⟩, ⟨y, inV⟩,
      Set.Subset.antisymm cover (Set.subset_univ _)⟩
  · rintro ⟨U, V, openU, openV, disjoint, ⟨x, inU⟩, ⟨y, inV⟩, cover⟩
    refine ⟨Set.univ_nonempty, ?_⟩
    intro connected
    obtain ⟨z, _, both⟩ := connected.2 U V openU openV cover.subset
      ⟨x, Set.mem_univ _, inU⟩ ⟨y, Set.mem_univ _, inV⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨z, both⟩ disjoint
abbrev SpacePartition := @p241_l18 -- 241:18-21

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
