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

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
