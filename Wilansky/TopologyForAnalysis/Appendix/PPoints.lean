import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Mathlib.Topology.NatEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter03 Chapter04 Chapter07 Chapter10
variable {X : Type*} [TopologicalSpace X]

def PPoint (x : X) : Prop :=
  ∀ V : ℕ → Set X, (∀ n, V n ∈ 𝓝 x) → (⋂ n, V n) ∈ 𝓝 x

theorem p361_l56 [T35Space X] (bounded : Pseudocompact X) (points : ∀ x : X, PPoint x) :
    Finite X := by
  by_contra! infinite
  obtain ⟨U,many,opened,apart⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  choose x hit using fun n => (many n).nonempty
  choose F around closed inside using fun n =>
    exists_mem_nhds_isClosed_subset ((opened n).mem_nhds (hit n))
  have discrete : IndexedDiscreteFamily F := by
    intro y
    have avoid (n : ℕ) : ∃ V ∈ 𝓝 y, (F n ∩ V).Nonempty → y ∈ F n := by
      by_cases member : y ∈ F n
      · exact ⟨univ,univ_mem,fun _ => member⟩
      exact ⟨_,(closed n).isOpen_compl.mem_nhds member,fun ⟨_,a,b⟩ => False.elim (b a)⟩
    choose V near meets using avoid
    refine ⟨_,points y V near,?_⟩
    rintro i ⟨a,ha,va⟩ j ⟨b,hb,vb⟩
    by_contra different
    exact disjoint_left.mp (apart different)
      (inside i (meets i ⟨a,ha,mem_iInter.mp va i⟩))
      (inside j (meets j ⟨b,hb,mem_iInter.mp vb j⟩))
  exact finiteOpenSequence bounded
    ((discreteFinite discrete).subset (fun n => interior_subset (s := F n)))
    (fun _ => isOpen_interior) (fun n => ⟨x n,mem_interior_iff_mem_nhds.mpr (around n)⟩)
abbrev PseudocompactTychonoffPSpaceFinite := @p361_l56

theorem p380_l17 [CountablyCompactSpace X]
    (countable : ∀ x : X, ¬ PPoint x → FirstCountableAt x) : SeqCompactSpace X := by
  apply isSeqCompact_univ_iff.mp
  intro u _
  obtain ⟨x,cluster⟩ := theorem_7_1_2_ii.mp (inferInstanceAs (CountablyCompactSpace X)) u
  refine ⟨x,trivial,?_⟩
  by_cases point : PPoint x
  · -- Without T₁ a term may belong to every neighborhood without equalling x.
    have test (n : ℕ) : ∃ V ∈ 𝓝 x, u n ∈ V → ∀ W ∈ 𝓝 x, u n ∈ W := by
      by_cases all : ∀ W ∈ 𝓝 x, u n ∈ W
      · exact ⟨univ,univ_mem,fun _ => all⟩
      push Not at all
      obtain ⟨W,near,miss⟩ := all
      exact ⟨W,near,fun hit => False.elim (miss hit)⟩
    choose V near forces using test
    obtain ⟨s,rising,visits⟩ := extraction_of_frequently_atTop
      ((lemma_7_1_1 u).mp cluster _ (point V near))
    refine ⟨s,rising,tendsto_def.mpr fun W around => ?_⟩
    exact Eventually.of_forall fun n => forces (s n) (mem_iInter.mp (visits n) (s n)) W around
  letI : (𝓝 x).IsCountablyGenerated := countable x point
  exact subseq_tendsto_of_neBot (f := 𝓝 x) (u := u) cluster
abbrev CountablyCompactFirstCountableOffPPointsSequentiallyCompact := @p380_l17

end Wilansky.TopologyForAnalysis.Appendix
