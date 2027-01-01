import Wilansky.TopologyForAnalysis.Appendix.Witnesses
import Wilansky.TopologyForAnalysis.Chapter08.AbsoluteClosedness
import Wilansky.TopologyForAnalysis.Chapter08.SeparationTests
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter04 Chapter05 Chapter07 Chapter08
universe u

open Filter in
theorem p359_l07 {X : Type u} [TopologicalSpace X] [T3Space X]
    (absolute : ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (e : X → Y),
      IsEmbedding e → IsSeqClosed (range e)) : CountablyCompactSpace X := by
  apply theorem_7_1_2_ii.mpr
  intro sequence
  by_contra! fails
  let F := Filter.map sequence atTop
  letI := filterExtension F
  haveI : T2Space (Option X) := by
    apply filterExtensionHausdorff F
    intro x
    have misses := mt (lemma_7_1_1 (x := x) sequence).mpr (fails x)
    obtain ⟨U,bad⟩ := not_forall.mp misses
    obtain ⟨near,rare⟩ := Classical.not_imp.mp bad
    obtain ⟨K,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
    have tail : Uᶜ ∈ F := not_frequently.mp rare
    refine ⟨Kᶜ,mem_of_superset tail (compl_subset_compl.mpr inside),closed.isOpen_compl,?_⟩
    rw [closure_compl]
    exact fun miss => miss (mem_interior_iff_mem_nhds.mpr around)
  have embedding : IsEmbedding (some : X → Option X) := specialEmbedding _ _ _ _
  have limit : Tendsto (some ∘ sequence) atTop (𝓝 none) :=
    tendsto_nhds.mpr fun _ opened hit => opened.2 hit
  have absent : none ∉ range (some : X → Option X) := by simp
  have inside (n : ℕ) : (some ∘ sequence) n ∈ range (some : X → Option X) :=
    mem_range_self (sequence n)
  exact absent (absolute _ _ embedding inside limit)
abbrev AbsolutelySequentiallyClosedRegularHausdorffCountablyCompact := @p359_l07

private def lowerNaturals : TopologicalSpace ℕ where
  IsOpen U := ∀ m n : ℕ, m ≤ n → n ∈ U → m ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ left right m n le hit := ⟨left m n le hit.1,right m n le hit.2⟩
  isOpen_sUnion family opens m n le hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact mem_sUnion.mpr ⟨U,member,opens U member m n le inside⟩

theorem p359_l09_counterexample :
    letI := lowerNaturals
    NormalSpace ℕ ∧ IsCountablyCompact ({0} : Set ℕ) ∧
      ¬ IsCountablyCompact (closure ({0} : Set ℕ)) := by
  letI := lowerNaturals
  have dense : Dense ({0} : Set ℕ) := by
    apply dense_iff_inter_open.mpr
    rintro U opened ⟨n,member⟩
    exact ⟨0,opened 0 n (Nat.zero_le n) member,rfl⟩
  rw [dense.closure_eq,isCountablyCompact_univ_iff]
  exact ⟨problem_8_5_103_counterexample.1,isCompact_singleton.isCountablyCompact,
    problem_8_5_103_counterexample.2.2⟩
abbrev DenseSingletonInNormalSpaceWithoutCountableCompactness := p359_l09_counterexample

theorem p359_l40_counterexample :
    letI := lowerNaturals
    Pseudocompact ℕ ∧ (∀ S : Set ℕ, IsClosed S → Pseudobounded S → Pseudocompact S) ∧
      ¬ CountablyCompactSpace ℕ := by
  letI := lowerNaturals
  haveI : NormalSpace ℕ := problem_8_5_103_counterexample.1
  exact ⟨problem_8_5_103_counterexample.2.1,fun _ closed => problem_8_6_112_b closed,
    problem_8_5_103_counterexample.2.2⟩
abbrev ClosedPseudoboundedTestsCanMissCountableCompactness := p359_l40_counterexample
-- `[T35Space X]` added because of Errata Wilansky-096.
theorem p359_l40_corrected {X : Type*} [TopologicalSpace X] [T35Space X] (bounded : Pseudocompact X)
    (test : ∀ S : Set X, IsClosed S → Pseudobounded S → Pseudocompact S) :
    CountablyCompactSpace X := (problem_8_6_113 bounded).mp test
abbrev TychonoffClosedPseudoboundedTest := @p359_l40_corrected

theorem p359_l59_counterexample :
    letI : TopologicalSpace (ℕ × ℝ) := induced Prod.fst inferInstance
    (∀ S : Set (ℕ × ℝ), S.Countable → IsClosed S → IsCountablyCompact S) ∧
    ¬ CountablyCompactSpace (ℕ × ℝ) := by
  letI : TopologicalSpace (ℕ × ℝ) := induced Prod.fst inferInstance
  constructor
  · intro S small closed
    obtain ⟨U,_,rfl⟩ := isClosed_induced_iff.mp closed
    rcases U.eq_empty_or_nonempty with empty | ⟨n,member⟩
    · rw [empty,preimage_empty]
      exact isCompact_empty.isCountablyCompact
    · haveI := small.to_subtype
      let fiber := fun x : ℝ => (⟨(n,x),member⟩ : ↥((Prod.fst : ℕ × ℝ → ℕ) ⁻¹' U))
      have injective : Function.Injective fiber :=
        fun _ _ same => congrArg Prod.snd (congrArg Subtype.val same)
      exact (not_countable injective.countable).elim
  · intro compact
    have projection : Continuous (Prod.fst : ℕ × ℝ → ℕ) := continuous_induced_dom
    have onto : Function.Surjective (Prod.fst : ℕ × ℝ → ℕ) := fun n => ⟨(n,0),rfl⟩
    apply problem_5_4_13 (X := ℕ)
    apply isCountablyCompact_univ_iff.mp
    simpa only [image_univ,onto.range_eq] using
      CountablyCompactSpace.isCountablyCompact_univ.image projection
abbrev UncountableFibersDefeatCountableClosedTests := p359_l59_counterexample
-- `[T1Space X]` added because of Errata Wilansky-096.
theorem p359_l59_corrected {X : Type*} [TopologicalSpace X] [T1Space X]
    (test : ∀ S : Set X, S.Countable → S.Infinite → IsClosed S → IsCountablyCompact S) :
    CountablyCompactSpace X := problem_7_1_104_ii.mpr fun S small closed =>
  S.finite_or_infinite.elim (fun few => few.isCompact.isCountablyCompact)
    fun many => test S small many closed
abbrev ClosedCountablyInfiniteTest := @p359_l59_corrected

theorem p387_l64 {X : Type*} [TopologicalSpace X] [NormalSpace X] {S : Set X}
    (compact : IsCountablyCompact S) : Pseudocompact ↥(closure S) := by
  apply problem_8_6_112_b isClosed_closure
  intro f
  have small : IsCompact (f '' S) := (compact.image f.continuous).isCompact
  have contained : f '' closure S ⊆ f '' S := by
    simpa only [small.isClosed.closure_eq] using
      (image_closure_subset_closure_image (s := S) f.continuous)
  exact ⟨small.bddAbove.mono contained,small.bddBelow.mono contained⟩
abbrev CountablyCompactClosurePseudocompactInNormalSpace := @p387_l64

-- `[T4Space X]` in place of normality alone because of Errata Wilansky-043.
theorem p359_l09_corrected {X : Type*} [TopologicalSpace X] [T4Space X] {S : Set X}
    (compact : IsCountablyCompact S) : IsCountablyCompact (closure S) := by
  haveI := (isClosed_closure (s := S)).isClosedEmbedding_subtypeVal.normalSpace
  exact isCountablyCompact_iff_countablyCompactSpace.mpr
    (problem_8_5_103_corrected.mp (p387_l64 compact))
abbrev CountablyCompactClosureInNormalHausdorffSpace := @p359_l09_corrected

end Wilansky.TopologyForAnalysis.Appendix
