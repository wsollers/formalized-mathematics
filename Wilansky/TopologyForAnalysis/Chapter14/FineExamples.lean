import Wilansky.TopologyForAnalysis.Chapter14.FineCompleteness
import Wilansky.TopologyForAnalysis.Chapter13.UniformTests
import Mathlib.Topology.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology UniformSpace Chapter10 Chapter11 Chapter13
open scoped Uniformity
variable {X Y F : Type*}

theorem problem_14_4_102 [UniformSpace X] [T1Space X] [(𝓤 X).IsCountablyGenerated]
    (fine : 𝓤 X = DiagonalFilter X) (crowded : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    CompactSpace X := by
  obtain ⟨V,basis⟩ := (𝓤 X).exists_antitone_basis
  apply isCompact_univ_iff.mp
  apply isCompact_iff_isSeqCompact.mpr
  intro terms _
  suffices ∃ x, MapClusterPt x atTop terms by
    obtain ⟨x,cluster⟩ := this
    exact ⟨x,mem_univ _,cluster.tendsto_subseq⟩
  by_contra! noCluster
  have avoid (x : X) : ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, terms n ∉ U := by
    by_contra! impossible
    apply noCluster x
    exact mapClusterPt_iff_frequently.mpr fun U near => by
      simpa [Filter.Frequently] using impossible U near
  have other (n : ℕ) : ∃ y, (terms n,y) ∈ V n ∧ terms n ≠ y := by
    by_contra! only
    apply crowded (terms n)
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    exact mem_of_superset (ball_mem_nhds _ (basis.mem n)) fun y hit => (only y hit).symm
  choose other close different using other
  let bad (n : ℕ) := ({(terms n,other n)} : Set (X × X))
  have finite : LocallyFinite bad := by
    intro pair
    obtain ⟨U,near,miss⟩ := avoid pair.1
    obtain ⟨N,later⟩ := eventually_atTop.1 miss
    refine ⟨_,continuous_fst.continuousAt.preimage_mem_nhds near,(finite_Iio N).subset ?_⟩
    rintro n ⟨p,eq,hit⟩
    rw [show p = (terms n,other n) from eq] at hit
    exact lt_of_not_ge fun large => later n large hit
  have allowed : (⋃ i, bad i)ᶜ ∈ 𝓤 X := by
    rw [fine]
    apply (finite.isClosed_iUnion (fun _ => isClosed_singleton)).isOpen_compl.mem_nhdsSet.mpr
    rintro ⟨a,b⟩ (same : a = b) member
    obtain ⟨n,eq⟩ := mem_iUnion.mp member
    have equalPair : (a,b) = (terms n,other n) := eq
    exact different n ((congrArg Prod.fst equalPair).symm.trans
      (same.trans (congrArg Prod.snd equalPair)))
  obtain ⟨n,inside⟩ := basis.mem_iff.mp allowed
  exact inside (close n) (mem_iUnion.mpr ⟨n,rfl⟩)
abbrev MetrizableFineUniformityForcesCompactness := @problem_14_4_102 -- 338:47-51 | A cluster-free sequence gives a closed off-diagonal family meeting each basic entourage. | isCompact_iff_isSeqCompact,LocallyFinite.isClosed_iUnion

theorem problem_14_4_103 : 𝓤 ℕ = DiagonalFilter ℕ ∧ ¬ CompactSpace ℕ := by
  refine ⟨le_antisymm ?_ nhdsSet_diagonal_le_uniformity,fun compact =>
    infinite_univ (isCompact_univ (X := ℕ)).finite_of_discrete⟩
  intro U near
  have diagonalNear : diagonal ℕ ∈ 𝓤 ℕ := Chapter13.problem_13_2_101_b.2.1
  exact mem_of_superset diagonalNear (subset_of_mem_nhdsSet near)
abbrev DiscreteFineCounterexample := problem_14_4_103 -- 338:52-54 | The usual natural-number metric already gives the diagonal filter.
theorem problem_14_4_104 :
    @CompleteSpace ℝ (LargestUniformity p338_l24) ∧ ¬ (DiagonalFilter ℝ).IsCountablyGenerated := by
  refine ⟨theorem_14_4_2 p338_l24,fun countable => ?_⟩
  have compact : CompactSpace ℝ :=
    @problem_14_4_102 ℝ (LargestUniformity p338_l24) (inferInstance : T1Space ℝ)
      countable rfl (fun x => not_isOpen_singleton x)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) compact
abbrev RealFineCompleteNonmetrizable := problem_14_4_104 -- 339:6-7 | The complete real diagonal uniformity has no countable basis.

theorem problem_14_4_108 [TopologicalSpace X] [UniformSpace Y] (read : F → X → Y)
    (tests : Set (Set X)) (para : RegularParacompact Y) (fine : 𝓤 Y = DiagonalFilter Y)
    (closedMaps : ∀ f, IsClosedMap (read f)) (closedTests : ∀ S ∈ tests, IsClosed S) :
    TestTopology read tests ≤ SetOpen read tests := by
  apply problem_13_2_102
  intro f S test G near
  obtain ⟨U,opened,inside,smaller⟩ := mem_nhdsSet_iff_exists.mp near
  refine ⟨((read f '' S) ×ˢ Uᶜ)ᶜ,?_,?_⟩
  · rw [fine]
    apply ((closedMaps f S (closedTests S test)).prod opened.isClosed_compl).isOpen_compl.mem_nhdsSet.mpr
    rintro ⟨a,b⟩ (same : a = b) pair
    exact pair.2 (same ▸ inside pair.1)
  intro y hit
  obtain ⟨x,member,close⟩ := expanded.mp hit
  exact smaller (by_contradiction fun outside => close ⟨member,outside⟩)
abbrev ClosedWindowsInFineConvergence := @problem_14_4_108 -- 339:22-25 | Closed images have uniform neighborhoods by deleting a closed product.

theorem problem_14_4_201 :
    RegularParacompact ℕ ∧ 𝓤 ℕ = DiagonalFilter ℕ ∧
    (∀ f : ℕ → ℕ, IsClosedMap f) ∧ IsClosed (univ : Set ℕ) ∧
    TestTopology (id : (ℕ → ℕ) → ℕ → ℕ) {univ} < SetOpen id {univ} := by
  have closed : ∀ f : ℕ → ℕ, IsClosedMap f := fun _ _ _ => isClosed_discrete _
  refine ⟨p338_l24,problem_14_4_103.1,closed,isClosed_univ,
    lt_of_le_of_ne (problem_14_4_108 id _ p338_l24 problem_14_4_103.1 closed
      (by rintro _ rfl; exact isClosed_univ)) ?_⟩
  intro same
  let family (_ : ℕ) := fun _ : ℕ => (0 : ℕ)
  have limit : Tendsto family atTop (@nhds _ (SetOpen id {univ}) (id : ℕ → ℕ)) := by
    apply setOpenLimit.mpr
    rintro _ rfl G _ maps
    exact Eventually.of_forall fun _ _ _ => maps (mem_univ 0)
  rw [← same] at limit
  have eventually := theorem_13_2_1.mp limit univ rfl (diagonal ℕ)
    Chapter13.problem_13_2_101_b.2.1
  obtain ⟨n,close⟩ := eventually.exists
  exact Nat.one_ne_zero (close 1 (mem_univ _))
abbrev FullSupportWindowsStrictlyCoarser := problem_14_4_201 -- 339:26 | Whole-domain range tests cannot distinguish a constant from the identity at the latter's neighborhoods.

end Wilansky.TopologyForAnalysis.Chapter14
