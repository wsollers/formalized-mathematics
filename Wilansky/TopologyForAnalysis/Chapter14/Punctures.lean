import Wilansky.TopologyForAnalysis.Chapter14.Sequences
import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies
import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Filter Set Topology TopologicalSpace Chapter04 Chapter08 Chapter11
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ExtremallyDisconnected X]

theorem finitePuncture {F : Set X} (finite : F.Finite) : IsCountablyCompact Fᶜ := by
  apply isCountablyCompact_iff_seq_clusterPt.mpr
  intro u avoids
  by_contra! missing
  obtain ⟨point,_,cluster⟩ := isCompact_univ.isCountablyCompact.seq_clusterPt u
    (.of_forall fun _ => mem_univ _)
  obtain ⟨V,near,closed,small⟩ := exists_mem_nhds_isClosed_subset
    ((finite.diff (t := {point})).isClosed.isOpen_compl.mem_nhds
      (show point ∉ F \ {point} from fun hit => hit.2 rfl))
  have visits : ∃ᶠ n in atTop, u n ∈ V := (mapClusterPt_iff_frequently.mp cluster) V near
  obtain ⟨indices,grows,inside⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => u n ∈ V) fun start => by
      obtain ⟨n,hit,after⟩ := (visits.and_eventually (eventually_gt_atTop start)).exists
      exact ⟨n,after,hit⟩
  have limit : Tendsto (u ∘ indices) atTop (𝓝 point) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro y accumulates
    have inF : y ∈ F := by
      by_contra outside
      exact missing y outside (accumulates.of_comp grows.tendsto_atTop)
    have visited : V ∈ map (u ∘ indices) atTop := mem_map.mpr (Eventually.of_forall inside)
    have inV : y ∈ V := closed.closure_subset
      (clusterPt_iff_forall_mem_closure.mp accumulates V visited)
    exact by_contradiction fun different => small inV ⟨inF,different⟩
  obtain ⟨n,equal,outside⟩ := ((theorem_14_1_5_a _ _ limit).and
    (grows.tendsto_atTop.eventually avoids)).exists
  exact missing point (equal ▸ outside : point ∈ Fᶜ) cluster

theorem example_14_1_2 {x : X} (nonisolated : ¬ IsOpen ({x} : Set X)) :
    ¬ IsCompact ({x}ᶜ : Set X) ∧ IsCountablyCompact ({x}ᶜ : Set X) :=
  ⟨fun compact => nonisolated (isClosed_compl_iff.mp compact.isClosed),
    finitePuncture (finite_singleton _)⟩
abbrev PunctureCountablyCompactNotCompact := @example_14_1_2 -- 321:50-322:9 | Removing a nonisolated point preserves countable compactness but loses compactness.
abbrev p322_l10 := @Chapter07.theorem_7_1_2_iv
abbrev InfiniteSetAccumulationTest := @p322_l10 -- 322:9-11 | In the separated setting, existence of accumulation points for infinite sets characterizes countable compactness.

theorem problem_14_1_102 {F : Set (Beta ℕ)} (finite : F.Finite) (_outside : F ⊆ (range eta)ᶜ) :
    IsCountablyCompact Fᶜ := by
  haveI := (example_14_1_1 (X := ℕ)).1
  exact finitePuncture finite
abbrev FiniteRemainderDeletion := @problem_14_1_102 -- 323:24-25 | Deleting finitely many remainder points leaves a countably compact space.

theorem problem_14_1_115 (f : C(X,ℝ)) {x : X} (nonisolated : ¬ IsOpen ({x} : Set X)) :
    ∃ y ≠ x, f y = f x := by
  by_contra! separates
  have pin : IsGδ ({x} : Set X) := by
    have equality : f ⁻¹' {f x} = {x} := by
      ext y
      exact ⟨fun hit => by_contradiction fun different => separates y different hit,
        fun equal => congrArg f (show y = x from equal)⟩
    rw [← equality]
    exact isClosed_singleton.isGδ.preimage f.continuous
  have near := Chapter05.problem_5_4_201 pin univ_mem isCompact_univ
  have accumulates : x ∈ closure ({x}ᶜ : Set X) := by
    rw [closure_compl]
    intro inside
    exact nonisolated (interior_eq_iff_isOpen.mp
      (Subset.antisymm interior_subset (singleton_subset_iff.mpr inside)))
  obtain ⟨u,avoids,limit⟩ := (Chapter03.theorem_3_1_1 near).mp accumulates
  exact problem_14_1_3 _ avoids limit rfl
abbrev NonisolatedValueRepeated := @problem_14_1_115 -- 324:3-8 | Continuous real functions cannot single out a nonisolated point.

theorem naturalNotIsolated {z : Beta ℕ} (outside : z ∉ range eta) :
    ¬ IsOpen ({z} : Set (Beta ℕ)) := fun opened => problem_8_3_112 outside opened.isGδ

theorem problem_14_1_110 (z : Beta ℕ) : ¬ Pseudocompact (AddedNaturalPoint z) := by
  haveI := (problem_8_3_103_count z).to_subtype
  intro bounded
  haveI := problem_8_6_1_pseudo theorem_8_6_3 bounded
  haveI := (example_14_1_1 (X := ℕ)).1
  have finite := (problem_14_1_107 _ (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace (AddedNaturalPoint z)))).resolve_right
      (not_not.mpr (problem_8_3_103_count z))
  exact (infinite_range_of_injective (etaEmbedding (X := ℕ)).injective)
    (finite.subset (subset_insert _ _))
abbrev SingleAdditionNotPseudocompact := problem_14_1_110 -- 323:46-48 | Countability makes the one-point enlargement realcompact but not compact.

theorem problem_14_1_112_a (z : Beta ℕ) : SeparatedTerms (naturalIn z) := by
  have injective : Function.Injective (naturalIn z) := fun _ _ equal =>
    etaEmbedding.injective (congrArg Subtype.val equal)
  refine ⟨fun n => {naturalIn z n},fun n => ?_,fun _ => rfl,
    fun _ _ different => disjoint_singleton.mpr (injective.ne different)⟩
  convert (problem_8_3_107 n).preimage
    (continuous_subtype_val (p := fun x => x ∈ AddedNaturalPoint z)) using 1
  ext point
  exact Subtype.ext_iff
abbrev NaturalTermsOpenSingletons := problem_14_1_112_a -- 323:53-54 | Singleton neighborhoods separate all natural terms.
theorem problem_14_1_112_b (z : Beta ℕ) (x : AddedNaturalPoint z) :
    ¬ Tendsto (naturalIn z) atTop (𝓝 x) := by
  haveI := problem_14_1_4 (S := AddedNaturalPoint z) (subset_insert _ _)
  exact fun limit => noDistinctLimit limit (problem_14_1_112_a z)
abbrev SeparatedDoesNotMeanConvergent := problem_14_1_112_b -- 323:53-55 | No limit exists, so the alternating layers need not accumulate together.

theorem problem_14_1_106_a : ¬ ExtremallyDisconnected (Beta ℕ × Beta ℕ) := by
  obtain ⟨z,outside⟩ := betaNatOutside
  let D := range (fun n : ℕ => (eta n,eta n))
  have opened : IsOpen D := by
    rw [show D = ⋃ n : ℕ, ({eta n} : Set (Beta ℕ)) ×ˢ {eta n} by
      ext p; simp [D,Prod.ext_iff,eq_comm]]
    exact isOpen_iUnion fun n => (problem_8_3_107 n).prod (problem_8_3_107 n)
  have limit : (z,z) ∈ closure D := by
    apply mem_closure_iff_nhds.mpr
    intro V near
    obtain ⟨m,_,_,hit,_⟩ := problem_8_3_122 outside near
    exact ⟨_,hit,m,rfl⟩
  intro property
  obtain ⟨m,n,different,_,off⟩ := problem_8_3_122 outside
    ((property.open_closure D opened).mem_nhds limit)
  have equal : closure D ⊆ {p : Beta ℕ × Beta ℕ | p.1 = p.2} :=
    closure_minimal (by rintro _ ⟨_,rfl⟩; rfl) (isClosed_eq continuous_fst continuous_snd)
  exact different (etaEmbedding.injective (equal off))
abbrev BetaSquareFailsOpenClosure := problem_14_1_106_a -- 323:34-36 | Closing the open natural diagonal creates a noninterior diagonal point.
theorem problem_14_1_106_b : ¬ Nonempty ((Beta ℕ × Beta ℕ) ≃ₜ Beta (ℕ × ℕ)) := by
  rintro ⟨change⟩
  haveI := (example_14_1_1 (X := ℕ × ℕ)).1
  exact problem_14_1_106_a (extremallyDisconnected_of_homeo change.symm)
abbrev NoHomeomorphismWithBetaOfSquare := problem_14_1_106_b -- 323:37-38 | Even abstract homeomorphism is impossible.

theorem problem_14_1_201 : ExtremallyDisconnected (Beta ℕ) ∧
    ∃ U V : Set (Beta ℕ), IsOpen U ∧ IsOpen V ∧ ¬ closure U ∩ closure V ⊆ U ∪ V := by
  obtain ⟨z,outside⟩ := betaNatOutside
  have opened := etaOpen (X := ℕ) |>.isOpen_range
  exact ⟨(example_14_1_1 (X := ℕ)).1,_,_,opened,opened,
    fun small => (small ⟨etaDense z,etaDense z⟩).elim outside outside⟩
abbrev CoincidentDenseOpensCounterexample := problem_14_1_201 -- 324:9-11 | Taking the dense natural copy twice disproves the proposed inclusion.

end Wilansky.TopologyForAnalysis.Chapter14
