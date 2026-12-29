import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters
import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Chapter10.Infinity
import Wilansky.TopologyForAnalysis.Chapter14.Plank

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter05 Chapter08 Chapter14
variable {X : Type*} [TopologicalSpace X]

theorem p357_l28 [T35Space X] : CompletelyRegularSpace X := inferInstance
abbrev TychonoffCompletelyRegular := @p357_l28

theorem p375_l12 [CompletelyRegularSpace X] : RegularSpace X := inferInstance
abbrev CompleteRegularityImpliesRegularityWithoutClosedPoints := @p375_l12

theorem p357_l14 [LocallyCompactSpace X] [RegularSpace X] : CompletelyRegularSpace X := by
  by_cases compact : CompactSpace X
  · exact theorem_5_4_7_a.2
  haveI : NoncompactSpace X := not_compactSpace_iff.mp compact
  haveI : RegularSpace (OnePoint X) := theorem_8_1_2_regular.mpr inferInstance
  haveI : CompletelyRegularSpace (OnePoint X) := theorem_5_4_7_a.2
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.completelyRegularSpace
abbrev LocallyCompactRegularCompletelyRegular := @p357_l14

theorem p370_l84 [T4Space X] : NormalSpace X := inferInstance
abbrev NormalityOfTFour := @p370_l84

theorem p375_l36 [T3Space X] : RegularSpace X := inferInstance
abbrev RegularityOfTThree := @p375_l36

theorem p381_l41 [FirstCountableTopology X] (closed : CompactSetsClosed X) : T2Space X :=
  problem_4_1_117_e (problem_5_4_106_a closed)
abbrev FirstCountableKCIsHausdorff := @p381_l41

theorem p365_l76 [FrechetUrysohnSpace X] (unique : UniqueSequences X) :
    CompactSetsClosed X := by
  intro K compact
  apply closure_subset_iff_isClosed.mp
  intro x adherent
  obtain ⟨sequence,inside,limit⟩ := mem_closure_iff_seq_limit.mp adherent
  haveI := problem_4_1_117_b unique
  obtain ⟨y,member,cluster⟩ := compact.isCountablyCompact.seq_clusterPt sequence (.of_forall inside)
  by_cases same : x = y
  · exact same.symm ▸ member
  -- Fréchet-Urysohn gives a sequence from the punctured range, not necessarily a subsequence.
  have close : y ∈ closure (range sequence \ {y}) := by
    apply mem_closure_iff_nhds.mpr
    intro U near
    have avoid : ∀ᶠ n in atTop, sequence n ≠ y :=
      limit (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y}ᶜ : Set X) from same))
    obtain ⟨n,hit,different⟩ := ((mapClusterPt_iff_frequently.mp cluster U near).and_eventually avoid).exists
    exact ⟨sequence n,hit,mem_range_self n,different⟩
  obtain ⟨terms,hits,second⟩ := mem_closure_iff_seq_limit.mp close
  have first : Tendsto terms atTop (𝓝 x) := by
    intro U near
    obtain ⟨N,later⟩ := eventually_atTop.mp (limit.eventually (eventually_mem_set.mpr near))
    have finite : ((range sequence \ {y}) \ U).Finite := by
      apply ((finite_Iio N).image sequence).subset
      rintro _ ⟨⟨⟨k,rfl⟩,_⟩,miss⟩
      exact ⟨k,lt_of_not_ge fun h => miss (later k h),rfl⟩
    have outside : y ∈ ((range sequence \ {y}) \ U)ᶜ := fun h => h.1.2 rfl
    change ∀ᶠ n in atTop, terms n ∈ U
    filter_upwards [second.eventually (eventually_mem_set.mpr
      (finite.isClosed.isOpen_compl.mem_nhds outside))] with n away
    exact by_contradiction fun miss => away ⟨hits n,miss⟩
  exact (same (unique terms x y first second)).elim
abbrev FrechetUniqueLimitsCloseCompactSets := @p365_l76

theorem p382_l15 [LocallyCompactSpace X] (closed : CompactSetsClosed X) : T3Space X := by
  haveI := problem_8_1_7 closed
  infer_instance
abbrev LocallyCompactKCIsTThree := @p382_l15

theorem p382_l27 [LocallyCompactSpace X] [T2Space X] : T3Space X := inferInstance
abbrev LocallyCompactHausdorffIsTThree := @p382_l27

theorem p382_l77 [CompletelyRegularSpace X] [T0Space X] : T35Space X :=
  @T35Space.mk X _ inferInstance inferInstance
abbrev CompletelyRegularKolmogorovTychonoff := @p382_l77

theorem p382_l87 [LocallyCompactSpace X] [T2Space X] : T35Space X :=
  @T35Space.mk X _ inferInstance p157_l11.2
abbrev LocallyCompactHausdorffTychonoff := @p382_l87

theorem p383_l16 [NormalSpace X] [T1Space X] : T4Space X :=
  inferInstance
abbrev NormalClosedPointsTFour := @p383_l16

theorem p383_l32 : T4Space CountableOrdinals := @T4Space.mk CountableOrdinals _ inferInstance p340_l26
abbrev CountableOrdinalsTFour := p383_l32

theorem p385_l12 : @T1Space ℕ .cofinite ∧ @CompactSpace ℕ .cofinite ∧
    @SecondCountableTopology ℕ .cofinite ∧ ¬ @UniqueSequences ℕ .cofinite :=
  ⟨p067_l08 ℕ,(@isCompact_univ_iff ℕ .cofinite).mp (problem_5_4_14 univ),
    problem_5_3_3_c ℕ,problem_4_1_117_c.2⟩
abbrev CountableCompactCofiniteNonunique := p385_l12

theorem p385_l23 : UniqueSequences (OnePoint RationalCopy) :=
  problem_5_4_106_a problem_8_1_205.1
abbrev RationalExtensionUniqueSequences := p385_l23

theorem p385_l25 [SequentialSpace X] (closed : ∀ K : Set X, IsCountablyCompact K → IsClosed K) :
    UniqueSequences X :=
  problem_5_4_106_a fun K compact => closed K compact.isCountablyCompact
abbrev ClosedCountablyCompactSetsGiveUniqueLimits := @p385_l25

theorem p385_l27 [SequentialSpace X] (closed : ∀ K : Set X, IsSeqCompact K → IsClosed K) :
    UniqueSequences X := by
  haveI : SecondCountableTopology (OnePoint ℕ) := Chapter10.problem_10_1_112_basis p363_l60
  intro sequence x y first second
  by_contra distinct
  have singleton : IsClosed ({y} : Set X) := by
    simpa using closed _ (IsSeqCompact.range
      (show Continuous (fun _ : OnePoint ℕ => y) from continuous_const).seqContinuous)
  obtain ⟨cutoff,avoids⟩ := eventually_atTop.mp
    (first.eventually (eventually_mem_set.mpr
      (singleton.isOpen_compl.mem_nhds (show x ∈ ({y}ᶜ : Set X) from distinct))))
  let tail : OnePoint ℕ → X := fun p => p.elim x (fun n => sequence (n + cutoff))
  have regular : Continuous tail :=
    (OnePoint.continuous_iff_from_nat tail).mpr (first.comp (tendsto_add_atTop_nat cutoff))
  have contains := closed _ (IsSeqCompact.range regular.seqContinuous)
  obtain ⟨point,equal⟩ := (show y ∈ range tail from contains.closure_subset
    (mem_closure_of_tendsto (second.comp (tendsto_add_atTop_nat cutoff))
      (Eventually.of_forall fun n => ⟨(n : OnePoint ℕ),rfl⟩)))
  induction point using OnePoint.rec with
  | infty => exact distinct equal
  | coe n => exact avoids (n + cutoff) (Nat.le_add_left _ _) equal
abbrev ClosedSequentiallyCompactSetsGiveUniqueLimits := @p385_l27

private theorem closedCountablyCompactOfUnique [SequentialSpace X] (unique : UniqueSequences X)
    {K : Set X} (small : IsCountablyCompact K) : IsClosed K := by
  haveI := problem_4_1_117_b unique
  haveI : SecondCountableTopology (OnePoint ℕ) := Chapter10.problem_10_1_112_basis p363_l60
  apply isSeqClosed_iff_isClosed.mp
  intro u x inside limit
  obtain ⟨y,member,cluster⟩ := small.seq_clusterPt u (.of_forall inside)
  by_cases same : x = y
  · exact same.symm ▸ member
  obtain ⟨cutoff,avoids⟩ := eventually_atTop.mp
    (limit.eventually (eventually_mem_set.mpr
      (isOpen_compl_singleton.mem_nhds (show x ∈ ({y}ᶜ : Set X) from same))))
  -- A tail with its limit is sequentially compact, hence closed by uniqueness.
  let tail : OnePoint ℕ → X := fun p => p.elim x (fun n => u (n + cutoff))
  have regular : Continuous tail :=
    (OnePoint.continuous_iff_from_nat tail).mpr (limit.comp (tendsto_add_atTop_nat cutoff))
  have closed : IsClosed (range tail) := by
    apply isSeqClosed_iff_isClosed.mp
    intro v z hits converges
    obtain ⟨w,inRange,indices,rising,second⟩ :=
      (IsSeqCompact.range regular.seqContinuous) (.of_forall hits)
    exact (unique (v ∘ indices) w z second (converges.comp rising.tendsto_atTop)) ▸ inRange
  have adherent : y ∈ closure (range tail) := by
    apply mem_closure_iff_nhds.mpr
    intro U near
    obtain ⟨n,later,hit⟩ := frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp cluster U near) cutoff
    exact ⟨u n,hit,((n - cutoff : ℕ) : OnePoint ℕ),congrArg u (Nat.sub_add_cancel later)⟩
  obtain ⟨p,equal⟩ := closed.closure_subset adherent
  induction p using OnePoint.rec with
  | infty => exact (same equal).elim
  | coe n => exact (avoids (n + cutoff) (Nat.le_add_left _ _) equal).elim

theorem p381_l76 [SequentialSpace X] (unique : UniqueSequences X)
    (localBase : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCountablyCompact K) :
    T2Space X := by
  haveI := problem_4_1_117_b unique
  haveI : RegularSpace X := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x U near
    obtain ⟨K,around,inside,small⟩ := localBase x U near
    exact ⟨K,around,closedCountablyCompactOfUnique unique small,inside⟩
  infer_instance
abbrev SequentialUniqueLimitsWithCountablyCompactBasesGiveHausdorff := @p381_l76

theorem p381_l76_a [SequentialSpace X] (unique : UniqueSequences X)
    (localBase : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsSeqCompact K) :
    T2Space X := by
  apply p381_l76 unique
  intro x U near
  obtain ⟨K,around,inside,small⟩ := localBase x U near
  exact ⟨K,around,inside,small.isCountablyCompact⟩
abbrev SequentialUniqueLimitsWithSeqCompactBasesGiveHausdorff := @p381_l76_a

theorem p385_l56 (basis : ZeroDimensional X) (S : Set X) : ZeroDimensional S := by
  apply clopenLocalTest.mpr
  intro x U inside opened
  obtain ⟨V,ambient,rfl⟩ := isOpen_induced_iff.mp opened
  obtain ⟨W,both,contains,smaller⟩ := clopenLocalTest.mp basis x.val V inside ambient
  exact ⟨Subtype.val ⁻¹' W,both.preimage continuous_subtype_val,contains,preimage_mono smaller⟩
abbrev ClopenBasesRestrictToSubspaces := @p385_l56

theorem p387_l67 : Continuous (fun p : Plank => p.val.2) ∧
    Function.Surjective (fun p : Plank => p.val.2) :=
  ⟨continuous_snd.comp continuous_subtype_val,fun height => ⟨column 0 height,rfl⟩⟩
abbrev DeletedPlankProjectsOntoClosedOrdinalFactor := p387_l67

end Wilansky.TopologyForAnalysis.Appendix
