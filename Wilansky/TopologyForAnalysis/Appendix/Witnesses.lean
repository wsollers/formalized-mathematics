import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.Products
import Wilansky.TopologyForAnalysis.Chapter08.InfinityLimits
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces
import Wilansky.TopologyForAnalysis.Chapter06.BinaryCodes
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Wilansky.TopologyForAnalysis.Chapter03.SequenceExamples
import Wilansky.TopologyForAnalysis.Chapter09.Countable
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter04 Chapter05 Chapter08
variable {X : Type*} [TopologicalSpace X]

theorem p355_l29 (X : Type*) (t : TopologicalSpace X) (closed : @T1Space X t)
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T1Space X s → s = t) : @CompactSpace X t := by
  letI := t
  have same := minimal .cofinite problem_4_1_5 (p067_l08 X)
  rw [← same]
  exact (@isCompact_univ_iff X .cofinite).mp (problem_5_4_14 univ)
abbrev MinimalClosedPointTopologyCompact := p355_l29

theorem p358_l14 : IsPreconnected ({0} : Set ℝ) ∧ IsPreconnected ({1} : Set ℝ) ∧
    ¬ IsPreconnected (({0} : Set ℝ) ∪ {1}) := by
  refine ⟨isPreconnected_singleton,isPreconnected_singleton,fun connected => ?_⟩
  have small : (({0} : Set ℝ) ∪ {1}).Countable :=
    (countable_singleton _).union (countable_singleton _)
  exact zero_ne_one (small.isTotallyDisconnected _ Subset.rfl connected
    (Or.inl rfl) (Or.inr rfl))
abbrev TwoConnectedSingletonsHaveDisconnectedUnion := p358_l14

theorem p359_l53_counterexample :
    (∀ n : ℕ, IsOpen ({n} : Set ℕ) ∧ IsCompact ({n} : Set ℕ)) ∧
    Pairwise (fun m n : ℕ => Disjoint ({m} : Set ℕ) {n}) ∧ (⋃ n : ℕ, ({n} : Set ℕ)) = univ ∧
    ¬ CountablyCompactSpace ℕ :=
  ⟨fun _ => ⟨isOpen_discrete _,isCompact_singleton⟩,
    fun _ _ different => disjoint_singleton.mpr different,
    eq_univ_of_forall fun n => mem_iUnion.mpr ⟨n,rfl⟩,
    problem_5_4_13⟩
abbrev CountableDiscreteSumRefutesCompactSummandsTest := p359_l53_counterexample

theorem p359_l53 {I : Type*} {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] (base : ∀ i, Y i) :
    CountablyCompactSpace {f : ∀ i, Y i // {i | f i ≠ base i}.Countable} := by
  classical
  refine ⟨isCountablyCompact_iff_seq_clusterPt.mpr ?_⟩
  intro p _
  let A : Set I := ⋃ n, {i | (p n).val i ≠ base i}
  have small : A.Countable := countable_iUnion fun n => (p n).property
  let part : Set (∀ i, Y i) := Set.pi univ fun i => if i ∈ A then univ else {base i}
  have compact : IsCompact part := isCompact_univ_pi fun i => by
    split_ifs
    · exact isCompact_univ
    · exact isCompact_singleton
  have inside : part ⊆ range (Subtype.val : {f : ∀ i, Y i // {i | f i ≠ base i}.Countable} → _) := by
    intro f hf
    refine ⟨⟨f,small.mono fun i hi => ?_⟩,rfl⟩
    by_contra out
    exact hi (by simpa [out] using hf i (mem_univ i))
  have traced := IsEmbedding.subtypeVal.isCompact_preimage_iff inside |>.mpr compact
  obtain ⟨f,_,cluster⟩ := traced.exists_mapClusterPt (f := atTop) (u := p) (by
    refine tendsto_principal.mpr (Eventually.of_forall fun n i _ => ?_)
    by_cases h : i ∈ A
    · simp [h]
    · have same : (p n).val i = base i := by
        by_contra ne
        exact h (mem_iUnion.mpr ⟨n,ne⟩)
      simp [h,same])
  exact ⟨f,mem_univ f,cluster⟩
abbrev CountablySupportedCompactProductsCountablyCompact := @p359_l53

theorem p359_l78 : LindelofSpace ℚ ∧ ¬ CountablyCompactSpace ℚ := by
  refine ⟨inferInstance,fun small => ?_⟩
  haveI : CompactSpace ℚ := theorem_5_4_1
  exact Chapter09.example_9_3_1_rationals inferInstance
abbrev RationalLineLindelofNotCountablyCompact := p359_l78

theorem p360_l75 {t : TopologicalSpace X} (finer : t ≤ ⊥) : @DiscreteTopology X t :=
  ⟨le_bot_iff.mp finer⟩
abbrev NoStrictDiscreteRefinement := @p360_l75

theorem p362_l50 : Countable (OnePoint RationalCopy) ∧ FrechetUrysohnSpace (OnePoint RationalCopy) ∧
    CompactSpace (OnePoint RationalCopy) ∧ CompactSetsClosed (OnePoint RationalCopy) ∧
    ¬ FirstCountableTopology (OnePoint RationalCopy) :=
  ⟨problem_8_1_113_d.1,problem_8_1_209,inferInstance,problem_8_1_205.1,
    fun first => problem_8_1_113_d.2 (first.nhds_generated_countable _)⟩
abbrev CountableFrechetCompactKCWithoutCountableCharacter := p362_l50

theorem p363_l59 : Hemicompact ℝ := problem_8_1_125
abbrev RealLineHemicompact := p363_l59

theorem p363_l57 [Uncountable X] [DiscreteTopology X] : ¬ Hemicompact X :=
  fun hemi => example_8_1_4_discrete (problem_8_1_112_a hemi)
abbrev UncountableDiscreteNotHemicompact := @p363_l57

theorem p363_l14 [Uncountable X] [DiscreteTopology X] :
    Hemicompact (OnePoint X) ∧ IsOpenEmbedding ((↑) : X → OnePoint X) ∧ ¬ Hemicompact X :=
  ⟨p363_l13,OnePoint.isOpenEmbedding_coe,p363_l57⟩
abbrev OpenSubspaceLosesHemicompactness := @p363_l14

theorem p365_l11 [FrechetUrysohnSpace X] [T2Space X] : CompactlyCoherentSpace X :=
  inferInstance
abbrev FrechetHausdorffCompactCoherence := @p365_l11

theorem p367_l25 [FirstCountableTopology X] (hemi : Hemicompact X)
    (unique : UniqueSequences X) : LocallyCompactSpace X := by
  haveI := problem_4_1_117_e unique
  exact problem_8_1_129_local hemi example_5_4_4_a (.inl inferInstance)
abbrev FirstCountableHemicompactUniqueLimitsLocallyCompact := @p367_l25

theorem p372_l07 [Countable X] [PreconnectedSpace X] : Pseudocompact X := by
  intro f
  have finite : (range f).Finite := Set.Subsingleton.finite (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact p092_l30 f f.continuous x y)
  exact ⟨finite.bddAbove,finite.bddBelow⟩
abbrev CountableConnectedSpacesPseudocompact := @p372_l07

theorem p380_l45 : SeqCompactSpace (OnePoint RationalCopy) := by
  haveI : FrechetUrysohnSpace (OnePoint RationalCopy) := problem_8_1_209
  exact p380_l10
abbrev RationalExtensionSequentiallyCompact := p380_l45

theorem p381_l49 : Countable (OnePoint RationalCopy) ∧ CompactSetsClosed (OnePoint RationalCopy) ∧
    CompactSpace (OnePoint RationalCopy) ∧ FrechetUrysohnSpace (OnePoint RationalCopy) ∧
    ¬ T2Space (OnePoint RationalCopy) :=
  ⟨problem_8_1_113_d.1,problem_8_1_205.1,inferInstance,problem_8_1_209,problem_8_1_205.2.2⟩
abbrev CountableFrechetCompactKCNotHausdorff := p381_l49

theorem p385_l22 (X : Type*) [Infinite X] : ¬ @UniqueSequences X .cofinite := by
  let sequence := Infinite.natEmbedding X
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  exact fun unique => different (unique sequence x y
    (problem_3_1_102 sequence.injective x) (problem_3_1_102 sequence.injective y))
abbrev InfiniteCofiniteSequenceAmbiguity := p385_l22

theorem p354_l42 [Countable X] [Infinite X] [T1Space X]
    (noIsolated : ∀ x : X, ¬ IsOpen {x}) : IsMeagre (univ : Set X) :=
  Chapter09.countableSmall countable_univ fun x _ => noIsolated x
abbrev CountableCrowdedClosedPointSpacesMeagre := @p354_l42

theorem p354_l26 : IsMeagre (univ : Set ℚ) := p354_l42 (fun x => not_isOpen_singleton x)
abbrev RationalLineMeagreInItself := p354_l26

theorem p354_l07 : CompactSpace (OnePoint ℚ) ∧ CompactSetsClosed (OnePoint ℚ) ∧
    IsMeagre (univ : Set (OnePoint ℚ)) := by
  obtain ⟨countable,infinite,compact,closed,noIsolated⟩ := Chapter09.problem_9_3_105_compact_kc
  haveI := countable
  haveI := infinite
  haveI := problem_5_4_106_b closed
  exact ⟨compact,closed,p354_l42 noIsolated⟩
abbrev MeagreCompactRationalExtensionWithClosedCompacts := p354_l07

theorem p354_l44 (X : Type*) [Countable X] [Infinite X] :
    @IsMeagre X .cofinite univ := by
  letI : TopologicalSpace X := .cofinite
  haveI := p067_l08 X
  haveI := p358_l18 X
  exact Chapter09.problem_9_3_104_corrected
abbrev CountablyInfiniteCofiniteSpacesMeagre := p354_l44

theorem p353_l73 : @BaireSpace ℚ ⊥ ∧ ¬ BaireSpace ℚ := by
  refine ⟨?_,Chapter09.example_9_3_1_rationals⟩
  letI : TopologicalSpace ℚ := ⊥
  letI : DiscreteTopology ℚ := ⟨rfl⟩
  infer_instance
abbrev DiscreteToRationalCoarseningLosesBaire := p353_l73

theorem p353_l61 : @BaireSpace ℚ ⊥ ∧ Continuous[⊥,inferInstance] (id : ℚ → ℚ) ∧
    Function.Surjective (id : ℚ → ℚ) ∧ ¬ BaireSpace ℚ :=
  ⟨p353_l73.1,continuous_id_of_le bot_le,Function.surjective_id,p353_l73.2⟩
abbrev DiscreteBaireSurjectionOntoNonBaireRationals := p353_l61

theorem p365_l90 : @CompactSetsClosed ℕ ⊥ ∧ ¬ @CompactSetsClosed ℕ .cofinite := by
  refine ⟨?_,problem_5_4_106_h.1.2⟩
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := ⟨rfl⟩
  exact example_5_4_4_a
abbrev CofiniteCoarseningLosesClosedCompactSets := p365_l90

theorem p385_l90 : ZeroDimensional ↥Chapter01.IrrationalNumbers :=
  Chapter06.irrationalClopenBasis
abbrev IrrationalSubspaceClopenBasis := p385_l90

end Wilansky.TopologyForAnalysis.Appendix
