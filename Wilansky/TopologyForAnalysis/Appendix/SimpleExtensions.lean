import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Appendix.RemainderDeletions
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter08.AbsoluteClosedness
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter06
variable {X : Type*} [original : TopologicalSpace X] {S : Set X}

private theorem extensionCluster (family : Filter X)
    (ambient : ∃ x ∈ (univ : Set X), ClusterPt x family)
    (outside : (family ⊓ 𝓟 Sᶜ).NeBot → ∃ x ∈ Sᶜ, ClusterPt x (family ⊓ 𝓟 Sᶜ)) :
    ∃ x ∈ (univ : Set X), @ClusterPt X (SimpleExtension original S) x family := by
  by_cases supported : S ∈ family
  · obtain ⟨x,_,cluster⟩ := ambient
    refine ⟨x,trivial,?_⟩
    unfold ClusterPt
    by_cases inside : x ∈ S
    · rw [p111_l31 inside,inf_assoc,inf_eq_right.mpr (le_principal_iff.mpr supported)]
      exact cluster
    · rw [p111_l37 inside]
      exact cluster
  · obtain ⟨x,miss,cluster⟩ := outside (notMem_iff_inf_principal_compl.mp supported)
    refine ⟨x,trivial,?_⟩
    unfold ClusterPt
    rw [p111_l37 (show x ∉ S from miss)]
    exact cluster.mono inf_le_left

theorem p355_l73 [CompactSpace X] (small : IsCompact Sᶜ) :
    @CompactSpace X (SimpleExtension original S) := by
  apply (@isCompact_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty supported
  exact extensionCluster family (isCompact_univ supported) fun nonemptyPart => small inf_le_right
abbrev CompactSimpleExtensionFromCompactComplement := @p355_l73

theorem p359_l51 [CountablyCompactSpace X] (small : IsCountablyCompact Sᶜ) :
    @CountablyCompactSpace X (SimpleExtension original S) := by
  apply (@isCountablyCompact_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty countable supported
  exact extensionCluster family (CountablyCompactSpace.isCountablyCompact_univ supported)
    fun nonemptyPart => small inf_le_right
abbrev CountablyCompactSimpleExtensionFromCountablyCompactComplement := @p359_l51

open Chapter08 in
theorem p354_l92 : ∃ t : TopologicalSpace (Beta ℕ × Beta ℕ),
    @AbsolutelyClosed.{0,0} _ t ∧ @CountablyCompactSpace _ t ∧ ¬ @CompactSpace _ t := by
  obtain ⟨z,outside⟩ := betaNatOutside
  -- Remove a punctured horizontal slice. Its complement is dense but not open.
  let slice : Beta ℕ → Beta ℕ × Beta ℕ := fun a => (a,z)
  have regular : Continuous slice := continuous_id.prodMk continuous_const
  let S := (slice '' ({z}ᶜ : Set (Beta ℕ)))ᶜ
  have dense : Dense S := by
    refine Dense.mono ?_ ((etaDense (X := ℕ)).prodMap (etaDense (X := ℕ)))
    rintro _ ⟨⟨i,j⟩,rfl⟩ ⟨a,_,equal⟩
    exact outside ⟨j,(congrArg Prod.snd equal).symm⟩
  have small : IsCountablyCompact Sᶜ := by
    rw [show Sᶜ = slice '' ({z}ᶜ : Set (Beta ℕ)) from compl_compl _]
    exact (p386_l30 (countable_singleton z)).image regular
  refine ⟨SimpleExtension inferInstance S,problem_8_3_207_absolute dense,p359_l51 small,?_⟩
  intro compact
  have opened : IsOpen S := p111_l23.mp (Chapter05.p104_l14 inf_le_left compact inferInstance)
  have near : slice ⁻¹' S ∈ 𝓝 z :=
    (opened.preimage regular).mem_nhds (by simp [S,slice])
  obtain ⟨_,hit,n,rfl⟩ := mem_closure_iff_nhds.mp (etaDense z) _ near
  exact hit ⟨eta n,fun equal => outside ⟨n,equal⟩,rfl⟩
abbrev AbsolutelyClosedCountablyCompactNoncompactExtension := p354_l92

open Chapter08 in
theorem p366_l09 : ∃ t : TopologicalSpace (Beta ℕ × Beta ℕ),
    @AbsolutelyClosed.{0,0} _ t ∧ ¬ @LindelofSpace _ t := by
  obtain ⟨t,absolute,countable,noncompact⟩ := p354_l92
  exact ⟨t,absolute,fun lindelof => noncompact (@Chapter05.theorem_5_4_1 _ t lindelof countable)⟩
abbrev AbsolutelyClosedHausdorffNeedNotBeLindelof := p366_l09

theorem p366_l56 [LindelofSpace X] (small : IsLindelof Sᶜ) :
    @LindelofSpace X (SimpleExtension original S) := by
  apply (@isLindelof_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty intersections supported
  exact extensionCluster family (isLindelof_univ supported)
    fun nonemptyPart => small inf_le_right
abbrev LindelofSimpleExtensionFromLindelofComplement := @p366_l56

theorem p379_l48 (S : Set X) [SeparableSpace X] [SeparableSpace S] :
    @SeparableSpace X (SimpleExtension original S) := by
  obtain ⟨ambient,small,dense⟩ := exists_countable_dense X
  obtain ⟨part,few,relative⟩ := exists_countable_dense S
  refine @SeparableSpace.mk X (SimpleExtension original S)
    ⟨ambient ∪ Subtype.val '' part,small.union (few.image _),fun x => ?_⟩
  apply (@mem_closure_iff_nhds X (SimpleExtension original S) x _).mpr
  intro U near
  by_cases member : x ∈ S
  · rw [p111_l31 member,mem_inf_principal] at near
    obtain ⟨y,hit,chosen⟩ := mem_closure_iff_nhds.mp (relative ⟨x,member⟩) _
      (continuous_subtype_val.continuousAt (x := (⟨x,member⟩ : S)) near)
    exact ⟨y.val,hit y.property,.inr (mem_image_of_mem _ chosen)⟩
  · rw [p111_l37 member] at near
    obtain ⟨y,hit,chosen⟩ := mem_closure_iff_nhds.mp (dense x) _ near
    exact ⟨y,hit,.inl chosen⟩
abbrev AdjoiningASeparableOpenSetPreservesSeparability := @p379_l48

theorem extensionTrace (S : Set X) :
    induced (Subtype.val : S → X) (SimpleExtension original S) = induced Subtype.val original := by
  simp [SimpleExtension,example_6_2_2,induced_inf,induced_generateFrom_eq,
    show (Subtype.val : S → X) ⁻¹' S = univ from by ext; simp]
  exact le_generateFrom fun _ member => (mem_singleton_iff.mp member).symm ▸ isOpen_univ

theorem p380_l29 [SeqCompactSpace X] (_closed : IsClosed S) (small : IsSeqCompact Sᶜ) :
    @SeqCompactSpace X (SimpleExtension original S) := by
  apply (@isSeqCompact_univ_iff X (SimpleExtension original S)).mp
  intro terms _
  by_cases visits : ∃ᶠ n in atTop, terms n ∈ Sᶜ
  · obtain ⟨x,outside,indices,increasing,limit⟩ := small.subseq_of_frequently_in visits
    refine ⟨x,trivial,indices,increasing,?_⟩
    rwa [p111_l37 (show x ∉ S from outside)]
  · have inside : ∀ᶠ n in atTop, terms n ∈ S := by
      simpa only [not_frequently,mem_compl_iff,not_not] using visits
    obtain ⟨x,indices,increasing,limit⟩ := SeqCompactSpace.tendsto_subseq terms
    refine ⟨x,trivial,indices,increasing,?_⟩
    by_cases member : x ∈ S
    · rw [p111_l31 member]
      exact tendsto_inf.mpr ⟨limit,tendsto_principal.mpr (increasing.tendsto_atTop.eventually inside)⟩
    · rwa [p111_l37 member]
abbrev SequentialCompactnessAfterAdjoiningClosedSet := @p380_l29

theorem p358_l41 (dense : Dense S) (connected : IsPreconnected S) :
    @PreconnectedSpace X (SimpleExtension original S) := by
  have retained : @Dense X (SimpleExtension original S) S := by
    intro x
    by_cases member : x ∈ S
    · exact (@subset_closure X (SimpleExtension original S) S) member
    · rw [@mem_closure_iff_frequently X (SimpleExtension original S) x S,p111_l37 member]
      exact mem_closure_iff_frequently.mp (dense x)
  have stillConnected : @IsPreconnected X (SimpleExtension original S) S := by
    rw [@isPreconnected_iff_preconnectedSpace X (SimpleExtension original S) S]
    change @PreconnectedSpace S (induced Subtype.val (SimpleExtension original S))
    rw [extensionTrace]
    exact isPreconnected_iff_preconnectedSpace.mp connected
  letI := SimpleExtension original S
  have connectedClosure := stillConnected.closure
  rw [retained.closure_eq] at connectedClosure
  exact preconnectedSpace_iff_univ.mpr connectedClosure
abbrev DenseConnectedNewOpenKeepsSpaceConnected := @p358_l41

theorem p355_l105 : CompactSpace (OnePoint ℕ) ∧
    ¬ @CompactSpace (OnePoint ℕ) (SimpleExtension inferInstance {OnePoint.infty}) := by
  refine ⟨inferInstance,fun compact => ?_⟩
  have opened : IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) :=
    p111_l23.mp (Chapter05.p104_l14 inf_le_left compact inferInstance)
  have dense : Dense (range ((↑) : ℕ → OnePoint ℕ)) := OnePoint.denseRange_coe
  obtain ⟨_,hit,⟨n,rfl⟩⟩ := dense_iff_inter_open.mp dense _ opened (singleton_nonempty _)
  exact OnePoint.coe_ne_infty n hit
abbrev OpeningTheLimitOfACompactSequenceDestroysCompactness := p355_l105

open Chapter04 Chapter05

private theorem compactOfExcludedPoint {t : TopologicalSpace X} {x : X}
    (coarser : ExcludedPointTopology x ≤ t) : @CompactSpace X t := by
  letI := t
  apply isCompact_univ_iff.mp
  apply isCompact_of_finite_subcover
  intro ι U opened cover
  obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ x))
  have full : U i = univ := coarser _ (opened i) hit
  exact ⟨{i},fun y _ => mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,by rw [full]; trivial⟩⟩

universe u

open Chapter08 in
theorem p386_l38_counterexample :
    ∃ (Y : Type) (_ : TopologicalSpace Y), CompactlyCoherentSpace Y ∧
      ¬ ∃ (A : Type u) (_ : TopologicalSpace A), LocallyCompactSpace A ∧ T2Space A ∧
        ∃ q : A → Y, IsQuotientMap q := by
  letI := Chapter02.CocountableTopology ℝ
  letI := excludedExtension ℝ
  haveI : CompactSpace (Option ℝ) := compactOfExcludedPoint (x := none)
    (fun _ opened hit => problem_8_1_1_hint opened hit)
  refine ⟨Option ℝ,inferInstance,problem_8_1_118_a,?_⟩
  rintro ⟨A,top,locally,separated,q,quotient⟩
  -- The original cocountable line is open, but it fails the compact test.
  have opened : IsOpen (range (some : ℝ → Option ℝ)) := by
    have full : (some : ℝ → Option ℝ) ⁻¹' range some = univ :=
      eq_univ_of_forall fun x => mem_range_self x
    exact ⟨by rw [full]; exact isOpen_univ,fun _ => full⟩
  haveI := (p386_l40 quotient (Or.inl opened)).2.2
  let back := (problem_8_1_1 (X := ℝ)).1.toHomeomorph.symm
  exact problem_8_1_115_b (p365_l29 (theorem_6_5_1 back.continuous back.isOpenMap back.surjective))
abbrev CompactExcludedExtensionHasNoLocallyCompactHausdorffPresentation := @p386_l38_counterexample

private theorem oneGenerator {S : Set X} {x : X} (miss : x ∉ S) :
    ExcludedPointTopology x ≤ generateFrom {S} := by
  apply le_generateFrom
  intro U member
  rw [mem_singleton_iff.mp member]
  exact fun hit => False.elim (miss hit)

private theorem openingExcludedPoint (x : X) :
    @DiscreteTopology X (SimpleExtension (ExcludedPointTopology x) {x}) := by
  letI := SimpleExtension (ExcludedPointTopology x) {x}
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  by_cases same : x = y
  · subst y
    exact extraOpen _ _
  exact (inf_le_left : SimpleExtension (ExcludedPointTopology x) {x} ≤ ExcludedPointTopology x)
    _ (fun hit => False.elim (same hit))

theorem p359_l88 : @CountablyCompactSpace ℝ (ExcludedPointTopology 0) ∧
    ¬ @CountablyCompactSpace ℝ (SimpleExtension (ExcludedPointTopology 0) {0}) := by
  constructor
  · letI := ExcludedPointTopology (0 : ℝ)
    haveI := compactOfExcludedPoint (x := (0 : ℝ)) le_rfl
    infer_instance
  letI := SimpleExtension (ExcludedPointTopology (0 : ℝ)) {0}
  haveI := openingExcludedPoint (0 : ℝ)
  exact problem_5_4_13
abbrev OpeningExcludedPointLosesCountableCompactness := p359_l88

theorem p359_l73 : ∃ t u : TopologicalSpace ℝ, @CountablyCompactSpace ℝ t ∧
    @CountablyCompactSpace ℝ u ∧ ¬ @CountablyCompactSpace ℝ (t ⊓ u) := by
  refine ⟨ExcludedPointTopology 0,generateFrom {{0}},p359_l88.1,?_,p359_l88.2⟩
  letI : TopologicalSpace ℝ := generateFrom {{0}}
  haveI := compactOfExcludedPoint (oneGenerator (show (1 : ℝ) ∉ ({0} : Set ℝ) from one_ne_zero))
  infer_instance
abbrev JoinCanLoseCountableCompactness := p359_l73

theorem p366_l91 : @LindelofSpace ℝ (ExcludedPointTopology 0) ∧
    ¬ @LindelofSpace ℝ (SimpleExtension (ExcludedPointTopology 0) {0}) := by
  constructor
  · letI := ExcludedPointTopology (0 : ℝ)
    haveI := compactOfExcludedPoint (x := (0 : ℝ)) le_rfl
    infer_instance
  letI := SimpleExtension (ExcludedPointTopology (0 : ℝ)) {0}
  haveI := openingExcludedPoint (0 : ℝ)
  exact problem_5_3_5
abbrev OpeningExcludedPointLosesLindelof := p366_l91

theorem p366_l28 : ∃ t u : TopologicalSpace ℝ, @LindelofSpace ℝ t ∧
    @LindelofSpace ℝ u ∧ ¬ @LindelofSpace ℝ (t ⊓ u) := by
  refine ⟨ExcludedPointTopology 0,generateFrom {{0}},p366_l91.1,?_,p366_l91.2⟩
  letI : TopologicalSpace ℝ := generateFrom {{0}}
  haveI := compactOfExcludedPoint (oneGenerator (show (1 : ℝ) ∉ ({0} : Set ℝ) from one_ne_zero))
  infer_instance
abbrev JoinCanLoseLindelof := p366_l28

theorem p367_l61 : ∃ t u : TopologicalSpace ℝ, @LocallyCompactSpace ℝ t ∧
    @CompactSpace ℝ u ∧ ¬ @LocallyCompactSpace ℝ (t ⊓ u) := by
  obtain ⟨x,irrational⟩ := dense_irrational.nonempty
  exact ⟨inferInstance,generateFrom {range ((↑) : ℚ → ℝ)},inferInstance,
    compactOfExcludedPoint (oneGenerator (x := x) irrational),p111_l59⟩
abbrev LocallyCompactJoinedWithCompactCanLoseLocalCompactness := p367_l61

theorem p370_l19 : ∃ t u : TopologicalSpace ℝ, @NormalSpace ℝ t ∧
    @NormalSpace ℝ u ∧ ¬ @NormalSpace ℝ (t ⊓ u) := by
  obtain ⟨x,irrational⟩ := dense_irrational.nonempty
  refine ⟨inferInstance,generateFrom {range ((↑) : ℚ → ℝ)},inferInstance,
    normalOfExcludedPoint (oneGenerator (x := x) irrational),?_⟩
  letI := rationalExtension
  change ¬ NormalSpace ℝ
  intro normal
  have points : T1Space ℝ := Chapter04.problem_4_1_2.2.2.1 p111_l42.1
  have four : T4Space ℝ := Chapter04.p069_l04.mpr ⟨normal,points⟩
  exact p111_l42.2 (Chapter04.problem_4_1_2.1 four).toRegularSpace
abbrev JoinCanLoseNormality := p370_l19

theorem p370_l27 : ∃ (t : TopologicalSpace ℕ) (S : Set ℕ),
    @NormalSpace ℕ t ∧ IsClosed[t] S ∧ ¬ @NormalSpace ℕ (SimpleExtension t S) := by
  -- Every nonempty closed set contains zero. Splitting it off exposes a cofinite space.
  let t := ExcludedPointTopology (0 : ℕ) ⊔ .cofinite
  have closed : IsClosed[t] {0} := by
    refine (@isOpen_compl_iff ℕ {0} t).mp ⟨fun h => False.elim (h rfl),fun _ => ?_⟩
    rw [compl_compl]
    exact finite_singleton 0
  refine ⟨t,{0},normalOfExcludedPoint (x := 0) le_sup_left,closed,?_⟩
  letI := SimpleExtension t {0}
  have point {a : ℕ} (ne : a ≠ 0) : IsClosed {a} := by
    have old : IsOpen[t] ({0,a} : Set ℕ)ᶜ := by
      refine ⟨fun h => False.elim (h (Or.inl rfl)),fun _ => ?_⟩
      rw [compl_compl]
      exact (finite_singleton a).insert 0
    rw [← isOpen_compl_iff,show ({a} : Set ℕ)ᶜ = {0} ∪ ({0,a} : Set ℕ)ᶜ by
      ext y; simp; grind]
    exact (extraOpen t {0}).union ((inf_le_left : SimpleExtension t {0} ≤ t) _ old)
  have large {a : ℕ} (ne : a ≠ 0) {U : Set ℕ} (opened : IsOpen U) (hit : a ∈ U) :
      Uᶜ.Finite := by
    have near := opened.mem_nhds hit
    rw [p111_l37 (original := t) (show a ∉ ({0} : Set ℕ) from ne)] at near
    obtain ⟨V,inside,ordinary,member⟩ := (@mem_nhds_iff ℕ t _ _).mp near
    have cofinite : IsOpen[.cofinite] V := (le_sup_right : TopologicalSpace.cofinite ≤ t) _ ordinary
    have small : Vᶜ.Finite := cofinite ⟨a,member⟩
    exact small.subset (compl_subset_compl.mpr inside)
  intro normal
  obtain ⟨U,V,left,right,first,second,apart⟩ := normal_separation
    (point (by decide : (1 : ℕ) ≠ 0)) (point (by decide : (2 : ℕ) ≠ 0))
    (disjoint_singleton.mpr (by decide))
  apply (infinite_univ (α := ℕ))
  apply ((large (by decide : (1 : ℕ) ≠ 0) left (first rfl)).union
    (large (by decide : (2 : ℕ) ≠ 0) right (second rfl))).subset
  intro n _
  exact (em (n ∈ U)).elim (fun h => Or.inr (disjoint_left.mp apart h)) Or.inl
abbrev OpeningAClosedPointCanDestroyNormality := p370_l27

theorem p375_l67_counterexample :
    Dense (univ : Set ℝ) ∧ @RegularSpace ℝ (SimpleExtension inferInstance univ) := by
  rw [p111_l23.mpr isOpen_univ]
  exact ⟨dense_univ,inferInstance⟩
abbrev AdjoiningAnAlreadyOpenDenseSetCanPreserveRegularity := p375_l67_counterexample

end Wilansky.TopologyForAnalysis.Appendix
