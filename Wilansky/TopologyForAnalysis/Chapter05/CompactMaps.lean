import Wilansky.TopologyForAnalysis.Chapter05.Compactness
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter04
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {K : Set X}

theorem example_5_4_2 {S : Set ℝ} :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S := Metric.isCompact_iff_isClosed_bounded
abbrev RealHeineBorel := @example_5_4_2
theorem p103_l21 (compact : IsCompact K) {g : X → ℝ} (regular : ContinuousOn g K) :
    BddAbove (g '' K) ∧ BddBelow (g '' K) :=
  ⟨(compact.image_of_continuousOn regular).bddAbove,(compact.image_of_continuousOn regular).bddBelow⟩
abbrev ContinuousCompactBounds := @p103_l21
theorem p103_l23 (compact : IsCompact K) (points : K.Nonempty) {g : X → ℝ}
    (regular : ContinuousOn g K) :
    (∃ x ∈ K, IsMaxOn g K x) ∧ (∃ x ∈ K, IsMinOn g K x) :=
  ⟨compact.exists_isMaxOn points regular,compact.exists_isMinOn points regular⟩
abbrev ContinuousCompactExtrema := @p103_l23
theorem p103_l25 [CompactSpace X] : Pseudocompact X := compactBounds
abbrev CompactImpliesPseudocompact := @p103_l25
theorem example_5_4_3 {M : Type*} [PseudoMetricSpace M] {S : Set M} (compact : IsCompact S) :
    Bornology.IsBounded S := compact.isBounded
abbrev SemimetricCompactSetsBounded := @example_5_4_3
theorem p103_l34 : IsClosed (univ : Set ↥(Ico (0:ℝ) 1)) ∧
    Bornology.IsBounded (univ : Set ↥(Ico (0:ℝ) 1)) ∧
    ¬ IsCompact (univ : Set ↥(Ico (0:ℝ) 1)) := by
  refine ⟨isClosed_univ,?_,fun compact => zero_lt_one.not_ge (isCompact_Ico_iff.mp
    (isCompact_iff_compactSpace.mpr (isCompact_univ_iff.mp compact)))⟩
  apply Metric.isBounded_iff.2
  refine ⟨1,fun x _ y _ => ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq]
  exact abs_le.mpr (by constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2])
abbrev ClosedBoundedMetricSpaceNotCompact := p103_l34
abbrev p103_l43 (f : X → Y) := IsClosedMap f
abbrev ClosedFunction := @p103_l43
theorem theorem_5_4_8 [CompactSpace X] [T2Space Y] (regular : Continuous f) :
    IsClosedMap f := regular.isClosedMap
abbrev CompactToHausdorffClosed := @theorem_5_4_8
theorem theorem_5_4_9 [CompactSpace X] [T2Space Y] (regular : Continuous f)
    (oneToOne : Function.Injective f) : IsEmbedding f :=
  (regular.isClosedEmbedding oneToOne).isEmbedding
abbrev CompactInjectionEmbeds := @theorem_5_4_9

def p104_l19 (X : Type*) [TopologicalSpace X] := ∀ K : Set X, IsCompact K → IsClosed K
abbrev CompactSetsClosed := p104_l19
theorem example_5_4_4_a [T2Space X] : CompactSetsClosed X := fun _ compact => compact.isClosed
abbrev HausdorffImpliesKC := @example_5_4_4_a
theorem p104_l25_maps [CompactSpace X] (target : CompactSetsClosed Y) (regular : Continuous f) :
    IsClosedMap f := fun _ closed => target _ (closed.isCompact.image regular)
abbrev CompactToKCClosed := @p104_l25_maps
theorem problem_5_4_105_c [CompactSpace X] (target : CompactSetsClosed Y) (regular : Continuous f)
    (oneToOne : Function.Injective f) : IsEmbedding f :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap regular oneToOne
    (p104_l25_maps target regular)).isEmbedding
abbrev CompactInjectionIntoKCEmbeds := @problem_5_4_105_c
variable {Z : Type*} {fine coarse : TopologicalSpace Z}
theorem p104_l25_order (weaker : fine ≤ coarse) (compact : @CompactSpace Z fine)
    (target : @CompactSetsClosed Z coarse) : fine = coarse := by
  obtain ⟨⟨inducedEq⟩,_⟩ := @problem_5_4_105_c Z Z fine coarse id compact target
    (continuous_id_of_le weaker) Function.injective_id
  exact inducedEq.trans (@induced_id Z coarse)
abbrev ComparableCompactAndKCAgree := @p104_l25_order
theorem p104_l14 (weaker : fine ≤ coarse) (compact : @CompactSpace Z fine)
    (separated : @T2Space Z coarse) : fine = coarse :=
  p104_l25_order weaker compact (@example_5_4_4_a Z coarse separated)
abbrev FineCompactCoarseHausdorffAgree := @p104_l14
theorem theorem_5_4_10 (ordered : fine ≤ coarse ∨ coarse ≤ fine)
    (first : @CompactSpace Z fine) (second : @CompactSpace Z coarse)
    (left : @T2Space Z fine) (right : @T2Space Z coarse) : fine = coarse :=
  ordered.elim (fun le => p104_l14 le first right) (fun le => (p104_l14 le second left).symm)
abbrev ComparableCompactHausdorffTopologiesEqual := @theorem_5_4_10
def p104_l21 (t : TopologicalSpace Z) := @CompactSpace Z t ∧
  ∀ finer ≤ t, @CompactSpace Z finer → finer = t
abbrev MaximalCompact := @p104_l21
def p104_l22 (t : TopologicalSpace Z) := @T2Space Z t ∧ ∀ weaker ≥ t, @T2Space Z weaker → weaker = t
abbrev MinimalHausdorff := @p104_l22
theorem example_5_4_4_b (t : TopologicalSpace Z) (compact : @CompactSpace Z t)
    (separated : @T2Space Z t) : MaximalCompact t ∧ MinimalHausdorff t :=
  ⟨⟨compact,fun _ ordered other => p104_l14 ordered other separated⟩,
    ⟨separated,fun _ ordered other => (p104_l14 ordered compact other).symm⟩⟩
abbrev CompactHausdorffOrderExtrema := @example_5_4_4_b
theorem p104_l24_forward (t : TopologicalSpace Z) (compact : @CompactSpace Z t)
    (target : @CompactSetsClosed Z t) : MaximalCompact t :=
  ⟨compact,fun _ ordered other => p104_l25_order ordered other target⟩
abbrev CompactKCMaximal := @p104_l24_forward

theorem problem_5_4_6 [CompactSpace X] (g : C(X,ℝ)) (positive : ∀ x, 0 < g x) :
    ∃ ε > 0, ∀ x, ε < g x := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨1,zero_lt_one,fun x => isEmptyElim x⟩
  | inr points =>
    obtain ⟨x,_,least⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
    exact ⟨g x / 2,half_pos (positive x),fun y =>
      (half_lt_self (positive x)).trans_le (least (mem_univ y))⟩
abbrev UniformPositiveLowerBound := @problem_5_4_6
theorem problem_5_4_7 [CompactSpace X] [PreconnectedSpace X] (g : C(X,ℝ)) :
    ∃ a b : ℝ, range g = Icc a b := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨1,0,by rw [Set.range_eq_empty_iff.mpr empty]; simp⟩
  | inr points => exact ⟨_,_,eq_Icc_of_connected_compact
      ⟨range_nonempty _,isPreconnected_range g.continuous⟩ (isCompact_range g.continuous)⟩
abbrev CompactConnectedRealImageInterval := @problem_5_4_7
-- `K.Nonempty` added because of Errata Wilansky-025.
theorem problem_5_4_107_corrected (compact : IsCompact K) (points : K.Nonempty)
    {g : X → ℝ} (lower : LowerSemicontinuousOn g K) : ∃ x ∈ K, IsMinOn g K x :=
  lower.exists_isMinOn points compact
abbrev LowerSemicontinuousCompactMinimum := @problem_5_4_107_corrected
theorem problem_5_4_107_counterexample : IsCompact (∅ : Set ℝ) ∧
    LowerSemicontinuous (fun _ : ℝ => (0:ℝ)) ∧
    ¬ ∃ x ∈ (∅ : Set ℝ), IsMinOn (fun _ => (0:ℝ)) ∅ x :=
  ⟨isCompact_empty,continuous_const.lowerSemicontinuous,by simp⟩
abbrev EmptyCompactHasNoMinimizer := problem_5_4_107_counterexample
theorem problem_5_4_108 {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] [CompactSpace M]
    {g : M → N} (regular : Continuous g) : UniformContinuous g :=
  CompactSpace.uniformContinuous_of_continuous regular
abbrev CompactSemimetricUniformContinuity := @problem_5_4_108
theorem problem_5_4_109 [T2Space X] (compact : IsCountablyCompact K) : IsSeqClosed K := by
  intro u x inside limit
  obtain ⟨y,belongs,cluster⟩ := compact.seq_clusterPt u (Eventually.of_forall inside)
  by_contra missing
  have different : y ≠ x := fun equal => missing (equal ▸ belongs)
  exact cluster.neBot.ne ((disjoint_nhds_nhds.mpr different).mono_right limit).eq_bot
abbrev CountablyCompactSequentiallyClosed := @problem_5_4_109

theorem p107_l20 [T2Space X] {u : ℕ → X} {x : X} (inside : ∀ n, u n ∈ K)
    (limit : Tendsto u atTop (𝓝 x)) (outside : x ∉ K) :
    IsClosed ((Subtype.val : K → X) ⁻¹' range u) ∧ IsDiscrete (range u) ∧ (range u).Infinite := by
  classical
  have missing : x ∉ range u := by rintro ⟨n,rfl⟩; exact outside (inside n)
  refine ⟨?_,?_,fun finite => missing (finite.isClosed.mem_of_tendsto limit
    (Eventually.of_forall fun n => mem_range_self n))⟩
  · have remove : (Subtype.val : K → X) ⁻¹' insert x (range u) = Subtype.val ⁻¹' range u := by
      ext y
      exact ⟨fun member => member.resolve_left (fun same => outside (same ▸ y.property)),Or.inr⟩
    rw [← remove]
    exact (problem_5_4_1 limit).isClosed.preimage continuous_subtype_val
  · apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hit
    have different : x ≠ y := fun same => missing (same.symm ▸ hit)
    let v := fun n => if u n = y then x else u n
    have converges : Tendsto v atTop (𝓝 x) := by
      apply limit.congr'
      filter_upwards [limit.eventually (eventually_mem_set.mpr
        (isOpen_compl_singleton.mem_nhds (show x ∈ ({y}ᶜ : Set X) from different)))] with n away
      exact (if_neg away).symm
    have avoids : y ∉ insert x (range v) := by
      rintro (same | ⟨n,equal⟩)
      · exact different same.symm
      · by_cases same : u n = y <;> simp [v,same,different] at equal
    refine ⟨_,(problem_5_4_1 converges).isClosed.isOpen_compl,
      Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨avoids,hit⟩)⟩
    rintro _ ⟨absent,n,rfl⟩
    by_contra distinct
    exact absent (.inr ⟨n,if_neg distinct⟩)
abbrev EscapingConvergentSequenceClosedDiscreteInSubspace := @p107_l20

theorem problem_5_4_110_a [CountablyCompactSpace X] [T2Space Y] [FirstCountableTopology Y]
    (regular : Continuous f) : IsClosedMap f :=
  fun _ closed => (problem_5_4_109 (closed.isCountablyCompact.image regular)).isClosed
abbrev CountablyCompactClosedMap := @problem_5_4_110_a
theorem problem_5_4_110_b [CountablyCompactSpace X] [T2Space Y] [FirstCountableTopology Y]
    (regular : Continuous f) (oneToOne : Function.Injective f) : IsEmbedding f :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap regular oneToOne
    (problem_5_4_110_a regular)).isEmbedding
abbrev CountablyCompactInjectionEmbeds := @problem_5_4_110_b
theorem problem_5_4_110_c (weaker : fine ≤ coarse) (compact : @CountablyCompactSpace Z fine)
    (separated : @T2Space Z coarse) (localBases : @FirstCountableTopology Z coarse) :
    fine = coarse := by
  obtain ⟨⟨inducedEq⟩,_⟩ := @problem_5_4_110_b Z Z fine coarse id compact separated localBases
    (continuous_id_of_le weaker) Function.injective_id
  exact inducedEq.trans (@induced_id Z coarse)
abbrev CountablyCompactComparableTopologies := @problem_5_4_110_c
theorem problem_5_4_111 : (∀ x ∈ Ico (0:ℝ) 1, IsCompact (Icc 0 x)) ∧
    (1:ℝ) ∉ Ico (0:ℝ) 1 ∧ ¬ IsCompact (Ico (0:ℝ) 1) :=
  ⟨fun _ _ => isCompact_Icc,by simp,fun compact => zero_lt_one.not_ge (isCompact_Ico_iff.mp compact)⟩
abbrev CompactPrefixesDoNotCoverMissingEndpoint := problem_5_4_111
theorem problem_5_4_112 {M : Type*} [PseudoMetricSpace M] {S G : Set M}
    (compact : IsCompact S) (opened : IsOpen G) (inside : S ⊆ G) :
    ∃ ε > 0, (⋃ x ∈ S, Metric.ball x ε) ⊆ G := by
  simpa only [Metric.thickening_eq_biUnion_ball] using compact.exists_thickening_subset_open opened inside
abbrev CompactTubeInsideOpenSet := @problem_5_4_112
theorem problem_5_4_113_a [RegularSpace X] {G : Set X} (compact : IsCompact K)
    (opened : IsOpen G) (inside : K ⊆ G) : (∃ F ∈ 𝓝ˢ K, IsClosed F ∧ F ⊆ G) ∧ closure K ⊆ G :=
  ⟨theorem_5_4_6_b compact (opened.mem_nhdsSet.mpr inside),compact.closure_subset_of_isOpen opened inside⟩
abbrev RegularCompactClosureInsideOpen := @problem_5_4_113_a
theorem problem_5_4_113_b [RegularSpace X] (compact : IsCompact K) (opened : IsOpen K) :
    IsClosed K := closure_subset_iff_isClosed.mp (compact.closure_subset_of_isOpen opened Subset.rfl)
abbrev CompactOpenIsClosedInRegularSpace := @problem_5_4_113_b
theorem problem_5_4_113_c [RegularSpace X] (compact : IsCompact K) :
    nhdsKer K = closure K := compact.closure_eq_nhdsKer.symm
abbrev CompactKernelEqualsClosure := @problem_5_4_113_c
theorem problem_5_4_115_a (kc : CompactSetsClosed X) {L : Set X}
    (first : IsCompact K) (second : IsCompact L) : IsCompact (K ∩ L) :=
  first.inter_right (kc L second)
abbrev CompactIntersectionsInKC := @problem_5_4_115_a
theorem problem_5_4_116 [HereditarilyLindelofSpace X] [T2Space X] (compact : IsCompact K) :
    IsGδ K := separatedComplementGDelta (HereditarilyLindelofSpace.isLindelof _)
      fun _ outside => theorem_5_4_6_a compact outside
abbrev HereditarilyLindelofHausdorffCompactGDelta := @problem_5_4_116

end Wilansky.TopologyForAnalysis.Chapter05
