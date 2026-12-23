import OSearcoid.MetricSpaces.Chapter12.Criteria
import OSearcoid.MetricSpaces.Chapter08.Maps
import OSearcoid.MetricSpaces.Chapter08.Products
import OSearcoid.MetricSpaces.Chapter10.Subsets
import Mathlib.Topology.Separation.CompletelyRegular

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Function Metric Bornology Topology Chapter02 Chapter04 Chapter06 Chapter07
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p224_l05 {T : Type*} {first second : MetricSpace T}
    (same : TopologicallyEquivalent first second) :
    @CompactSpace T (underlyingTopology first) ↔ @CompactSpace T (underlyingTopology second) :=
  p071_l24 same (@CompactSpace T)
abbrev CompactnessDependsOnlyOnTheOpenSets := @p224_l05

theorem example_12_1_4_interval (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc
abbrev ClosedBoundedRealIntervalsAreCompact := example_12_1_4_interval

theorem example_12_1_4_rays (a b : ℝ) : ¬ IsCompact (Ici a) ∧ ¬ IsCompact (Iic b) := by
  constructor
  · intro compact
    obtain ⟨M, bound⟩ := compact.bddAbove
    exact not_le.mpr (lt_max_of_lt_right (lt_add_one M))
      (bound (mem_Ici.mpr (le_max_left a (M + 1))))
  intro compact
  obtain ⟨m, bound⟩ := compact.bddBelow
  exact not_le.mpr (min_lt_of_right_lt (sub_one_lt m))
    (bound (mem_Iic.mpr (min_le_left b (m - 1))))
abbrev NeitherClosedRealHalfLineIsCompact := example_12_1_4_rays

theorem example_12_1_4_disc (z : ℂ) (r : ℝ) : IsCompact (closedBall z r) :=
  isCompact_closedBall _ _
abbrev ComplexClosedDiscsAreCompact := example_12_1_4_disc

theorem example_12_1_4_cantor : IsCompact cantorSet := isCompact_cantorSet
abbrev CantorSubsetOfTheLineIsCompact := example_12_1_4_cantor

theorem example_12_1_4_line : CompleteSpace ℝ ∧ ¬ CompactSpace ℝ :=
  ⟨inferInstance, fun compact => (example_12_1_4_rays 0 0).1 isClosed_Ici.isCompact⟩
abbrev RealCompletenessDoesNotImplyCompactness := example_12_1_4_line

theorem example_12_1_4_reciprocals : TotallyBounded reciprocals ∧ ¬ IsCompact reciprocals :=
  ⟨example_6_1_7.isCompact_insert_range.totallyBounded.subset (subset_insert _ _),
    fun compact => Chapter10.example_10_2_3_inverse.2 compact.isComplete⟩
abbrev PositiveReciprocalsAreTotallyBoundedButNotCompact := example_12_1_4_reciprocals

theorem p224_l23 [Nonempty X] (total : TotallyBounded (univ : Set X)) : Nonempty (X ↪ ℝ) := by
  obtain ⟨S, _, f, bijective, _⟩ := Chapter09.theorem_9_3_1.mp total
  exact ⟨(Equiv.ofBijective f bijective).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩⟩
abbrev TotallyBoundedCarriersEmbedInTheRealLineAsSets := @p224_l23

theorem question_12_1_5 [CompactSpace Y] (embedding : X → Y) (copy : Isometry embedding) :
    TotallyBounded (univ : Set X) :=
  (totallyBounded_image_iff copy.isUniformInducing).mp
    (isCompact_univ.totallyBounded.subset (subset_univ _))
abbrev ACompactMetricSuperspaceRequiresTotalBoundedness := @question_12_1_5

theorem question_12_1_5_large [Nonempty X] [CompactSpace Y] (large : ¬ Nonempty (X ↪ ℝ)) :
    ¬ ∃ embedding : X → Y, Isometry embedding := by
  rintro ⟨embedding, copy⟩
  exact large (p224_l23 (question_12_1_5 embedding copy))
abbrev LargerThanContinuumRulesOutMetricCompactification := @question_12_1_5_large

theorem question_12_1_5_line [CompactSpace Y] : ¬ ∃ embedding : ℝ → Y, Isometry embedding := by
  rintro ⟨embedding, copy⟩
  exact example_12_1_4_line.2 (theorem_12_1_3_vii.mpr
    ⟨inferInstance, question_12_1_5 embedding copy⟩)
abbrev EvenTheUsualLineHasNoIsometricCompactification := @question_12_1_5_line

theorem p224_l36 (X : Type*) [MetricSpace X] :
    CompactSpace (StoneCech X) ∧ IsDenseEmbedding (stoneCechUnit : X → StoneCech X) :=
  ⟨inferInstance, isDenseEmbedding_stoneCechUnit⟩
abbrev DroppingMetrizabilityAllowsTopologicalCompactification := p224_l36

theorem definition_12_2_1 (S : Set X) : IsCompact S ↔ CompactSpace S :=
  isCompact_iff_compactSpace
abbrev SubsetCompactnessEqualsIntrinsicCompactness := @definition_12_2_1

theorem p224_l32 {f : X → Y} (copy : Isometry f) (S : Set X) :
    IsCompact (f '' S) ↔ IsCompact S :=
  copy.isEmbedding.isCompact_iff.symm
abbrev IsometricCopiesPreserveAndReflectCompactSubsets := @p224_l32

theorem theorem_12_2_3 [CompactSpace X] (S : Set X) : IsCompact S ↔ IsClosed S :=
  ⟨IsCompact.isClosed, IsClosed.isCompact⟩
abbrev ClosedSubsetsExactlyCompactInCompactSpaces := @theorem_12_2_3

theorem theorem_12_3_1 [CompactSpace X] {f : X → Y} (continuous : Continuous f) :
    UniformContinuous f ∧ IsCompact (range f) :=
  ⟨CompactSpace.uniformContinuous_of_continuous continuous, isCompact_range continuous⟩
abbrev CompactDomainGivesUniformContinuityAndCompactRange := @theorem_12_3_1

theorem p226_l24 [CompactSpace X] {f : X → Y} (continuous : Continuous f) :
    IsBounded (range f) := (theorem_12_3_1 continuous).2.isBounded
abbrev ContinuousMapsOnCompactDomainsAreAutomaticallyBounded := @p226_l24

theorem p226_l28 {f : unitInterval → ℝ} (continuous : Continuous f) :
    (∃ a, ∀ b, f a ≤ f b) ∧ ∃ a, ∀ b, f b ≤ f a :=
  (theorem_12_1_3_x.mp inferInstance f continuous).2
abbrev ExtremeValuesOnTheUnitInterval := @p226_l28

theorem theorem_12_3_2 [CompactSpace X] {f : X → Y}
    (injective : Injective f) (continuous : Continuous f) :
    UniformContinuous (Equiv.ofInjective f injective).symm := by
  letI : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range continuous)
  apply CompactSpace.uniformContinuous_of_continuous
  apply continuous_iff_isClosed.mpr
  intro S closed
  rw [Chapter08.p302_l37]
  exact (closed.isCompact.image continuous).isClosed.preimage continuous_subtype_val
abbrev CompactInjectionHasUniformlyContinuousInverseOnTheRange := @theorem_12_3_2

theorem p226_l32 {f : unitInterval → ℝ} (injective : Injective f) (continuous : Continuous f) :
    Continuous (Equiv.ofInjective f injective).symm :=
  (theorem_12_3_2 injective continuous).continuous
abbrev ContinuousUnitIntervalInjectionHasContinuousInverse := @p226_l32

variable {family : Set (Set X)}

theorem theorem_12_4_1_i (inhabited : family.Nonempty)
    (compact : ∀ S ∈ family, IsCompact S) : IsCompact (⋂₀ family) := by
  obtain ⟨S, member⟩ := inhabited
  exact (compact S member).of_isClosed_subset
    (isClosed_sInter fun U chosen => (compact U chosen).isClosed) (sInter_subset_of_mem member)
abbrev NonemptyIntersectionsOfCompactSetsAreCompact := @theorem_12_4_1_i

theorem theorem_12_4_1_ii (finite : family.Finite)
    (compact : ∀ S ∈ family, IsCompact S) : IsCompact (⋃₀ family) :=
  finite.isCompact_sUnion compact
abbrev FiniteUnionsOfCompactSetsAreCompact := @theorem_12_4_1_ii

theorem example_12_4_2_finite {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    IsCompact (⋃ i, Icc (a i) (b i)) := isCompact_iUnion fun _ => isCompact_Icc
abbrev FiniteUnionsOfClosedRealIntervalsAreCompact := @example_12_4_2_finite

theorem example_12_4_2_countable :
    (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) = univ ∧
      ¬ IsCompact (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) := by
  have cover : (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  rw [cover, isCompact_univ_iff]
  exact ⟨rfl, example_12_1_4_line.2⟩
abbrev IntegerUnitIntervalsGiveANoncompactCountableUnion := example_12_4_2_countable

theorem theorem_12_4_3 (inhabited : family.Nonempty)
    (compact : ∀ S ∈ family, IsCompact S) (property : FiniteIntersectionProperty family) :
    (⋂₀ family).Nonempty := by
  obtain ⟨S, member⟩ := inhabited
  apply Nonempty.mono (inter_subset_right (s := S))
  apply (compact S member).nonempty_inter_sInter (fun U selected => (compact U selected).isClosed)
  intro selected sub finite
  rw [← sInter_insert]
  exact property _ (insert_subset member sub) (finite.insert _) (insert_nonempty _ _)
abbrev FiniteIntersectionsSufficeForCompactFamilies := @theorem_12_4_3

theorem theorem_12_4_3_nest (nest : Nest family) (compact : ∀ S ∈ family, IsCompact S) :
    (⋂₀ family).Nonempty :=
  theorem_12_4_3 nest.existsMember compact (p223_l08 nest)
abbrev ACompactNestHasACommonPoint := @theorem_12_4_3_nest

private theorem compatibleTopology {T : Type*} [topology : TopologicalSpace T]
    (metric : MetricSpace T) (sameOpens : MetricTopology metric = {U | IsOpen U}) :
    underlyingTopology metric = topology :=
  TopologicalSpace.ext (by ext U; exact Set.ext_iff.mp sameOpens U)

theorem lemma_12_5_1 [CompactSpace X] [CompactSpace Y] (metric : MetricSpace (X × Y))
    (product : MetricTopology metric = {U | IsOpen U}) :
    @CompactSpace (X × Y) (underlyingTopology metric) := by
  rw [compatibleTopology metric product]
  infer_instance
abbrev BinaryCompactProductForAnyCompatibleMetric := @lemma_12_5_1

variable {ι : Type*} [Fintype ι] [Nonempty ι] {spaces : ι → Type*} [∀ i, MetricSpace (spaces i)]

theorem p228_l05 [∀ i, CompactSpace (spaces i)] {d : (∀ i, spaces i) → (∀ i, spaces i) → ℝ}
    (conserving : Chapter01.definition_1_6_2 d) :
    @CompactSpace (∀ i, spaces i) (underlyingTopology conserving.1.toSpace) := by
  rw [compatibleTopology conserving.1.toSpace (Chapter08.canonicalProduct (theorem_4_5_1 conserving))]
  infer_instance
abbrev ConservingFiniteProductsOfCompactSpacesAreCompact := @p228_l05

theorem theorem_12_5_2 [∀ i, Nonempty (spaces i)] {metric : MetricSpace (∀ i, spaces i)}
    (product : definition_4_5_2_metric metric) :
    @CompactSpace (∀ i, spaces i) (underlyingTopology metric) ↔ ∀ i, CompactSpace (spaces i) := by
  rw [compatibleTopology metric (Chapter08.canonicalProduct product)]
  constructor
  · intro compact i
    have projection : Continuous (fun point : ∀ j, spaces j => point i) := continuous_apply i
    have onto : Surjective (fun point : ∀ j, spaces j => point i) := surjective_eval i
    have image := isCompact_range projection
    rw [onto.range_eq] at image
    exact isCompact_univ_iff.mp image
  intro compact
  exact inferInstance
abbrev InhabitedFiniteProductCompactExactlyWhenAllFactorsAreCompact := @theorem_12_5_2

end OSearcoid.MetricSpaces.Chapter12
