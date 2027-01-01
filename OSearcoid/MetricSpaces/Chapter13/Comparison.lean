import OSearcoid.MetricSpaces.Chapter06.Convergence
import OSearcoid.MetricSpaces.Chapter12.LocalCompactness

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Function Chapter04 Chapter06
universe u v
variable {X : Type u} {Y : Type v} {d e : MetricSpace X}

def continuousBetween (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :=
  @Continuous X Y (underlyingTopology source) (underlyingTopology target) f

theorem continuityRadii (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :
    continuousBetween source target f ↔
    ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, source.dist y x < δ → target.dist (f y) (f x) < ε := by
  letI := source
  letI := target
  exact Metric.continuous_iff

def definition_13_1_2_stronger (d e : MetricSpace X) := MetricTopology e ⊆ MetricTopology d
abbrev TopologicallyStronger {X : Type*} := @definition_13_1_2_stronger X

def definition_13_1_2_weaker (d e : MetricSpace X) := TopologicallyStronger e d
abbrev TopologicallyWeaker {X : Type*} := @definition_13_1_2_weaker X

theorem definition_13_1_2_equivalent :
    TopologicallyEquivalent d e ↔ TopologicallyStronger d e ∧ TopologicallyStronger e d :=
  ⟨fun same => ⟨Eq.subset (Eq.symm same), Eq.subset same⟩,
    fun both => Subset.antisymm both.2 both.1⟩
abbrev MutualOpenSetInclusionMeansTopologicalEquivalence := @definition_13_1_2_equivalent

def definition_13_1_2_incomparable (d e : MetricSpace X) :=
  ¬ TopologicallyStronger d e ∧ ¬ TopologicallyStronger e d
abbrev TopologicallyIncomparable {X : Type*} := @definition_13_1_2_incomparable X

theorem theorem_13_1_1_iv :
    TopologicallyStronger d e ↔ continuousBetween d e id := by
  rw [continuousBetween, continuous_def]
  exact ⟨fun stronger U opened => stronger opened, fun test U opened => test U opened⟩
abbrev IdentityContinuityTestsOpenSetInclusion := @theorem_13_1_1_iv

theorem theorem_13_1_1_i : TopologicallyStronger d e ↔
    ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d.dist y x < δ → e.dist y x < ε :=
  theorem_13_1_1_iv.trans (continuityRadii d e id)
abbrev ConcentricBallCriterionForStrongerMetrics := @theorem_13_1_1_i

def closedFamily (d : MetricSpace X) : Set (Set X) :=
  {S | @IsClosed X (underlyingTopology d) S}

theorem theorem_13_1_1_iii : TopologicallyStronger d e ↔ closedFamily e ⊆ closedFamily d := by
  rw [theorem_13_1_1_iv, continuousBetween,
    @continuous_iff_isClosed X X (underlyingTopology d) (underlyingTopology e) id]
  exact ⟨fun test S closed => test S closed, fun stronger S closed => stronger closed⟩
abbrev ClosedSetInclusionTestsMetricComparison := @theorem_13_1_1_iii

private theorem sequentialCriterion (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :
    continuousBetween source target f ↔
    ∀ sequence limit, convergesFor source sequence limit →
      convergesFor target (f ∘ sequence) (f limit) := by
  letI := source
  letI := target
  change Continuous f ↔ _
  rw [continuous_iff_seqContinuous]
  exact ⟨fun test _ _ convergence => test convergence,
    fun test _ _ convergence => test _ _ convergence⟩

theorem theorem_13_1_1_v : TopologicallyStronger d e ↔
    ∀ sequence limit, convergesFor d sequence limit → convergesFor e sequence limit :=
  theorem_13_1_1_iv.trans (sequentialCriterion d e id)
abbrev SequenceLimitsTestMetricComparison := @theorem_13_1_1_v

theorem exercise_13_1 [Nonempty X] [Nonempty Y] {first second : MetricSpace Y} {f : X → Y}
    (domain : TopologicallyStronger e d) (codomain : TopologicallyWeaker second first)
    (regular : continuousBetween d first f) : continuousBetween e second f :=
  continuous_def.mpr fun U opened => domain (continuous_def.mp regular U (codomain opened))
abbrev StrengthenTheDomainAndWeakenTheCodomain := @exercise_13_1

theorem theorem_13_1_1_vi : TopologicallyStronger d e ↔
    ∀ (Z : Type u) (target : MetricSpace Z) (f : X → Z),
      continuousBetween e target f → continuousBetween d target f := by
  constructor
  · intro stronger Z target f regular
    exact continuous_def.mpr fun U opened => stronger (continuous_def.mp regular U opened)
  intro transfer
  exact theorem_13_1_1_iv.mpr (transfer X e id continuous_id)
abbrev OutgoingContinuityTestsMetricComparison := @theorem_13_1_1_vi

theorem theorem_13_1_1_vii : TopologicallyStronger d e ↔
    ∀ (Z : Type u) (source : MetricSpace Z) (f : Z → X),
      continuousBetween source d f → continuousBetween source e f := by
  constructor
  · intro stronger Z source f regular
    exact continuous_def.mpr fun U opened => continuous_def.mp regular U (stronger opened)
  intro transfer
  exact theorem_13_1_1_iv.mpr (transfer X d id (@continuous_id X (underlyingTopology d)))
abbrev IncomingContinuityTestsMetricComparison := @theorem_13_1_1_vii

theorem corollary_13_1_3_ii :
    TopologicallyEquivalent d e ↔ underlyingTopology d = underlyingTopology e := by
  constructor
  · exact fun same => TopologicalSpace.ext (by ext U; exact Set.ext_iff.mp same U)
  intro same
  ext U
  change @IsOpen X (underlyingTopology d) U ↔ @IsOpen X (underlyingTopology e) U
  rw [same]
abbrev EqualOpenFamiliesGiveEqualTopologicalStructures := @corollary_13_1_3_ii

theorem corollary_13_1_3_iii : TopologicallyEquivalent d e ↔ closedFamily d = closedFamily e := by
  rw [definition_13_1_2_equivalent, theorem_13_1_1_iii, theorem_13_1_1_iii]
  exact ⟨fun both => Subset.antisymm both.2 both.1, fun same => ⟨same.symm.subset, same.subset⟩⟩
abbrev EqualityOfClosedFamiliesCharacterizesTopologicalEquivalence := @corollary_13_1_3_iii

theorem corollary_13_1_3_iv : TopologicallyEquivalent d e ↔
    continuousBetween d e id ∧ continuousBetween e d id :=
  definition_13_1_2_equivalent.trans (and_congr theorem_13_1_1_iv theorem_13_1_1_iv)
abbrev TwoContinuousIdentitiesCharacterizeTopologicalEquivalence := @corollary_13_1_3_iv

theorem corollary_13_1_3_v : TopologicallyEquivalent d e ↔
    ∀ sequence limit, convergesFor d sequence limit ↔ convergesFor e sequence limit := by
  rw [definition_13_1_2_equivalent, theorem_13_1_1_v, theorem_13_1_1_v]
  exact ⟨fun both sequence limit => ⟨both.1 sequence limit, both.2 sequence limit⟩,
    fun same => ⟨fun x z => (same x z).mp, fun x z => (same x z).mpr⟩⟩
abbrev EqualSequenceLimitsCharacterizeTopologicalEquivalence := @corollary_13_1_3_v

theorem corollary_13_1_3_vi : TopologicallyEquivalent d e ↔
    ∀ (Z : Type u) (target : MetricSpace Z) (f : X → Z),
      continuousBetween d target f ↔ continuousBetween e target f := by
  rw [definition_13_1_2_equivalent, theorem_13_1_1_vi, theorem_13_1_1_vi]
  exact ⟨fun both Z t f => ⟨both.2 Z t f, both.1 Z t f⟩,
    fun same => ⟨fun Z t f => (same Z t f).mpr, fun Z t f => (same Z t f).mp⟩⟩
abbrev EqualOutgoingContinuousMapsCharacterizeTopologicalEquivalence := @corollary_13_1_3_vi

theorem corollary_13_1_3_vii : TopologicallyEquivalent d e ↔
    ∀ (Z : Type u) (source : MetricSpace Z) (f : Z → X),
      continuousBetween source d f ↔ continuousBetween source e f := by
  rw [definition_13_1_2_equivalent, theorem_13_1_1_vii, theorem_13_1_1_vii]
  exact ⟨fun both Z t f => ⟨both.1 Z t f, both.2 Z t f⟩,
    fun same => ⟨fun Z t f => (same Z t f).mp, fun Z t f => (same Z t f).mpr⟩⟩
abbrev EqualIncomingContinuousMapsCharacterizeTopologicalEquivalence := @corollary_13_1_3_vii

theorem theorem_13_1_4 (X : Type*) : Equivalence (@TopologicallyEquivalent X) :=
  ⟨fun _ => rfl, fun same => Eq.symm same, fun first second => Eq.trans first second⟩
abbrev TopologicalEquivalenceIsAnEquivalenceRelation := theorem_13_1_4

theorem question_13_1_11 (same : TopologicallyEquivalent d e) (S : Set X) :
    @Dense X (underlyingTopology d) S ↔ @Dense X (underlyingTopology e) S :=
  p071_l24 same (fun topology => @Dense X topology S)
abbrev TopologicalEquivalencePreservesDensity := @question_13_1_11

theorem p247_l27_counterexample [MetricSpace X] (S : Set X) :
    IsOpen (∅ : Set X) ∧ ¬ (S ∩ ∅).Nonempty := by simp
abbrev EvenDenseSubsetsMissTheEmptyOpenSet := @p247_l27_counterexample

-- `present` added because of Errata OSearcoid-039.
theorem p247_l27_corrected [MetricSpace X] {S V : Set X} (dense : Dense S)
    (opened : IsOpen V) (present : V.Nonempty) : (S ∩ V).Nonempty := by
  rw [inter_comm]
  exact dense_iff_inter_open.mp dense V opened present
abbrev DenseSubsetsMeetEveryNonemptyOpenSet := @p247_l27_corrected

theorem p247_l22 (same : TopologicallyEquivalent d e) (S : Set X) :
    @IsCompact X (underlyingTopology d) S ↔ @IsCompact X (underlyingTopology e) S :=
  p071_l24 same (fun topology => @IsCompact X topology S)
abbrev TopologicalEquivalencePreservesCompactSubsets := @p247_l22

theorem p247_l23 (same : TopologicallyEquivalent d e) (S : Set X) :
    @IsPreconnected X (underlyingTopology d) S ↔ @IsPreconnected X (underlyingTopology e) S :=
  p071_l24 same (fun topology => @IsPreconnected X topology S)
abbrev TopologicalEquivalencePreservesPreconnectedSubsets := @p247_l23

def locallyCompactIn (topology : TopologicalSpace X) (S : Set X) : Prop :=
  letI := topology
  LocallyCompactSpace S

theorem exercise_13_7 (same : TopologicallyEquivalent d e) (S : Set X) :
    locallyCompactIn (underlyingTopology d) S ↔ locallyCompactIn (underlyingTopology e) S :=
  p071_l24 same (fun topology => locallyCompactIn topology S)
abbrev TopologicalEquivalencePreservesLocalCompactnessOfSubspaces := @exercise_13_7

theorem p307_l48 [MetricSpace X] (S : Set X) [LocallyCompactSpace S] (x : S) :
    ∃ V : Set X, ∃ K : Set S, IsOpen V ∧ IsCompact (Subtype.val '' K : Set X) ∧
      x.val ∈ V ∧ (Subtype.val ⁻¹' V : Set S) ⊆ K := by
  obtain ⟨U, K, opened, compact, member, contained⟩ :=
    (Chapter12.definition_12_7_2 S).mp inferInstance x
  obtain ⟨V, regular, rfl⟩ := isOpen_induced_iff.mp opened
  exact ⟨V, K, regular, compact.image continuous_subtype_val, member, contained⟩
abbrev RelativeCompactNeighborhoodsHaveAmbientOpenTraces := @p307_l48

end OSearcoid.MetricSpaces.Chapter13
