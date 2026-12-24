import OSearcoid.MetricSpaces.Chapter13.Comparison
import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter07.ProperProducts

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Function Chapter04 Chapter06 Chapter07 Chapter09
variable {X Y Z : Type*} {d e m : MetricSpace X}

def uniformBetween (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :=
  letI := source
  letI := target
  UniformContinuous f

theorem uniformRadii (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :
    uniformBetween source target f ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y⦄, source.dist x y < δ → target.dist (f x) (f y) < ε := by
  letI := source
  letI := target
  exact Metric.uniformContinuous_iff

theorem uniformCompose {source : MetricSpace X} {middle : MetricSpace Y} {target : MetricSpace Z}
    {f : X → Y} {g : Y → Z} (outer : uniformBetween middle target g)
    (inner : uniformBetween source middle f) : uniformBetween source target (g ∘ f) :=
  UniformContinuous.comp outer inner

def definition_13_2_1_stronger (d e : MetricSpace X) := uniformBetween d e id
abbrev UniformlyStronger {X : Type*} := @definition_13_2_1_stronger X

def definition_13_2_1_weaker (d e : MetricSpace X) := UniformlyStronger e d
abbrev UniformlyWeaker {X : Type*} := @definition_13_2_1_weaker X

def definition_13_2_1 (d e : MetricSpace X) := UniformlyStronger d e ∧ UniformlyStronger e d
abbrev UniformlyEquivalent {X : Type*} := @definition_13_2_1 X

-- Keep the two metric instances separate until we specialize the map to the identity.
private theorem continuousOfUniform {source : MetricSpace X} {target : MetricSpace Y} {f : X → Y}
    (uniform : uniformBetween source target f) : continuousBetween source target f :=
  UniformContinuous.continuous uniform

theorem theorem_13_2_2_i (stronger : UniformlyStronger d e) : TopologicallyStronger d e :=
  theorem_13_1_1_iv.mpr (continuousOfUniform (f := id) stronger)
abbrev UniformComparisonImpliesTopologicalComparison := @theorem_13_2_2_i

theorem theorem_13_2_2_ii (same : UniformlyEquivalent d e) : TopologicallyEquivalent d e :=
  definition_13_1_2_equivalent.mpr ⟨theorem_13_2_2_i same.1, theorem_13_2_2_i same.2⟩
abbrev UniformEquivalenceImpliesTopologicalEquivalence := @theorem_13_2_2_ii

theorem theorem_13_2_3 (X : Type*) : Equivalence (@UniformlyEquivalent X) :=
  ⟨fun _ => ⟨uniformContinuous_id, uniformContinuous_id⟩, fun same => same.symm,
    fun first second => ⟨uniformCompose (f := id) (g := id) second.1 first.1,
      uniformCompose (f := id) (g := id) first.2 second.2⟩⟩
abbrev UniformEquivalenceIsAnEquivalenceRelation := theorem_13_2_3

private theorem mapCauchy {source : MetricSpace X} {target : MetricSpace Y} {f : X → Y}
    (uniform : uniformBetween source target f) {sequence : ℕ → X}
    (cauchy : cauchyFor source sequence) : cauchyFor target (f ∘ sequence) :=
  UniformContinuous.comp_cauchySeq uniform cauchy

theorem question_13_2_7_cauchy (same : UniformlyEquivalent d e) (x : ℕ → X) :
    cauchyFor d x ↔ cauchyFor e x :=
  ⟨mapCauchy (f := id) (sequence := x) same.1, mapCauchy (f := id) (sequence := x) same.2⟩
abbrev UniformEquivalencePreservesCauchySequences := @question_13_2_7_cauchy

private theorem mapTotallyBounded {source : MetricSpace X} {target : MetricSpace Y} {f : X → Y}
    (uniform : uniformBetween source target f) {S : Set X}
    (total : totalFor source S) : totalFor target (f '' S) :=
  TotallyBounded.image total uniform

private theorem transferTotal (stronger : UniformlyStronger d e) (S : Set X)
    (total : totalFor d S) : totalFor e S := by
  have image : totalFor e (id '' S) := mapTotallyBounded (f := id) stronger total
  rwa [image_id] at image

theorem question_13_2_7_total (same : UniformlyEquivalent d e) (S : Set X) :
    totalFor d S ↔ totalFor e S := ⟨transferTotal same.1 S, transferTotal same.2 S⟩
abbrev UniformEquivalencePreservesTotalBoundedness := @question_13_2_7_total

def completeSubset (d : MetricSpace X) (S : Set X) :=
  letI := d
  IsComplete S

def restrictedMetric (space : MetricSpace X) (S : Set X) : MetricSpace S :=
  MetricSpace.induced Subtype.val Subtype.val_injective space

theorem completeSpacesAgree (same : UniformlyEquivalent d e) : completeFor d ↔ completeFor e := by
  have criterion (space : MetricSpace X) : completeFor space ↔
      ∀ x, cauchyFor space x → ∃ z, convergesFor space x z := by
    letI := space
    exact Chapter10.theorem_10_2_1_iii X
  simp only [criterion, question_13_2_7_cauchy same,
    corollary_13_1_3_v.mp (theorem_13_2_2_ii same)]

theorem question_13_2_7_complete (same : UniformlyEquivalent d e) (S : Set X) :
    completeSubset d S ↔ completeSubset e S := by
  have restrict {first second : MetricSpace X} (stronger : UniformlyStronger first second) :
      UniformlyStronger (restrictedMetric first S) (restrictedMetric second S) := by
    apply (uniformRadii _ _ id).mpr
    intro ε positive
    obtain ⟨δ, above, control⟩ := (uniformRadii first second id).mp stronger ε positive
    exact ⟨δ, above, fun x y near => @control x.val y.val near⟩
  have criterion (space : MetricSpace X) :
      completeSubset space S ↔ completeFor (restrictedMetric space S) := by
    letI := space
    exact Chapter10.definition_10_3_1 S
  rw [criterion, criterion]
  exact completeSpacesAgree ⟨restrict same.1, restrict same.2⟩
abbrev UniformEquivalencePreservesCompleteSubsets := @question_13_2_7_complete

theorem question_13_2_7_domain (same : UniformlyEquivalent d e) (target : MetricSpace Y)
    (f : X → Y) : uniformBetween d target f ↔ uniformBetween e target f :=
  ⟨fun regular => uniformCompose (f := id) (g := f) regular same.2,
    fun regular => uniformCompose (f := id) (g := f) regular same.1⟩
abbrev UniformEquivalencePreservesUniformContinuityOutOfTheSpace := @question_13_2_7_domain

theorem question_13_2_7_codomain (same : UniformlyEquivalent d e) (source : MetricSpace Y)
    (f : Y → X) : uniformBetween source d f ↔ uniformBetween source e f :=
  ⟨fun regular => uniformCompose (f := f) (g := id) same.1 regular,
    fun regular => uniformCompose (f := f) (g := id) same.2 regular⟩
abbrev UniformEquivalencePreservesUniformContinuityIntoTheSpace := @question_13_2_7_codomain

def lipschitzBetween (source : MetricSpace X) (target : MetricSpace Y) (f : X → Y) :=
  @hasConstant X Y source target f

theorem lipschitzCompose {source : MetricSpace X} {middle : MetricSpace Y} {target : MetricSpace Z}
    {f : X → Y} {g : Y → Z} (outer : lipschitzBetween middle target g)
    (inner : lipschitzBetween source middle f) : lipschitzBetween source target (g ∘ f) := by
  obtain ⟨k, positive, first⟩ := inner
  obtain ⟨l, above, second⟩ := outer
  refine ⟨l*k, mul_pos above positive, fun x y => ?_⟩
  exact (second (f x) (f y)).trans ((mul_le_mul_of_nonneg_left (first x y) above.le).trans_eq
    (mul_assoc l k _).symm)

def definition_13_3_1_stronger (d e : MetricSpace X) := lipschitzBetween d e id
abbrev LipschitzStronger {X : Type*} := @definition_13_3_1_stronger X

def definition_13_3_1_weaker (d e : MetricSpace X) := LipschitzStronger e d
abbrev LipschitzWeaker {X : Type*} := @definition_13_3_1_weaker X

def definition_13_3_1 (d e : MetricSpace X) := LipschitzStronger d e ∧ LipschitzStronger e d
abbrev LipschitzEquivalent {X : Type*} := @definition_13_3_1 X

theorem theorem_13_3_2_i (stronger : LipschitzStronger d e) : UniformlyStronger d e := by
  obtain ⟨k, positive, estimate⟩ := stronger
  apply (uniformRadii d e id).mpr
  intro ε above
  refine ⟨ε/k, div_pos above positive, fun x y near => (estimate x y).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ positive).mp near
abbrev LipschitzComparisonImpliesUniformComparison := @theorem_13_3_2_i

theorem theorem_13_3_2_ii (same : LipschitzEquivalent d e) : UniformlyEquivalent d e :=
  ⟨theorem_13_3_2_i same.1, theorem_13_3_2_i same.2⟩
abbrev LipschitzEquivalenceImpliesUniformEquivalence := @theorem_13_3_2_ii

theorem strongerTrans (first : LipschitzStronger d e) (second : LipschitzStronger e m) :
    LipschitzStronger d m := lipschitzCompose (f := id) (g := id) second first

theorem unitComparison (estimate : ∀ x y, e.dist x y ≤ d.dist x y) :
    LipschitzStronger d e :=
  ⟨1, zero_lt_one, fun x y => (estimate x y).trans_eq (one_mul _).symm⟩

theorem theorem_13_3_3 (X : Type*) : Equivalence (@LipschitzEquivalent X) :=
  ⟨fun _ => ⟨unitComparison (fun _ _ => le_rfl), unitComparison (fun _ _ => le_rfl)⟩,
    fun same => same.symm, fun first second =>
      ⟨strongerTrans first.1 second.1, strongerTrans second.2 first.2⟩⟩
abbrev LipschitzEquivalenceIsAnEquivalenceRelation := theorem_13_3_3

theorem theorem_13_3_6 (stronger : LipschitzStronger d e) {S : Set X}
    (bounded : boundedFor d S) : boundedFor e S := by
  obtain ⟨k, positive, estimate⟩ := stronger
  obtain ⟨C, bound⟩ := (boundedForPairs d S).mp bounded
  exact (boundedForPairs e S).mpr ⟨k*C, fun x hx y hy =>
    (estimate x y).trans (mul_le_mul_of_nonneg_left (bound x hx y hy) positive.le)⟩
abbrev LipschitzDominationTransfersBoundedness := @theorem_13_3_6

theorem p253_l11 (same : LipschitzEquivalent d e) (S : Set X) :
    boundedFor d S ↔ boundedFor e S := ⟨theorem_13_3_6 same.1, theorem_13_3_6 same.2⟩
abbrev LipschitzEquivalencePreservesBoundedSubsets := @p253_l11

theorem p253_l12 (same : LipschitzEquivalent d e) : nearestFor d ↔ nearestFor e := by
  have criterion (space : MetricSpace X) : nearestFor space ↔ completeFor space ∧
      ∀ S, boundedFor space S → totalFor space S := by
    letI := space
    exact theorem_7_11_1_v
  have uniform := theorem_13_3_2_ii same
  simp only [criterion, completeSpacesAgree uniform, p253_l11 same, question_13_2_7_total uniform]
abbrev LipschitzEquivalencePreservesUniversalNearestPoints := @p253_l12

theorem summary_13_3_7_nearest (same : LipschitzEquivalent d e) (S : Set X) :
    nearestFor (restrictedMetric d S) ↔ nearestFor (restrictedMetric e S) := by
  have restrict {first second : MetricSpace X} (comparison : LipschitzStronger first second) :
      LipschitzStronger (restrictedMetric first S) (restrictedMetric second S) := by
    obtain ⟨k, positive, estimate⟩ := comparison
    exact ⟨k, positive, fun x y => estimate x.val y.val⟩
  exact p253_l12 ⟨restrict same.1, restrict same.2⟩
abbrev LipschitzEquivalentMetricsHaveTheSameProperSubspaces := @summary_13_3_7_nearest

theorem summary_13_3_7_domain (same : LipschitzEquivalent d e) (target : MetricSpace Y)
    (f : X → Y) : lipschitzBetween d target f ↔ lipschitzBetween e target f :=
  ⟨fun regular => lipschitzCompose (f := id) regular same.2,
    fun regular => lipschitzCompose (f := id) regular same.1⟩
abbrev LipschitzEquivalencePreservesOutgoingLipschitzFunctions := @summary_13_3_7_domain

theorem summary_13_3_7_codomain (same : LipschitzEquivalent d e) (source : MetricSpace Y)
    (f : Y → X) : lipschitzBetween source d f ↔ lipschitzBetween source e f :=
  ⟨fun regular => lipschitzCompose (g := id) same.1 regular,
    fun regular => lipschitzCompose (g := id) same.2 regular⟩
abbrev LipschitzEquivalencePreservesIncomingLipschitzFunctions := @summary_13_3_7_codomain

end OSearcoid.MetricSpaces.Chapter13
