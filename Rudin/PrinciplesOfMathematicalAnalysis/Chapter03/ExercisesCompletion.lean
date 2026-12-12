import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesCompleteSpaces
import Mathlib.Topology.MetricSpace.Completion
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
open UniformSpace
set_option autoImplicit false

def exercise_3_24_sequences (X : Type*) [MetricSpace X] := {u : ℕ → X // definition_3_8 u}
abbrev SpaceOfMetricCauchySequences := @exercise_3_24_sequences

def exercise_3_24_equivalent {X : Type*} [MetricSpace X] (u v : exercise_3_24_sequences X) : Prop :=
  definition_3_1 (fun n => dist (u.val n) (v.val n)) 0
abbrev CauchySequencesEquivalentWhenDistancesVanish := @exercise_3_24_equivalent

theorem helper_completion_sequence_converges {X : Type*} [MetricSpace X] (u : exercise_3_24_sequences X) :
    ∃ p : Completion X,Tendsto (fun n => (u.val n : Completion X)) atTop (𝓝 p) :=
  cauchySeq_tendsto_of_complete (Completion.coe_isometry.uniformContinuous.comp_cauchySeq ((helper_cauchy_iff _).mp u.property))
abbrev CauchySequenceHasLimitInMathlibCompletion := @helper_completion_sequence_converges

noncomputable def helper_completion_sequence_limit {X : Type*} [MetricSpace X] (u : exercise_3_24_sequences X) : Completion X :=
  Classical.choose (helper_completion_sequence_converges u)
noncomputable abbrev LimitOfEmbeddedMetricCauchySequence := @helper_completion_sequence_limit

theorem helper_completion_sequence_tendsto {X : Type*} [MetricSpace X] (u : exercise_3_24_sequences X) :
    Tendsto (fun n => (u.val n : Completion X)) atTop (𝓝 (helper_completion_sequence_limit u)) :=
  Classical.choose_spec (helper_completion_sequence_converges u)
abbrev EmbeddedCauchySequenceTendsToChosenLimit := @helper_completion_sequence_tendsto

theorem helper_completion_distance_tendsto {X : Type*} [MetricSpace X] (u v : exercise_3_24_sequences X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop
      (𝓝 (dist (helper_completion_sequence_limit u) (helper_completion_sequence_limit v))) := by
  simpa only [Completion.dist_eq] using (helper_completion_sequence_tendsto u).dist (helper_completion_sequence_tendsto v)
abbrev LimitOfPairedDistancesEqualsDistanceOfCompletionLimits := @helper_completion_distance_tendsto

theorem helper_completion_equivalent_iff {X : Type*} [MetricSpace X] (u v : exercise_3_24_sequences X) :
    exercise_3_24_equivalent u v ↔ helper_completion_sequence_limit u=helper_completion_sequence_limit v := by
  constructor
  · intro h
    exact dist_eq_zero.mp (tendsto_nhds_unique (helper_completion_distance_tendsto u v) ((helper_limit_iff _ _).mp h))
  · intro h
    apply (helper_limit_iff _ _).mpr
    simpa only [h,dist_self] using helper_completion_distance_tendsto u v
abbrev VanishingDistanceExactlyWhenCompletionLimitsAgree := @helper_completion_equivalent_iff

theorem exercise_3_24a {X : Type*} [MetricSpace X] : Equivalence (@exercise_3_24_equivalent X _) := by
  constructor
  · intro u;exact (helper_completion_equivalent_iff u u).mpr rfl
  · intro u v h;exact (helper_completion_equivalent_iff v u).mpr ((helper_completion_equivalent_iff u v).mp h).symm
  · intro u v w h1 h2
    exact (helper_completion_equivalent_iff u w).mpr (((helper_completion_equivalent_iff u v).mp h1).trans ((helper_completion_equivalent_iff v w).mp h2))
abbrev VanishingCauchyDistanceIsAnEquivalenceRelation := @exercise_3_24a

def exercise_3_24_setoid (X : Type*) [MetricSpace X] : Setoid (exercise_3_24_sequences X) where
  r := exercise_3_24_equivalent
  iseqv := exercise_3_24a
abbrev SetoidOfEquivalentMetricCauchySequences := @exercise_3_24_setoid

@[reducible] def exercise_3_24_space (X : Type*) [MetricSpace X] := Quotient (exercise_3_24_setoid X)
abbrev CompletionAsQuotientOfMetricCauchySequences := @exercise_3_24_space

noncomputable def helper_completion_quotient_map {X : Type*} [MetricSpace X] : exercise_3_24_space X → Completion X :=
  Quotient.lift helper_completion_sequence_limit (fun u v h => (helper_completion_equivalent_iff u v).mp h)
noncomputable abbrev CauchySequenceQuotientMapsToMathlibCompletion := @helper_completion_quotient_map

theorem helper_completion_quotient_injective {X : Type*} [MetricSpace X] :
    Function.Injective (@helper_completion_quotient_map X _) := by
  intro q r
  induction q using Quotient.inductionOn with | h u =>
    induction r using Quotient.inductionOn with | h v =>
      intro h
      exact Quotient.sound ((helper_completion_equivalent_iff u v).mpr h)
abbrev QuotientMapToMathlibCompletionIsInjective := @helper_completion_quotient_injective

theorem helper_completion_quotient_surjective {X : Type*} [MetricSpace X] :
    Function.Surjective (@helper_completion_quotient_map X _) := by
  intro p
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe p)
  choose u hu using hv
  have he : (fun n => (u n : Completion X))=v := funext hu
  have htu : Tendsto (fun n => (u n : Completion X)) atTop (𝓝 p) := he ▸ ht
  have hc : definition_3_8 u := by
    have hc' := Metric.cauchySeq_iff.mp htu.cauchySeq
    simpa only [definition_3_8,Completion.dist_eq] using hc'
  refine ⟨Quotient.mk (exercise_3_24_setoid X) ⟨u,hc⟩,?_⟩
  exact tendsto_nhds_unique (helper_completion_sequence_tendsto ⟨u,hc⟩) htu
abbrev QuotientMapToMathlibCompletionIsSurjective := @helper_completion_quotient_surjective

@[reducible] noncomputable def exercise_3_24_metric (X : Type*) [MetricSpace X] : MetricSpace (exercise_3_24_space X) :=
  MetricSpace.induced helper_completion_quotient_map helper_completion_quotient_injective inferInstance
noncomputable abbrev MetricOnTheCauchySequenceQuotient := @exercise_3_24_metric
attribute [instance] exercise_3_24_metric

noncomputable def helper_completion_quotient_isometry (X : Type*) [MetricSpace X] : exercise_3_24_space X ≃ᵢ Completion X where
  toEquiv := Equiv.ofBijective helper_completion_quotient_map ⟨helper_completion_quotient_injective,helper_completion_quotient_surjective⟩
  isometry_toFun := by intro u v; rfl
noncomputable abbrev CauchySequenceQuotientIsIsometricToMathlibCompletion := @helper_completion_quotient_isometry
theorem exercise_3_24b {X : Type*} [MetricSpace X] (u v : exercise_3_24_sequences X) :
    definition_3_1 (fun n => dist (u.val n) (v.val n))
      (dist (Quotient.mk (exercise_3_24_setoid X) u) (Quotient.mk (exercise_3_24_setoid X) v)) :=
  (helper_limit_iff _ _).mpr (helper_completion_distance_tendsto u v)
abbrev QuotientMetricEqualsLimitOfRepresentativeDistances := @exercise_3_24b

theorem exercise_3_24b_independent {X : Type*} [MetricSpace X]
    (u v u' v' : exercise_3_24_sequences X) (hu : exercise_3_24_equivalent u u')
    (hv : exercise_3_24_equivalent v v') :
    dist (Quotient.mk (exercise_3_24_setoid X) u) (Quotient.mk (exercise_3_24_setoid X) v) =
    dist (Quotient.mk (exercise_3_24_setoid X) u') (Quotient.mk (exercise_3_24_setoid X) v') := by
  have huq : Quotient.mk (exercise_3_24_setoid X) u=Quotient.mk (exercise_3_24_setoid X) u' := Quotient.sound hu
  have hvq : Quotient.mk (exercise_3_24_setoid X) v=Quotient.mk (exercise_3_24_setoid X) v' := Quotient.sound hv
  exact congrArg₂ dist huq hvq
abbrev CompletionDistanceIsIndependentOfCauchyRepresentatives := @exercise_3_24b_independent

theorem exercise_3_24c (X : Type*) [MetricSpace X] : CompleteSpace (exercise_3_24_space X) :=
  (helper_completion_quotient_isometry X).completeSpace
abbrev CauchySequenceQuotientIsComplete := @exercise_3_24c

def exercise_3_24_constant {X : Type*} [MetricSpace X] (p : X) : exercise_3_24_sequences X :=
  ⟨fun _ => p,by intro ε hε;exact ⟨0,fun _ _ _ _ => by simpa only [dist_self] using hε⟩⟩
abbrev ConstantCauchySequenceAtAPoint := @exercise_3_24_constant

def exercise_3_24_embedding {X : Type*} [MetricSpace X] (p : X) : exercise_3_24_space X :=
  Quotient.mk (exercise_3_24_setoid X) (exercise_3_24_constant p)
abbrev CanonicalEmbeddingIntoTheCauchySequenceCompletion := @exercise_3_24_embedding

theorem helper_completion_map_constant {X : Type*} [MetricSpace X] (p : X) :
    helper_completion_quotient_map (exercise_3_24_embedding p)=(p:Completion X) :=
  tendsto_nhds_unique (helper_completion_sequence_tendsto (exercise_3_24_constant p)) tendsto_const_nhds
abbrev ConstantSequenceClassMapsToTheCanonicalCompletionPoint := @helper_completion_map_constant

theorem exercise_3_24d {X : Type*} [MetricSpace X] : Isometry (@exercise_3_24_embedding X _) := by
  intro p q
  change edist (helper_completion_quotient_map (exercise_3_24_embedding p))
    (helper_completion_quotient_map (exercise_3_24_embedding q)) = edist p q
  rw [helper_completion_map_constant,helper_completion_map_constant]
  exact Completion.coe_isometry p q
abbrev CanonicalCompletionEmbeddingIsAnIsometry := @exercise_3_24d

theorem exercise_3_24e_dense {X : Type*} [MetricSpace X] : DenseRange (@exercise_3_24_embedding X _) := by
  intro q
  induction q using Quotient.inductionOn with | h u =>
    apply mem_closure_of_tendsto
      (f := fun n => exercise_3_24_embedding (u.val n)) (b := atTop)
    · apply ((helper_completion_quotient_isometry X).isometry.tendsto_nhds_iff).mpr
      change Tendsto (fun n => helper_completion_quotient_map (exercise_3_24_embedding (u.val n))) atTop (𝓝 (helper_completion_sequence_limit u))
      simpa only [helper_completion_map_constant] using helper_completion_sequence_tendsto u
    · exact Filter.Eventually.of_forall (fun n => mem_range_self (u.val n))
abbrev CanonicalCompletionEmbeddingHasDenseRange := @exercise_3_24e_dense

theorem exercise_3_24e_surjective {X : Type*} [MetricSpace X] [CompleteSpace X] :
    Function.Surjective (@exercise_3_24_embedding X _) := by
  intro q
  induction q using Quotient.inductionOn with | h u =>
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete ((helper_cauchy_iff _).mp u.property)
    refine ⟨p,Quotient.sound ?_⟩
    apply (helper_limit_iff _ _).mpr
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).dist hp
    simpa only [dist_self,exercise_3_24_constant] using h
abbrev CompletionEmbeddingIsOntoForCompleteSpaces := @exercise_3_24e_surjective

theorem exercise_3_24 (X : Type*) [MetricSpace X] :
    Equivalence (@exercise_3_24_equivalent X _) ∧ CompleteSpace (exercise_3_24_space X) ∧
    Isometry (@exercise_3_24_embedding X _) ∧ DenseRange (@exercise_3_24_embedding X _) ∧
    (CompleteSpace X → Function.Surjective (@exercise_3_24_embedding X _)) := by
  refine ⟨exercise_3_24a,exercise_3_24c X,exercise_3_24d,exercise_3_24e_dense,?_⟩
  intro h
  letI := h
  exact exercise_3_24e_surjective
abbrev CompletionByEquivalenceClassesOfCauchySequences := @exercise_3_24

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
