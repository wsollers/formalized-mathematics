import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ExercisesConnectedness
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Rat

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Topology

def exercise_2_22_separable (X : Type*) [MetricSpace X] : Prop :=
  ∃ D : Set X, definition_2_4_countable D ∧ definition_2_18j D
abbrev SeparableMeansCountablyInfiniteDenseSubset := @exercise_2_22_separable

def exercise_2_22_rational_tuples (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  Set.range (fun q : Fin k → ℚ => WithLp.toLp 2 (fun i => (q i : ℝ)))
abbrev EuclideanRationalTuples := @exercise_2_22_rational_tuples

theorem exercise_2_22 (k : ℕ) (hk : 0 < k) :
    definition_2_4_countable (exercise_2_22_rational_tuples k) ∧
    definition_2_18j (exercise_2_22_rational_tuples k) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let f : (Fin k → ℚ) → EuclideanSpace ℝ (Fin k) :=
    fun q => WithLp.toLp 2 (fun i => (q i : ℝ))
  have hi : Function.Injective f := by
    intro a b h
    funext i
    exact Rat.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin k) => x i) h)
  constructor
  · apply (helper_countable_iff _).mpr
    exact ⟨(Set.countable_range f).to_subtype, (Set.infinite_range_of_injective hi).to_subtype⟩
  · apply (helper_dense_iff _).mpr
    have hd := DenseRange.piMap (fun _ : Fin k => (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))))
    exact (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.surjective.denseRange.comp hd
      (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous
abbrev EuclideanSpacesHaveCountableDenseRationalTuples := @exercise_2_22

def exercise_2_23_base {X : Type*} [MetricSpace X] (B : Set (Set X)) : Prop :=
  (∀ V ∈ B, IsOpen V) ∧ ∀ G : Set X, IsOpen G → ∀ x ∈ G, ∃ V ∈ B, x ∈ V ∧ V ⊆ G
abbrev BaseOfOpenSets := @exercise_2_23_base

theorem helper_base_iff {X : Type*} [MetricSpace X] (B : Set (Set X)) :
    exercise_2_23_base B ↔ TopologicalSpace.IsTopologicalBasis B := by
  constructor
  · rintro ⟨ho,h⟩
    exact TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ho (fun x G hx hG => h G hG x hx)
  · intro h
    exact ⟨fun V hV => h.isOpen hV,fun G hG x hx => h.exists_subset_of_mem_open hx hG⟩
abbrev SourceBaseAgreesWithTopologicalBasis := @helper_base_iff

theorem exercise_2_23_union_characterization {X : Type*} [MetricSpace X]
    (B : Set (Set X)) (hB : exercise_2_23_base B) (G : Set X) :
    IsOpen G ↔ ∃ A ⊆ B, G = ⋃₀ A := by
  constructor
  · intro hG
    refine ⟨{V ∈ B | V ⊆ G}, fun V hV => hV.1, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨V,hV,hxV,hVG⟩ := hB.2 G hG x hx
      exact Set.mem_sUnion.mpr ⟨V,⟨hV,hVG⟩,hxV⟩
    · rintro ⟨V,⟨hV,hVG⟩,hxV⟩
      exact hVG hxV
  · rintro ⟨A,hA,rfl⟩
    exact isOpen_sUnion (fun V hV => hB.1 V (hA hV))
abbrev OpenSetsAreUnionsOfBasicOpenSets := @exercise_2_23_union_characterization

theorem helper_source_separable {X : Type*} [MetricSpace X]
    (h : exercise_2_22_separable X) : TopologicalSpace.SeparableSpace X := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,((helper_countable_iff D).mp hD).1.to_set,(helper_dense_iff D).mp hd⟩
abbrev SourceSeparabilityImpliesMathlibSeparability := @helper_source_separable

theorem helper_finite_base_finite_space {X : Type*} [MetricSpace X]
    (B : Set (Set X)) (hb : exercise_2_23_base B) (hf : B.Finite) : Finite X := by
  classical
  letI := hf.to_subtype
  let f : X → B → Bool := fun x V => decide (x ∈ V.val)
  apply Finite.of_injective f
  intro x y h
  by_contra hxy
  obtain ⟨V,hV,hxV,hVG⟩ := hb.2 ({y}ᶜ) isClosed_singleton.isOpen_compl x (by simpa using hxy)
  have he := congrFun h ⟨V,hV⟩
  have he' : (x ∈ V) ↔ y ∈ V := by simpa only [f,decide_eq_decide] using he
  have hyV : y ∈ V := he'.mp hxV
  exact hVG hyV (Set.mem_singleton y)
abbrev FiniteMetricBasisForcesFiniteSpace := @helper_finite_base_finite_space

theorem exercise_2_23 {X : Type*} [MetricSpace X] (h : exercise_2_22_separable X) :
    ∃ B : Set (Set X), definition_2_4_countable B ∧ exercise_2_23_base B := by
  letI := helper_source_separable h
  obtain ⟨B,hB,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  have hb' := (helper_base_iff B).mpr hb
  have hinf : B.Infinite := by
    intro hf
    letI := helper_finite_base_finite_space B hb' hf
    obtain ⟨D,hD,_⟩ := h
    haveI := ((helper_countable_iff D).mp hD).2
    exact not_finite D
  exact ⟨B,(helper_countable_iff B).mpr ⟨hB.to_subtype,hinf.to_subtype⟩,hb'⟩
abbrev SeparableMetricSpacesHaveCountableBases := @exercise_2_23

theorem exercise_2_26 {X : Type*} [MetricSpace X]
    (h : ∀ E : Set X, E.Infinite → ∃ p, definition_2_18b E p) :
    definition_2_32 (Set.univ : Set X) := by
  apply (helper_compact_iff_limit_point_property Set.univ).mpr
  intro E _ hE
  obtain ⟨p,hp⟩ := h E hE
  exact ⟨p,Set.mem_univ p,hp⟩
abbrev LimitPointCompactMetricSpacesAreCompact := @exercise_2_26

theorem helper_compact_separable_corrected {X : Type*} [MetricSpace X]
    (h : definition_2_32 (Set.univ : Set X)) :
    (∃ D : Set X, definition_2_4_at_most_countable D ∧ definition_2_18j D) ∧
    ∃ B : Set (Set X), B.Countable ∧ exercise_2_23_base B := by
  letI : CompactSpace X := ⟨(helper_compact_iff _).mp h⟩
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨B,hB,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  exact ⟨⟨D,(helper_at_most_countable_iff D).mpr hD.to_subtype,(helper_dense_iff D).mpr hd⟩,
    B,hB,(helper_base_iff B).mpr hb⟩
abbrev CompactMetricSpacesHaveAtMostCountableDenseSubsetsAndBases := @helper_compact_separable_corrected

theorem helper_limit_point_separable_corrected {X : Type*} [MetricSpace X]
    (h : ∀ E : Set X, E.Infinite → ∃ p, definition_2_18b E p) :
    ∃ D : Set X, definition_2_4_at_most_countable D ∧ definition_2_18j D :=
  (helper_compact_separable_corrected (exercise_2_26 h)).1
abbrev LimitPointCompactMetricSpacesHaveAtMostCountableDenseSubsets := @helper_limit_point_separable_corrected

theorem helper_finite_not_source_separable (X : Type*) [MetricSpace X] [Finite X] :
    ¬ exercise_2_22_separable X := by
  rintro ⟨D,hD,_⟩
  have hi := ((helper_countable_iff D).mp hD).2
  exact not_finite D
abbrev FiniteSpacesHaveNoCountablyInfiniteDenseSubset := @helper_finite_not_source_separable

theorem helper_finite_separability_counterexample :
    definition_2_32 (Set.univ : Set Unit) ∧
    (∀ E : Set Unit, E.Infinite → ∃ p, definition_2_18b E p) ∧
    ¬ exercise_2_22_separable Unit := by
  refine ⟨(helper_compact_iff _).mpr (Set.toFinite _).isCompact,?_,helper_finite_not_source_separable Unit⟩
  intro E hE
  exact (hE (Set.toFinite E)).elim
abbrev FiniteMetricSpaceRefutesStrictSeparabilityConclusions := @helper_finite_separability_counterexample

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

