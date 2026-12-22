import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
open Set
open scoped Topology
namespace Copson.MetricSpaces.Chapter09

variable {X Y : Type*}

theorem p147_l08 [MetricSpace X] (region : Set X) :
    (IsOpen region ↔ ∀ x ∈ region, ∃ radius > 0, Metric.ball x radius ⊆ region) ∧
    (IsClosed region ↔ ∀ x ∈ regionᶜ, ∃ radius > 0, Metric.ball x radius ⊆ regionᶜ) :=
  ⟨Metric.isOpen_iff, isOpen_compl_iff.symm.trans Metric.isOpen_iff⟩
abbrev MetricOpenAndClosedTests := @p147_l08

theorem p147_l11 [TopologicalSpace X] [TopologicalSpace Y] (map : X → Y) :
    Continuous map ↔ ∀ region, IsOpen region → IsOpen (map ⁻¹' region) :=
  continuous_def
abbrev ContinuityByOpenPreimages := @p147_l11

def p147_l14 (family : Set (Set X)) : Prop :=
  (∅ : Set X) ∈ family ∧ univ ∈ family ∧
    (∀ left ∈ family, ∀ right ∈ family, left ∩ right ∈ family) ∧
    ∀ members : Set (Set X), members ⊆ family → ⋃₀ members ∈ family
abbrev IsTopologyFamily (family : Set (Set X)) := p147_l14 family

theorem p147_l16 (X : Type*) [TopologicalSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) := ⟨isOpen_empty, isOpen_univ⟩
abbrev EmptyAndWholeOpen := p147_l16

theorem p147_l17 [TopologicalSpace X] {left right : Set X}
    (first : IsOpen left) (second : IsOpen right) : IsOpen (left ∩ right) :=
  first.inter second
abbrev TwoOpenSetsIntersectOpenly := @p147_l17

theorem p147_l18 [TopologicalSpace X] {members : Set (Set X)}
    (openMembers : ∀ region ∈ members, IsOpen region) : IsOpen (⋃₀ members) :=
  isOpen_sUnion openMembers
abbrev ArbitraryOpenUnion := @p147_l18

theorem p147_l19 (family : Set (Set X)) :
    IsTopologyFamily family ↔ ∃ topology : TopologicalSpace X,
      ∀ region, region ∈ family ↔ IsOpen[topology] region := by
  constructor
  · rintro ⟨_, whole, intersections, unions⟩
    let topology : TopologicalSpace X :=
      { IsOpen := fun region => region ∈ family
        isOpen_univ := whole
        isOpen_inter := fun left right first second => intersections left first right second
        isOpen_sUnion := fun members contained => unions members (fun ⦃region⦄ member =>
          contained region member) }
    exact ⟨topology, fun _ => Iff.rfl⟩
  · rintro ⟨topology, describes⟩
    letI := topology
    refine ⟨(describes _).mpr (p147_l16 X).1, (describes _).mpr (p147_l16 X).2,
      fun left first right second => (describes _).mpr ?_,
      fun members contained => (describes _).mpr ?_⟩
    · exact p147_l17 ((describes left).mp first) ((describes right).mp second)
    · exact p147_l18 fun region member => (describes _).mp (contained member)
abbrev TopologiesAreExactlyOpenFamilies := @p147_l19

abbrev p147_l19_b (X : Type*) := TopologicalSpace X
abbrev TopologicalStructure := p147_l19_b

abbrev p147_l20 [TopologicalSpace X] (region : Set X) := IsOpen region
abbrev OpenRegion := @p147_l20

theorem p147_l23 (X : Type*) [MetricSpace X] :
    IsTopologyFamily {region : Set X | ∀ x ∈ region, ∃ radius > 0, Metric.ball x radius ⊆ region} :=
  (p147_l19 _).mpr ⟨inferInstance, fun region => (p147_l08 region).1.symm⟩
abbrev MetricBallsDetermineTopology := p147_l23

abbrev p147_l24 (X : Type*) [TopologicalSpace X] := TopologicalSpace.MetrizableSpace X
abbrev IsMetrizable := p147_l24

theorem p147_l24_b (X : Type*) [topology : TopologicalSpace X] :
    IsMetrizable X ↔ ∃ metric : MetricSpace X, ∀ region : Set X,
      IsOpen[topology] region ↔ IsOpen[metric.toUniformSpace.toTopologicalSpace] region := by
  constructor
  · intro possible
    letI : TopologicalSpace.MetrizableSpace X := possible
    exact ⟨TopologicalSpace.metrizableSpaceMetric X, fun _ => Iff.rfl⟩
  · rintro ⟨metric, agrees⟩
    have identical : topology = metric.toUniformSpace.toTopologicalSpace :=
      TopologicalSpace.ext_iff.mpr agrees
    subst topology
    letI := metric
    exact (inferInstance : TopologicalSpace.MetrizableSpace X)
abbrev MetrizableExactlyWhenOpenSetsAgree := p147_l24_b

theorem p147_l27 : ¬ @TopologicalSpace.MetrizableSpace Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  intro possible
  letI : TopologicalSpace.MetrizableSpace Bool := possible
  have opened : IsOpen ({true}ᶜ : Set Bool) := isOpen_compl_singleton
  rcases (TopologicalSpace.isOpen_top_iff _).mp opened with empty | full
  · have member : false ∈ ({true}ᶜ : Set Bool) := by simp
    rw [empty] at member
    exact member
  · have member : true ∈ ({true}ᶜ : Set Bool) := full.symm ▸ mem_univ true
    exact member rfl
abbrev IndiscretePairIsNotMetrizable := p147_l27

end Copson.MetricSpaces.Chapter09
