import Copson.MetricSpaces.Chapter03.Frontier
import Mathlib.Topology.GDelta.Basic

noncomputable section
open Set TopologicalSpace Filter
namespace Copson.MetricSpaces.Chapter03

variable {X : Type*} [MetricSpace X]

theorem p043_l30 (A : Set X) : Dense A ↔ closure A = univ := dense_iff_closure_eq
abbrev EverywhereDenseCriterion := @p043_l30

theorem p043_l31 (A : Set X) : IsNowhereDense A ↔ Dense (Exterior A) := by
  rw [p043_l03]
  exact interior_eq_empty_iff_dense_compl
abbrev NowhereDenseByExterior := @p043_l31

theorem p044_l02 (A : Set X) : Dense (Exterior A) ↔ interior (closure A) = ∅ :=
  (p043_l31 A).symm
abbrev DenseExteriorByEmptyInterior := @p044_l02

theorem p044_l09 (X : Type*) [MetricSpace X] :
    SeparableSpace X ↔ ∃ A : Set X, A.Countable ∧ Dense A :=
  ⟨fun ⟨witness⟩ => witness, fun witness => ⟨witness⟩⟩
abbrev SeparableByCountableDenseSet := p044_l09

theorem p044_l10 :
    realRationals.Countable ∧ Dense realRationals ∧ SeparableSpace ℝ := by
  have countable : realRationals.Countable := countable_range _
  have dense : Dense realRationals := Rat.denseRange_cast
  exact ⟨countable, dense, (p044_l09 ℝ).mpr ⟨_, countable, dense⟩⟩
abbrev RationalWitnessToSeparability := p044_l10

def p044_l13 (A B : Set X) : Prop := B ⊆ closure A
abbrev DenseWithRespectTo (A B : Set X) := p044_l13 A B

theorem p044_l14 (A : Set X) : DenseWithRespectTo A A := subset_closure
abbrev ReflexiveRelativeDensity := @p044_l14

theorem p044_l15 (x : X) : DenseWithRespectTo {x} {x} ∧ ¬ Preperfect {x} := by
  refine ⟨p044_l14 _, fun perfect => ?_⟩
  obtain ⟨y, member, different⟩ := (p038_l21 x _).mp (perfect x rfl) 1 zero_lt_one
  exact different member.2
abbrev RelativeDensityIsNotSelfAccumulation := @p044_l15

abbrev p044_l16 (A : Set X) := Preperfect A
abbrev DenseInItself := @p044_l16

theorem p044_l18 (A : Set X) : Perfect A ↔ IsClosed A ∧ DenseInItself A :=
  ⟨fun perfect => ⟨perfect.closed, perfect.acc⟩, fun both => ⟨both.1, both.2⟩⟩
abbrev PerfectSetCriterion := @p044_l18

end Copson.MetricSpaces.Chapter03
