import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.EReal.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
open scoped Classical
universe u v

abbrev metricSpace (α : Type u) := MetricSpace α
abbrev MetricSpaceDefinition := metricSpace
abbrev diameter {α : Type u} [PseudoEMetricSpace α] (S : Set α) := Metric.ediam S
abbrev Diameter := @diameter
abbrev finiteDiameter {α : Type u} [PseudoMetricSpace α] (S : Set α) := Bornology.IsBounded S
abbrev FiniteDiameter := @finiteDiameter
abbrev isometry {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (f : α → β) := Isometry f
abbrev IsometryDefinition := @isometry
abbrev supremum (S : Set ℝ) := sSup S
abbrev Supremum := supremum
abbrev infimum (S : Set ℝ) := sInf S
abbrev Infimum := infimum
abbrev extendedSupremum (S : Set ℝ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' S)
abbrev ExtendedSupremum := extendedSupremum

theorem theorem_26 {α : Type u} [MetricSpace α] (a b c : α) :
    |dist a c - dist b c| ≤ dist a b := abs_dist_sub_le a b c
abbrev ReverseTriangleInequality := @theorem_26

theorem realConditionalCompleteness {S : Set ℝ} (hne : S.Nonempty) :
    (BddAbove S → IsLUB S (sSup S)) ∧ (BddBelow S → IsGLB S (sInf S)) :=
  ⟨fun h => isLUB_csSup hne h, fun h => isGLB_csInf hne h⟩
abbrev RealConditionalCompleteness := @realConditionalCompleteness

theorem metricAxioms {α : Type u} [MetricSpace α] :
    (∀ a : α, dist a a = 0) ∧ (∀ a b : α, a ≠ b → 0 < dist a b) ∧
    (∀ a b : α, dist a b = dist b a) ∧
    (∀ a b c : α, dist a c ≤ dist a b + dist b c) :=
  ⟨dist_self, fun _ _ h => dist_pos.mpr h, dist_comm, dist_triangle⟩
abbrev MetricAxioms := @metricAxioms

theorem realMetric (a b : ℝ) : dist a b = |a - b| := Real.dist_eq a b
abbrev RealMetric := realMetric

theorem subspaceMetric {α : Type u} [MetricSpace α] (S : Set α) (a b : S) :
    dist a b = dist a.val b.val := rfl
abbrev SubspaceMetric := @subspaceMetric

theorem euclideanPlane (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b = Real.sqrt ((a 0 - b 0)^2 + (a 1 - b 1)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
abbrev EuclideanPlane := euclideanPlane

theorem maximumPlane (a b : ℝ × ℝ) :
    dist a b = max |a.1-b.1| |a.2-b.2| := rfl
abbrev MaximumPlane := maximumPlane

theorem taxicabPlane (a b : WithLp 1 (ℝ × ℝ)) :
    dist a b = |a.fst-b.fst| + |a.snd-b.snd| := by
  simp [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ENNReal).toReal), Real.dist_eq]
abbrev TaxicabPlane := taxicabPlane

theorem discreteMetric (α : Type u) :
    ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = if a = b then 0 else 1 := by
  classical
  let m : MetricSpace α := {
    dist a b := if a = b then 0 else 1
    dist_self a := by simp
    dist_comm a b := by by_cases h : a = b <;> simp_all [eq_comm]
    dist_triangle a b c := by
      by_cases a = b <;> by_cases a = c <;> by_cases b = c <;> simp_all
    eq_of_dist_eq_zero := by simp }
  exact ⟨m, fun _ _ => rfl⟩
abbrev DiscreteMetric := discreteMetric

theorem unboundedSupremum {S : Set ℝ} (h : ¬ BddAbove S) :
    extendedSupremum S = ⊤ := by
  apply sSup_eq_top.mpr
  intro b hb
  induction b using EReal.rec with
  | bot =>
    obtain ⟨x, hx, _⟩ := not_bddAbove_iff.mp h 0
    exact ⟨x, ⟨x, hx, rfl⟩, by simp⟩
  | coe b =>
    obtain ⟨x, hx, hbx⟩ := not_bddAbove_iff.mp h b
    exact ⟨x, ⟨x, hx, rfl⟩, by exact_mod_cast hbx⟩
  | top => exact (lt_irrefl _ hb).elim
abbrev UnboundedSupremum := @unboundedSupremum

theorem diameterConventions {α : Type u} [MetricSpace α] (S : Set α) :
    Metric.ediam (∅ : Set α) = 0 ∧
      (Bornology.IsBounded S ↔ Metric.ediam S ≠ ⊤) :=
  ⟨Metric.ediam_empty, Metric.isBounded_iff_ediam_ne_top⟩
abbrev DiameterConventions := @diameterConventions

theorem isometryDistanceCriterion {α : Type u} {β : Type v}
    [MetricSpace α] [MetricSpace β] (f : α → β) :
    Isometry f ↔ ∀ a b, dist (f a) (f b) = dist a b := isometry_iff_dist_eq
abbrev IsometryDistanceCriterion := @isometryDistanceCriterion

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
