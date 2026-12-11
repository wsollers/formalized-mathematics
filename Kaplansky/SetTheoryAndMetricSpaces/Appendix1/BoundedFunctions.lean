import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1
open Set
open scoped ENNReal BoundedContinuousFunction
universe u v

theorem boundedFunctionNorm (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (∀ f : X → ℝ, (∃ C, ∀ x, |f x| ≤ C) ↔
      ∃ g : X →ᵇ ℝ, (g : X → ℝ) = f) ∧
    (∀ g : X →ᵇ ℝ, ‖g‖ = ⨆ x, |g x|) := by
  constructor
  · intro f
    constructor
    · rintro ⟨C,hC⟩
      exact ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hC,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨‖g‖,g.norm_coe_le_norm⟩
  · intro g
    simpa only [Real.norm_eq_abs] using g.norm_eq_iSup_norm
abbrev BoundedFunctionNorm := boundedFunctionNorm

theorem boundedSequenceNorm (a : ℕ →ᵇ ℝ) : ‖a‖ = ⨆ n, |a n| :=
  (boundedFunctionNorm ℕ).2 a
abbrev BoundedSequenceNorm := boundedSequenceNorm

theorem boundedFunctionSpecializations (n : ℕ) :
    (∀ a : ℕ →ᵇ ℝ, ‖a‖ = ⨆ i, |a i|) ∧
    (∀ a : Fin n →ᵇ ℝ, ‖a‖ = ⨆ i, |a i|) ∧
    (∀ a : Fin n →ᵇ ℝ, ‖a‖ = ‖(WithLp.toLp ∞ (fun i => a i) : PiLp ∞ (fun _ : Fin n => ℝ))‖) := by
  refine ⟨boundedSequenceNorm,(boundedFunctionNorm (Fin n)).2,?_⟩
  intro a
  rw [(boundedFunctionNorm (Fin n)).2 a,PiLp.norm_eq_ciSup]
  rfl
abbrev BoundedFunctionSpecializations := boundedFunctionSpecializations

theorem boundedFunctionMetric (X : Type u) (Y : Type v)
    [TopologicalSpace X] [DiscreteTopology X] [MetricSpace Y] :
    (∀ f : X → Y, Bornology.IsBounded (range f) ↔
      ∃ g : X →ᵇ Y, (g : X → Y) = f) ∧
    (∀ f g : X →ᵇ Y, dist f g = ⨆ x, dist (f x) (g x)) := by
  constructor
  · intro f
    constructor
    · intro h
      exact ⟨⟨⟨f,continuous_of_discreteTopology⟩,Metric.isBounded_range_iff.mp h⟩,rfl⟩
    · rintro ⟨g,rfl⟩
      exact g.isBounded_range
  · intro f g
    exact BoundedContinuousFunction.dist_eq_iSup
abbrev BoundedFunctionMetric := boundedFunctionMetric

theorem continuousUniformNorm (f : C(Icc (0 : ℝ) 1,ℝ)) :
    ‖f‖ = ⨆ t, |f t| := by
  simpa only [Real.norm_eq_abs] using f.norm_eq_iSup_norm
abbrev ContinuousUniformNorm := continuousUniformNorm
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
