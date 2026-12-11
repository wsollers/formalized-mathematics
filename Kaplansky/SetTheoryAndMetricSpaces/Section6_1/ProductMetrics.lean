import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Bases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace
open scoped Topology ENNReal
universe u v

theorem productDistance {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (x y : α × β) : dist x y = max (dist x.1 y.1) (dist x.2 y.2) := Prod.dist_eq
abbrev ProductDistance := @productDistance

theorem alternativeProductMetrics (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β] :
    (∀ p : ℝ≥0∞, Nonempty (WithLp p (α × β) ≃ᵤ α × β)) ∧
    (∀ x y : WithLp 1 (α × β), dist x y = dist x.fst y.fst + dist x.snd y.snd) ∧
    (∀ x y : WithLp 2 (α × β), dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2)) ∧
    (∀ x y : WithLp ∞ (α × β), dist x y = max (dist x.fst y.fst) (dist x.snd y.snd)) := by
  refine ⟨fun p => ⟨WithLp.uniformEquivProd p α β⟩, ?_, ?_, ?_⟩
  · intro x y
    simpa using WithLp.prod_dist_eq_add (p := 1) (by norm_num) x y
  · intro x y
    rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    norm_num only [ENNReal.toReal_ofNat]
    rw [Real.rpow_two, Real.rpow_two, Real.sqrt_eq_rpow]
  · exact WithLp.prod_dist_eq_sup
abbrev AlternativeProductMetrics := alternativeProductMetrics

theorem uniformEquivalenceProperties {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (e : α ≃ᵤ β) : (CompleteSpace α ↔ CompleteSpace β) ∧
      (CompactSpace α ↔ CompactSpace β) ∧ (SeparableSpace α ↔ SeparableSpace β) ∧
      (TotallyBounded (univ : Set α) ↔ TotallyBounded (univ : Set β)) := by
  refine ⟨e.completeSpace_iff, ?_, ?_, ?_⟩
  · constructor
    · intro h
      letI := h
      exact e.surjective.compactSpace e.continuous
    · intro h
      letI := h
      exact e.symm.surjective.compactSpace e.symm.continuous
  · constructor
    · intro h
      letI := h
      exact e.surjective.denseRange.separableSpace e.continuous
    · intro h
      letI := h
      exact e.symm.surjective.denseRange.separableSpace e.symm.continuous
  · constructor
    · intro h
      simpa only [image_univ, e.surjective.range_eq] using h.image e.uniformContinuous
    · intro h
      simpa only [image_univ, e.symm.surjective.range_eq] using h.image e.symm.uniformContinuous
abbrev UniformEquivalenceProperties := @uniformEquivalenceProperties

theorem productPlaneNotEuclidean :
    dist ((0, 0) : ℝ × ℝ) (1, 1) = 1 ∧
      dist (WithLp.toLp 2 ((0, 0) : ℝ × ℝ)) (WithLp.toLp 2 (1, 1)) = Real.sqrt 2 ∧
      (1 : ℝ) ≠ Real.sqrt 2 := by
  refine ⟨by norm_num [Prod.dist_eq, Real.dist_eq], ?_, ?_⟩
  · rw [(alternativeProductMetrics ℝ ℝ).2.2.1]
    norm_num [WithLp.fst, WithLp.snd, Real.dist_eq]
  · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    intro he
    rw [← he] at hs
    norm_num at hs
abbrev ProductPlaneNotEuclidean := productPlaneNotEuclidean

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1
