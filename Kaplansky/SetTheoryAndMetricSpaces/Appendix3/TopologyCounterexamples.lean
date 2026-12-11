import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Topology TopologicalSpace
universe u v

theorem indiscreteNotMetrizable (X : Type u) [TopologicalSpace X]
    [IndiscreteTopology X] [Nontrivial X] : ¬ MetrizableSpace X := by
  intro h
  letI := h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  exact hxy ((TopologicalSpace.indiscrete_iff_forall_inseparable.mp
    (inferInstance : IndiscreteTopology X) x y).eq)
abbrev IndiscreteNotMetrizable := @indiscreteNotMetrizable

theorem compactNotClosed :
    ∃ t : TopologicalSpace Bool, @IsCompact Bool t {true} ∧ ¬ @IsClosed Bool t {true} := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨⊤,isCompact_singleton,?_⟩
  rw [IndiscreteTopology.isClosed_iff]
  rintro (h | h)
  · exact singleton_ne_empty _ h
  · have hf : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
    simp at hf
abbrev CompactNotClosed := @compactNotClosed

theorem completenessNotHomeomorphismInvariant :
    Nonempty (ℝ ≃ₜ Ioo (-1 : ℝ) 1) ∧ CompleteSpace ℝ ∧
      ¬ CompleteSpace (Ioo (-1 : ℝ) 1) := by
  refine ⟨⟨(orderIsoIooNegOneOne ℝ).toHomeomorph⟩,inferInstance,?_⟩
  intro hc
  letI := hc
  have hclosed : IsClosed (Ioo (-1 : ℝ) 1) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have := isClosed_Ioo_iff.mp hclosed
  norm_num at this
abbrev CompletenessNotHomeomorphismInvariant := @completenessNotHomeomorphismInvariant

theorem locallyCompactNotProper : LocallyCompactSpace (Ioo (-1 : ℝ) 1) ∧
    ¬ ProperSpace (Ioo (-1 : ℝ) 1) := by
  refine ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.locallyCompactSpace,?_⟩
  intro h
  letI := h
  exact completenessNotHomeomorphismInvariant.2.2 inferInstance
abbrev LocallyCompactNotProper := @locallyCompactNotProper

theorem propernessNotTopological : Nonempty (ℝ ≃ₜ Ioo (-1 : ℝ) 1) ∧
    ProperSpace ℝ ∧ ¬ ProperSpace (Ioo (-1 : ℝ) 1) :=
  ⟨completenessNotHomeomorphismInvariant.1, inferInstance, locallyCompactNotProper.2⟩
abbrev PropernessNotTopological := @propernessNotTopological

theorem isometryHomeomorphism :
    (∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
      (f : X → Y), Isometry f → Function.Bijective f →
        ∃ e : X ≃ₜ Y, ⇑e = f) ∧
    (∃ e : ℝ ≃ₜ ℝ, ¬ Isometry e) := by
  constructor
  · intro X Y _ _ f hi hb
    exact ⟨(hi.isEmbedding.toHomeomorphOfSurjective hb.2),rfl⟩
  · let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ 2 (by norm_num)
    refine ⟨e,?_⟩
    intro hi
    have hd := hi.dist_eq 1 0
    norm_num [e, Homeomorph.mulLeft₀, Real.dist_eq] at hd
abbrev IsometryHomeomorphism := @isometryHomeomorphism
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3
