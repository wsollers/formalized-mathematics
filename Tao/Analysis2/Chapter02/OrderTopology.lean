import Tao.Analysis2.Chapter02.Hausdorff
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-! Exercise 2.5.5. The order topology (PDF 51). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X : Type*} [LinearOrder X]

def exercise_2_5_5_open (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ I : Set X, ((∃ a b, I = Ioo a b) ∨ (∃ a, I = Ioi a) ∨
    (∃ b, I = Iio b) ∨ I = univ) ∧ x ∈ I ∧ I ⊆ V

abbrev OrderOpen := @exercise_2_5_5_open

theorem orderOpen_iff [TopologicalSpace X] [OrderTopology X] (V : Set X) :
    OrderOpen V ↔ IsOpen V := by
  constructor
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨I, hi, hm, hs⟩ := h x hx
    have ho : IsOpen I := by
      rcases hi with ⟨a,b,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
      · exact isOpen_Ioo
      · exact isOpen_Ioi
      · exact isOpen_Iio
      · exact isOpen_univ
    exact mem_of_superset (ho.mem_nhds hm) hs
  · intro h x hx
    have hm := h.mem_nhds hx
    by_cases hl : ∃ a, a < x
    · by_cases hu : ∃ b, x < b
      · obtain ⟨a,b,hab,hs⟩ := (mem_nhds_iff_exists_Ioo_subset' hl hu).mp hm
        exact ⟨_, .inl ⟨a,b,rfl⟩, hab, hs⟩
      · obtain ⟨a,ha,hs⟩ := exists_Ioc_subset_of_mem_nhds hm hl
        exact ⟨_, .inr (.inl ⟨a,rfl⟩), ha, fun y hy => hs ⟨hy, le_of_not_gt fun ht => hu ⟨y,ht⟩⟩⟩
    · by_cases hu : ∃ b, x < b
      · obtain ⟨b,hb,hs⟩ := exists_Ico_subset_of_mem_nhds hm hu
        exact ⟨_, .inr (.inr (.inl ⟨b,rfl⟩)), hb, fun y hy =>
          hs ⟨le_of_not_gt fun ht => hl ⟨y,ht⟩, hy⟩⟩
      · refine ⟨_, .inr (.inr (.inr rfl)), mem_univ _, fun y _ => ?_⟩
        have he : x = y := le_antisymm (le_of_not_gt fun ht => hl ⟨y,ht⟩)
          (le_of_not_gt fun ht => hu ⟨y,ht⟩)
        exact he ▸ hx

theorem exercise_2_5_5 (X : Type*) [LinearOrder X] : TopologyLaws {V : Set X | OrderOpen V} := by
  letI := Preorder.topology X
  letI : OrderTopology X := ⟨rfl⟩
  simp_rw [orderOpen_iff]
  exact topologyLaws X

abbrev OrderTopologyLaws := exercise_2_5_5

theorem separateOrdered [TopologicalSpace X] [OrderTopology X] {x y : X} (h : x < y) :
    ∃ V W, OpenNeighborhood x V ∧ OpenNeighborhood y W ∧ V ∩ W = ∅ := by
  by_cases hm : ∃ z, x < z ∧ z < y
  · obtain ⟨z,hx,hy⟩ := hm
    exact ⟨Iio z, Ioi z, ⟨isOpen_Iio,hx⟩, ⟨isOpen_Ioi,hy⟩,
      eq_empty_of_forall_notMem fun t ht => lt_asymm (show t < z from ht.1) ht.2⟩
  · exact ⟨Iio y, Ioi x, ⟨isOpen_Iio,h⟩, ⟨isOpen_Ioi,h⟩,
      eq_empty_of_forall_notMem fun t ht => hm ⟨t,ht.2,ht.1⟩⟩

theorem exercise_2_5_5_hausdorff (X : Type*) [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] : Hausdorff X := by
  intro x y h
  rcases lt_or_gt_of_ne h with h | h
  · exact separateOrdered h
  · obtain ⟨V,W,hv,hw,he⟩ := separateOrdered h
    exact ⟨W,V,hw,hv,by rwa [inter_comm]⟩

abbrev OrderHausdorff := exercise_2_5_5_hausdorff

theorem exercise_2_5_5_real (E : Set ℝ) : OrderOpen E ↔ OpenIn RealDistance E :=
  (orderOpen_iff E).trans (openBridge E).symm

abbrev RealOrderOpen := exercise_2_5_5_real

theorem exercise_2_5_5_extended :
    OrderOpen (range Real.toEReal) ∧ TopologicalBoundary (range Real.toEReal) = {⊥,⊤} := by
  rw [orderOpen_iff, topBoundary_eq, EReal.range_coe_eq_Ioo, frontier_Ioo bot_lt_top]
  exact ⟨isOpen_Ioo,rfl⟩

abbrev RealBoundaryInExtendedLine := exercise_2_5_5_extended

theorem exercise_2_5_5_infinity (u : ℕ → ℝ) :
    (TopologicalLimit 1 (fun n => (u n : EReal)) ⊤ ↔
      liminf (fun n => (u n : EReal)) atTop = ⊤) ∧
    (TopologicalLimit 1 (fun n => (u n : EReal)) ⊥ ↔
      limsup (fun n => (u n : EReal)) atTop = ⊥) := by
  rw [topologicalLimitBridge, topologicalLimitBridge]
  exact ⟨⟨fun h => h.liminf_eq, fun h => tendsto_of_le_liminf_of_limsup_le h.ge le_top⟩,
    ⟨fun h => h.limsup_eq, fun h => tendsto_of_le_liminf_of_limsup_le bot_le h.le⟩⟩

abbrev InfiniteLimitCriteria := exercise_2_5_5_infinity

end

end Tao.Analysis2.Chapter02
