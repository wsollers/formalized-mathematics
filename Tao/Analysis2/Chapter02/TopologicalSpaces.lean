import Tao.Analysis2.Chapter02.Connectedness

/-! §2.5. Open families, neighborhoods and convergence (PDF 48–51). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X : Type*}

structure definition_2_5_1 (F : Set (Set X)) : Prop where
  empty : ∅ ∈ F
  univ : Set.univ ∈ F
  finiteInter : ∀ S : Set (Set X), S.Finite → S ⊆ F → ⋂₀ S ∈ F
  arbitraryUnion : ∀ S : Set (Set X), S ⊆ F → ⋃₀ S ∈ F

abbrev TopologyLaws := @definition_2_5_1

abbrev topologyOfLaws {F : Set (Set X)} (h : TopologyLaws F) : TopologicalSpace X where
  IsOpen U := U ∈ F
  isOpen_univ := h.univ
  isOpen_inter U V hU hV := by
    have ht := h.finiteInter {U,V} ((finite_singleton _).insert _) (by
      rintro _ (rfl | hh)
      · exact hU
      · rw [mem_singleton_iff] at hh
        exact hh.symm ▸ hV)
    simpa using ht
  isOpen_sUnion S hS := h.arbitraryUnion S (fun t ht => hS t ht)

theorem topologyLaws (X : Type*) [TopologicalSpace X] : TopologyLaws {U : Set X | IsOpen U} :=
  ⟨isOpen_empty, isOpen_univ, fun _ h ho => h.isOpen_sInter fun _ hx => ho hx,
    fun _ ho => isOpen_sUnion fun _ hx => ho hx⟩

theorem p049_l04 {d : X → X → ℝ} (hd : MetricLaws d) :
    TopologyLaws {U | OpenIn d U} := by
  letI := asMetricSpace hd
  have h : {U : Set X | OpenIn d U} = {U : Set X | IsOpen U} :=
    Set.ext fun V => openBridge V
  rw [h]
  exact topologyLaws X

abbrev MetricTopology := @p049_l04

section Topology

variable [TopologicalSpace X]

def definition_2_5_2 (x : X) (V : Set X) : Prop := IsOpen V ∧ x ∈ V
abbrev OpenNeighborhood := @definition_2_5_2

def definition_2_5_4 (m : ℤ) (u : ℕ → X) (x : X) : Prop :=
  ∀ V, OpenNeighborhood x V → ∃ N : ℕ, m ≤ N ∧ ∀ n ≥ N, u n ∈ V
abbrev TopologicalLimit := @definition_2_5_4

theorem topologicalLimitBridge (m : ℤ) (u : ℕ → X) (x : X) :
    TopologicalLimit m u x ↔ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro h
    apply tendsto_def.mpr
    intro V hv
    obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hv
    obtain ⟨N, _, hN⟩ := h U ⟨ho, hx⟩
    exact eventually_atTop.mpr ⟨N, fun n hn => hu (hN n hn)⟩
  · rintro h V ⟨ho, hx⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (ho.mem_nhds hx))
    exact ⟨max N m.toNat, by omega, fun n hn => hN n (by omega)⟩

def definition_2_5_5_interior (E : Set X) : Set X :=
  {x | ∃ V, OpenNeighborhood x V ∧ V ⊆ E}
abbrev TopologicalInterior := @definition_2_5_5_interior

def definition_2_5_5_exterior (E : Set X) : Set X :=
  {x | ∃ V, OpenNeighborhood x V ∧ V ∩ E = ∅}
abbrev TopologicalExterior := @definition_2_5_5_exterior

def definition_2_5_5_boundary (E : Set X) : Set X :=
  {x | x ∉ TopologicalInterior E ∧ x ∉ TopologicalExterior E}
abbrev TopologicalBoundary := @definition_2_5_5_boundary

def definition_2_5_6 (E : Set X) : Set X :=
  {x | ∀ V, OpenNeighborhood x V → (V ∩ E).Nonempty}
abbrev TopologicalClosure := @definition_2_5_6

def p049_l39 (K : Set X) : Prop := IsOpen Kᶜ
abbrev TopologicallyClosed := @p049_l39

theorem topInterior_eq (E : Set X) : TopologicalInterior E = interior E := by
  ext x
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff]
  exact ⟨fun ⟨V, ⟨ho, hx⟩, hs⟩ => ⟨V, hs, ho, hx⟩,
    fun ⟨V, hs, ho, hx⟩ => ⟨V, ⟨ho, hx⟩, hs⟩⟩

theorem topClosure_eq (E : Set X) : TopologicalClosure E = closure E := by
  ext x
  rw [mem_closure_iff]
  exact ⟨fun h V ho hx => h V ⟨ho, hx⟩, fun h V hv => h V hv.1 hv.2⟩

theorem topExterior_eq (E : Set X) : TopologicalExterior E = (closure E)ᶜ := by
  rw [← topClosure_eq]
  ext x
  simp only [TopologicalExterior, definition_2_5_5_exterior, TopologicalClosure, definition_2_5_6,
    mem_setOf, mem_compl_iff, not_forall, not_nonempty_iff_eq_empty, exists_prop]

theorem topBoundary_eq (E : Set X) : TopologicalBoundary E = frontier E := by
  ext x
  simp only [TopologicalBoundary, definition_2_5_5_boundary, topExterior_eq, topInterior_eq,
    mem_setOf, mem_compl_iff, not_not, frontier, Set.mem_sdiff, and_comm]

theorem topClosed_iff (E : Set X) : TopologicallyClosed E ↔ IsClosed E := isOpen_compl_iff

end Topology

section Metric

variable [MetricSpace X]

theorem example_2_5_3 (x : X) {r : ℝ} (hr : 0 < r) :
    OpenNeighborhood x (OpenBall dist x r) :=
  ⟨(openBridge _).mp (proposition_1_2_15_c (distLaws X) x r hr).1,
    (remark_1_2_4 (distLaws X) x).2.1 _ hr⟩

abbrev PositiveBallNeighborhood := @example_2_5_3

theorem exercise_2_5_2 (m : ℤ) (u : ℕ → X) (x : X) :
    TopologicalLimit m u x ↔ ConvergesIn dist m u x :=
  (topologicalLimitBridge ..).trans convergenceBridge.symm

abbrev MetricTopologicalLimit := @exercise_2_5_2
abbrev p049_l21 := @exercise_2_5_2
abbrev LimitAgreement := @p049_l21

theorem exercise_2_5_3 (E : Set X) :
    TopologicalInterior E = InteriorOf dist E ∧ TopologicalExterior E = ExteriorOf dist E ∧
    TopologicalBoundary E = BoundaryOf dist E ∧ TopologicalClosure E = ClosureOf dist E := by
  rw [topInterior_eq, topExterior_eq, topBoundary_eq, topClosure_eq, interiorBridge,
    exteriorBridge, boundaryBridge, closureBridge]
  simp

abbrev MetricTopologicalRegions := @exercise_2_5_3
abbrev p049_l32 := @exercise_2_5_3
abbrev PointTypeAgreement := @p049_l32

theorem p049_l40 (E : Set X) : TopologicallyClosed E ↔ ClosedIn dist E :=
  (topClosed_iff _).trans (closedBridge E).symm

abbrev ClosedSetAgreement := @p049_l40

end Metric

end

end Tao.Analysis2.Chapter02
