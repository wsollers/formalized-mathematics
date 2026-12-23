import Tao.Analysis2.Chapter02.TopologicalSpaces

/-! §2.5. Subspaces, continuity, compactness and connectedness (PDF 50, 52). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

universe u

variable {X : Type u} {Y : Type*}

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y]

def definition_2_5_7 (E : Set X) : Set (Set E) :=
  {U | ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U}
abbrev InducedOpenFamily := @definition_2_5_7

theorem relativeOpen_eq (E : Set X) (U : Set E) :
    U ∈ InducedOpenFamily E ↔ ∃ V, IsOpen V ∧ V ∩ E = Subtype.val '' U := by
  constructor
  · rintro ⟨V, hv, rfl⟩
    refine ⟨V, hv, ?_⟩
    ext x
    exact ⟨fun ⟨hx, he⟩ => ⟨⟨x,he⟩, hx, rfl⟩, fun ⟨x, hx, he⟩ => he ▸ ⟨hx, x.property⟩⟩
  · rintro ⟨V, hv, he⟩
    refine ⟨V, hv, ?_⟩
    ext x
    have h := Set.ext_iff.mp he x.val
    simpa [and_iff_left x.property] using h

theorem exercise_2_5_11 (E : Set X) : TopologyLaws (InducedOpenFamily E) := topologyLaws E
abbrev InducedTopology := @exercise_2_5_11

def definition_2_5_8_at (f : X → Y) (x : X) : Prop :=
  ∀ V, OpenNeighborhood (f x) V → ∃ U, OpenNeighborhood x U ∧ f '' U ⊆ V
abbrev TopologicallyContinuousAt := @definition_2_5_8_at

def definition_2_5_8 (f : X → Y) : Prop := ∀ x, TopologicallyContinuousAt f x
abbrev TopologicallyContinuous := @definition_2_5_8

theorem topContinuousAtBridge (f : X → Y) (x : X) :
    TopologicallyContinuousAt f x ↔ ContinuousAt f x := by
  constructor
  · intro h V hv
    obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp hv
    obtain ⟨U, ⟨hu, hxu⟩, hi⟩ := h W ⟨ho, hx⟩
    change f ⁻¹' V ∈ 𝓝 x
    exact mem_of_superset (hu.mem_nhds hxu) (fun t ht => hw (hi ⟨t, ht, rfl⟩))
  · rintro h V ⟨hv, hx⟩
    obtain ⟨U, hu, ho, hm⟩ := mem_nhds_iff.mp (h (hv.mem_nhds hx))
    exact ⟨U, ⟨ho, hm⟩, image_subset_iff.mpr hu⟩

theorem topContinuousBridge (f : X → Y) : TopologicallyContinuous f ↔ Continuous f :=
  (forall_congr' (topContinuousAtBridge f)).trans continuous_iff_continuousAt.symm

theorem exercise_2_5_15_at {f : X → Y} {x : X} (hf : TopologicallyContinuousAt f x)
    {u : ℕ → X} (hu : TopologicalLimit 1 u x) : TopologicalLimit 1 (f ∘ u) (f x) := by
  intro V hv
  obtain ⟨U, ho, hi⟩ := hf V hv
  obtain ⟨N, hm, hN⟩ := hu U ho
  exact ⟨N, hm, fun n hn => hi ⟨u n, hN n hn, rfl⟩⟩

abbrev TopologicalContinuityPreservesLimits := @exercise_2_5_15_at

theorem exercise_2_5_15 (f : X → Y) :
    (TopologicallyContinuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (TopologicallyContinuous f ↔ ∀ F, TopologicallyClosed F → TopologicallyClosed (f ⁻¹' F)) ∧
    (TopologicallyContinuous f → ∀ x u, TopologicalLimit 1 u x →
      TopologicalLimit 1 (f ∘ u) (f x)) := by
  have h : TopologicallyContinuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) := by
    constructor
    · intro hf V hv
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨U, ⟨hu, hm⟩, hi⟩ := hf x V ⟨hv, hx⟩
      exact mem_of_superset (hu.mem_nhds hm) (image_subset_iff.mp hi)
    · exact fun ho _ V hv => ⟨_, ⟨ho V hv.1, hv.2⟩, image_preimage_subset _ _⟩
  refine ⟨h, h.trans ?_, fun hf x _ => exercise_2_5_15_at (hf x)⟩
  constructor
  · exact fun ho F hc => ho Fᶜ hc
  · intro hc V ho
    have ht := hc Vᶜ (show IsOpen Vᶜᶜ from by rwa [compl_compl])
    change IsOpen (f ⁻¹' Vᶜ)ᶜ at ht
    rwa [preimage_compl, compl_compl] at ht

abbrev TopologicalPreimageTests := @exercise_2_5_15

theorem p050_l16 (f : X → Y) : TopologicallyContinuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) :=
  (exercise_2_5_15 f).1

abbrev TopologicalOpenPreimages := @p050_l16

def definition_2_5_9 (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type u} (V : ι → Set X), (∀ i, IsOpen (V i)) → univ ⊆ ⋃ i, V i →
    ∃ F : Finset ι, univ ⊆ ⋃ i ∈ F, V i
abbrev CompactTopology := definition_2_5_9

def definition_2_5_9_set (E : Set X) : Prop := CompactTopology E
abbrev TopologicallyCompact := @definition_2_5_9_set

theorem compactTopologyBridge (X : Type u) [TopologicalSpace X] :
    CompactTopology X ↔ CompactSpace X :=
  isCompact_iff_finite_subcover.symm.trans isCompact_univ_iff

theorem topCompactBridge (E : Set X) : TopologicallyCompact E ↔ IsCompact E :=
  (compactTopologyBridge E).trans isCompact_iff_compactSpace.symm

def p050_l28_disconnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧ V ∪ W = univ
abbrev DisconnectedTopology := p050_l28_disconnected

def p050_l28 (X : Type u) [TopologicalSpace X] : Prop := Nonempty X ∧ ¬ DisconnectedTopology X
abbrev ConnectedTopology := p050_l28

def p050_l29 (E : Set X) : Prop := ConnectedTopology E
abbrev TopologicallyConnected := @p050_l29

def p050_l29_disconnected (E : Set X) : Prop := DisconnectedTopology E
abbrev TopologicallyDisconnected := @p050_l29_disconnected

end Topology

section Metric

variable [MetricSpace X] [MetricSpace Y]

theorem p050_l07 (E : Set X) (U : Set E) :
    U ∈ InducedOpenFamily E ↔ RelativelyOpen dist E (Subtype.val '' U) := by
  rw [relativeOpen_eq, proposition_1_3_4_a (distLaws X)]
  simp_rw [openBridge, @eq_comm _ (Subtype.val '' U)]

abbrev MetricRelativeAgreement := @p050_l07

theorem exercise_2_5_14 (f : X → Y) :
    (∀ x, TopologicallyContinuousAt f x ↔ ContinuousAtIn dist dist f x) ∧
    (TopologicallyContinuous f ↔ ContinuousIn dist dist f) :=
  ⟨fun x => (topContinuousAtBridge f x).trans continuousAtBridge.symm,
    (topContinuousBridge f).trans continuousBridge.symm⟩

abbrev MetricTopologicalContinuity := @exercise_2_5_14
abbrev p050_l14 := @exercise_2_5_14
abbrev ContinuityAgreement := @p050_l14

end Metric

end

end Tao.Analysis2.Chapter02
