import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology
universe u v

def p050_l03 (P : ∀ Z : Type u, [TopologicalSpace Z] → Prop) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → (P X ↔ P Y)
abbrev TopologicalProperty := @p050_l03

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def definition_3_1_1 (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B],
    Nonempty A → Nonempty B → ¬ Nonempty (X ≃ₜ A ⊕ B)
abbrev ConnectedBySums := @definition_3_1_1

def p051_l04 {s : Set X} (h : IsClopen s) : (s ⊕ ↥(sᶜ : Set X)) ≃ₜ X := by
  classical
  exact (Equiv.Set.sumCompl s).toHomeomorphOfContinuousOpen
    (continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩)
    (isOpenMap_sum.mpr ⟨h.isOpen.isOpenMap_subtype_val, h.isClosed.isOpen_compl.isOpenMap_subtype_val⟩)
abbrev ClopenSplitting := @p051_l04

theorem p051_l06 {s : Set X} (h : IsClopen s) (U : Set X) :
    IsOpen U ↔ IsOpen (U ∩ s) ∧ IsOpen (U ∩ sᶜ) := by
  refine ⟨fun hU => ⟨hU.inter h.isOpen, hU.inter h.isClosed.isOpen_compl⟩, ?_⟩
  rintro ⟨a,b⟩
  simpa [← inter_union_distrib_left] using a.union b
abbrev OpenOnBothPieces := @p051_l06

theorem sums_iff : ConnectedBySums X ↔ ConnectedSpace X := by
  constructor
  · rintro ⟨hX,h⟩
    refine connectedSpace_iff_clopen.mpr ⟨hX,fun s hs => ?_⟩
    rcases s.eq_empty_or_nonempty with e|h₁
    · exact Or.inl e
    right
    by_contra h₂
    have hc : (sᶜ : Set X).Nonempty := by simpa [Set.nonempty_iff_ne_empty] using h₂
    exact h s (↥(sᶜ : Set X)) h₁.to_subtype hc.to_subtype ⟨(p051_l04 hs).symm⟩
  · intro h
    refine ⟨h.toNonempty, ?_⟩
    rintro A B tA tB ⟨a⟩ ⟨b⟩ ⟨e⟩
    haveI := e.connectedSpace_iff.mp h
    have hu : range (Sum.inl : A → A ⊕ B) = univ :=
      isClopen_range_inl.eq_univ ⟨_,a,rfl⟩
    have hm : Sum.inr b ∈ range (Sum.inl : A → A ⊕ B) := hu.symm ▸ mem_univ _
    obtain ⟨z,hz⟩ := hm
    cases hz

def DiscreteTest (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D] (f : X → D),
    Continuous f → ∀ x y, f x = f y

theorem p051_l09 [PreconnectedSpace X] [DiscreteTopology Y] (f : X → Y)
    (hf : Continuous f) (x y : X) : f x = f y :=
  TotallyDisconnectedSpace.eq_of_continuous f hf x y
abbrev ConstantIntoDiscrete := @p051_l09

theorem p051_l13 :
    ∃ f : X ⊕ Y → Bool, Continuous f ∧
      (∀ x, f (.inl x) = true) ∧ (∀ y, f (.inr y) = false) :=
  ⟨Sum.elim (fun _ => true) (fun _ => false),
    continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩,fun _ => rfl,fun _ => rfl⟩
abbrev SignOnSummands := @p051_l13

theorem theorem_3_1_2_counterexample :
    ¬ ConnectedBySums Empty ∧ (∀ s : Set Empty, IsClopen s → s = ∅ ∨ s = univ) ∧
      DiscreteTest Empty ∧ (∀ f : Empty → Bool, Continuous f → ∀ x y, f x = f y) :=
  ⟨fun h => h.1.elim nofun,fun s _ => Or.inl (eq_empty_of_forall_notMem fun x => Empty.elim x),
    by intro D _ _ f hf x; exact Empty.elim x, fun _ _ x => Empty.elim x⟩
abbrev EmptyPassesAllTests := theorem_3_1_2_counterexample

-- `[Nonempty X]` added because of Errata Laures-003.
theorem theorem_3_1_2_corrected [Nonempty X] :
    (ConnectedBySums X ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ) ∧
    (ConnectedBySums X ↔ DiscreteTest X) ∧
    (ConnectedBySums X ↔ ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y) := by
  have h : ConnectedBySums X ↔ PreconnectedSpace X :=
    sums_iff.trans ⟨fun h => h.toPreconnectedSpace,
      fun h => { toPreconnectedSpace := h, toNonempty := inferInstance }⟩
  refine ⟨h.trans preconnectedSpace_iff_clopen, h.trans ⟨?_,?_⟩, h.trans ⟨?_,?_⟩⟩
  · intro hc D _ _ f hf
    exact p051_l09 f hf
  · exact fun hd => preconnectedSpace_of_forall_constant (hd Bool)
  · exact fun _ f hf => p051_l09 f hf
  · exact preconnectedSpace_of_forall_constant
abbrev TestsForConnectedness := @theorem_3_1_2_corrected

theorem p051_l18 : TopologicalProperty ConnectedSpace :=
  fun e => e.connectedSpace_iff
abbrev ConnectivityInvariant := @p051_l18

abbrev p051_l21 (I : Set ℝ) := I.OrdConnected
abbrev RealInterval := p051_l21

theorem example_3_1_3_counterexample :
    RealInterval ∅ ∧ ¬ IsConnected (∅ : Set ℝ) :=
  ⟨isPreconnected_empty.ordConnected, fun h => not_nonempty_empty h.1⟩
abbrev EmptyInterval := example_3_1_3_counterexample

-- `I.Nonempty` added because of Errata Laures-003.
theorem example_3_1_3_corrected (I : Set ℝ) :
    IsConnected I ↔ I.Nonempty ∧ RealInterval I :=
  and_congr_right fun _ => isPreconnected_iff_ordConnected
abbrev ConnectedRealSets := example_3_1_3_corrected

theorem p051_l26 {I : Set ℝ} (h : ¬ RealInterval I) :
    ∃ f : I → Bool, Continuous f ∧ ∃ x y, f x ≠ f y := by
  by_contra! e
  exact h (isPreconnected_iff_preconnectedSpace.mpr
    (preconnectedSpace_of_forall_constant e)).ordConnected
abbrev NonintervalWitness := @p051_l26

theorem corollary_3_1_5 [ConnectedSpace X] (f : X → Y) (hf : Continuous f)
    (hs : Function.Surjective f) : ConnectedSpace Y := hs.connectedSpace hf
abbrev ContinuousSurjectiveImage := @corollary_3_1_5

theorem p052_l10 {I : Set ℝ} (hI : RealInterval I) {f : I → ℝ} (hf : Continuous f) :
    RealInterval (range f) := by
  haveI := Subtype.preconnectedSpace hI.isPreconnected
  exact (isPreconnected_range hf).ordConnected
abbrev IntervalImage := @p052_l10

theorem corollary_3_1_6_counterexample :
    ∃ Z : Empty → Set ℝ, (∀ i, IsConnected (Z i)) ∧
      (∀ i j, (Z i ∩ Z j).Nonempty) ∧ ¬ IsConnected (⋃ i, Z i) :=
  ⟨fun _ => univ,fun i => Empty.elim i,fun i => Empty.elim i,by
    simpa using example_3_1_3_counterexample.2⟩
abbrev EmptyUnion := corollary_3_1_6_counterexample

-- `[Nonempty ι]` added because of Errata Laures-003.
theorem corollary_3_1_6_corrected {ι : Type*} [Nonempty ι] (Z : ι → Set X)
    (hZ : ∀ i, IsConnected (Z i)) (hi : Pairwise fun i j => (Z i ∩ Z j).Nonempty) :
    IsConnected (⋃ i, Z i) := by
  apply IsConnected.iUnion_of_reflTransGen hZ
  intro i j
  by_cases h : i = j
  · subst j; exact .refl
  · exact .single (hi h)
abbrev PairwiseMeetingUnion := @corollary_3_1_6_corrected

end Laures.ABasicCourseInTopology.Chapter03
