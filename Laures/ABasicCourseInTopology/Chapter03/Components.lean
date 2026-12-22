import Laures.ABasicCourseInTopology.Chapter03.Connectivity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Filter
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem corollary_3_1_7 (x : X) :
    IsGreatest {S : Set X | x ∈ S ∧ IsConnected S} (connectedComponent x) ∧
      IsClosed (connectedComponent x) :=
  ⟨⟨⟨mem_connectedComponent,isConnected_connectedComponent⟩,
    fun _ h => h.2.subset_connectedComponent h.1⟩,isClosed_connectedComponent⟩
abbrev GreatestConnectedSet := @corollary_3_1_7

abbrev definition_3_1_8 (x : X) := connectedComponent x
abbrev ComponentAt := @definition_3_1_8

theorem p053_l19 (q : ℝ) (hq : Irrational q) :
    ∃ f : ℚ → Bool, Continuous f ∧
      (∀ r : ℚ, (r : ℝ) < q → f r = false) ∧ (∀ r : ℚ, q < (r : ℝ) → f r = true) := by
  let U := {r : ℚ | q < (r : ℝ)}
  have e : U = {r : ℚ | q ≤ (r : ℝ)} := by
    ext r
    change q < (r : ℝ) ↔ q ≤ (r : ℝ)
    exact ⟨fun h => le_of_lt h,fun h => lt_of_le_of_ne h (fun he => hq ⟨r,he.symm⟩)⟩
  have hc : IsClosed U := by
    rw [e]
    exact isClosed_le continuous_const Rat.continuous_coe_real
  exact ⟨U.boolIndicator,(continuous_boolIndicator_iff_isClopen _).mpr
    ⟨hc,isOpen_lt continuous_const Rat.continuous_coe_real⟩,
    fun r h => (U.notMem_iff_boolIndicator r).mp (not_lt.mpr h.le),
    fun r h => (U.mem_iff_boolIndicator r).mp h⟩
abbrev IrrationalCut := p053_l19

theorem example_3_1_9 (r : ℚ) : connectedComponent r = {r} :=
  connectedComponent_eq_singleton r
abbrev RationalComponents := example_3_1_9

theorem p053_l25 : TotallyDisconnectedSpace X ↔ ∀ x : X, connectedComponent x = {x} :=
  totallyDisconnectedSpace_iff_connectedComponent_singleton
abbrev SingletonComponents := @p053_l25

abbrev ComponentSum (X : Type*) [TopologicalSpace X] :=
  Σ c : ConnectedComponents X, {x : X // ConnectedComponents.mk x = c}

theorem p053_l27 : ¬ DiscreteTopology ℚ ∧ ¬ Nonempty (ComponentSum ℚ ≃ₜ ℚ) := by
  have nd : ¬ DiscreteTopology ℚ := by
    intro hd
    haveI : Subsingleton ℚ := DenselyOrdered.subsingleton_of_discreteTopology
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  refine ⟨nd, ?_⟩
  rintro ⟨e⟩
  haveI (c : ConnectedComponents ℚ) : Subsingleton {x : ℚ // ConnectedComponents.mk x = c} :=
    ⟨fun x y => Subtype.ext (by
      have h := ConnectedComponents.coe_eq_coe'.mp (x.property.trans y.property.symm)
      rwa [example_3_1_9,mem_singleton_iff] at h)⟩
  exact nd (e.discreteTopology_iff.mp (by unfold ComponentSum; infer_instance))
abbrev RationalsNotComponentSum := p053_l27

theorem p053_l32 [Finite (ConnectedComponents X)] : ∀ x : X, IsOpen (connectedComponent x) := by
  apply ConnectedComponents.discreteTopology_iff.mp
  apply DiscreteTopology.of_finite_of_isClosed_singleton
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  apply ConnectedComponents.isQuotientMap_coe.isCoinducing.isClosed_preimage.mp
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent
abbrev FiniteComponentsOpen := @p053_l32

def corollary_3_1_10 [Finite (ConnectedComponents X)] : ComponentSum X ≃ₜ X := by
  haveI : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.mpr p053_l32
  exact (Equiv.sigmaFiberEquiv (ConnectedComponents.mk : X → ConnectedComponents X)).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ => continuous_subtype_val)
    (isOpenMap_sigma.mpr fun c =>
      ((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe).isOpenMap_subtype_val)
abbrev FiniteComponentSplitting := @corollary_3_1_10

theorem figure_3_2 [ConnectedSpace X] [ConnectedSpace Y] (x u : X) (y v : Y) :
    let S := (univ ×ˢ {v}) ∪ ({x} ×ˢ univ)
    IsConnected S ∧ (x,y) ∈ S ∧ (u,v) ∈ S ∧ (u,v) ∈ connectedComponent (x,y) := by
  intro S
  have hs : IsConnected S := IsConnected.union ⟨(x,v),⟨trivial,rfl⟩,⟨rfl,trivial⟩⟩
    (isConnected_univ.prod isConnected_singleton) (isConnected_singleton.prod isConnected_univ)
  have ha : (x,y) ∈ S := Or.inr ⟨rfl,trivial⟩
  have hb : (u,v) ∈ S := Or.inl ⟨trivial,rfl⟩
  exact ⟨hs,ha,hb,hs.subset_connectedComponent ha hb⟩
abbrev ConnectedCross := @figure_3_2

theorem corollary_3_1_11 : ConnectedSpace (X × Y) ↔ ConnectedSpace X ∧ ConnectedSpace Y := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩⟩ := h.toNonempty
    exact ⟨corollary_3_1_5 Prod.fst continuous_fst (fun a => ⟨(a,y),rfl⟩),
      corollary_3_1_5 Prod.snd continuous_snd (fun b => ⟨(x,b),rfl⟩)⟩
  · rintro ⟨hx,hy⟩
    infer_instance
abbrev ConnectedProduct := @corollary_3_1_11

theorem p054_l29 : LocallyConnectedSpace X ↔
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsConnected V ∧ V ⊆ U := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  constructor
  · intro h x U hU
    obtain ⟨V,hV,hc,hsub⟩ := h x U hU
    exact ⟨V,hV,⟨⟨x,mem_of_mem_nhds hV⟩,hc⟩,hsub⟩
  · intro h x U hU
    obtain ⟨V,hV,hc,hsub⟩ := h x U hU
    exact ⟨V,hV,hc.2,hsub⟩
abbrev ConnectedNeighborhoods := @p054_l29

theorem p054_l30 : LocallyConnectedSpace ↥({0}ᶜ : Set ℝ) ∧ ¬ IsConnected ({0}ᶜ : Set ℝ) := by
  refine ⟨isClosed_singleton.isOpen_compl.locallyConnectedSpace, fun h => ?_⟩
  have h0 := h.2.Icc_subset (show (-1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by simp)
    (show (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by simp) (show 0 ∈ Icc (-1 : ℝ) 1 by norm_num)
  exact h0 rfl
abbrev PuncturedLine := p054_l30

theorem p054_l34 [LocallyConnectedSpace X] (x : X) : IsOpen (connectedComponent x) :=
  isOpen_connectedComponent
abbrev LocalConnectivityOpensComponents := @p054_l34

end Laures.ABasicCourseInTopology.Chapter03
