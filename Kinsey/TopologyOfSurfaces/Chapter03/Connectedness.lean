import Kinsey.TopologyOfSurfaces.Chapter03.Examples
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Filter Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem definition_3_14 (X : Type*) [TopologicalSpace X] :
    PreconnectedSpace X ↔ ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = univ := by
  rw [preconnectedSpace_iff_univ]
  constructor
  · rintro h ⟨U,V,hu,hv,⟨x,hx⟩,⟨y,hy⟩,hd,e⟩
    obtain ⟨z,_,hz,kz⟩ := h U V hu hv (by rw [e]) ⟨x,trivial,hx⟩ ⟨y,trivial,hy⟩
    exact disjoint_left.mp hd hz kz
  · rintro h U V hu hv hc ⟨x,_,hx⟩ ⟨y,_,hy⟩
    by_contra hn
    exact h ⟨U,V,hu,hv,⟨x,hx⟩,⟨y,hy⟩,disjoint_left.mpr fun z hz kz =>
      hn ⟨z,trivial,hz,kz⟩,univ_subset_iff.mp hc⟩
abbrev NoDisjointOpenDivision := definition_3_14

theorem p049_l06 :
    IsPreconnected (Ico (0 : ℝ) 1) ∧ ¬ @IsPreconnected ℝ lowerLine (Ico 0 1) := by
  refine ⟨isPreconnected_Ico,fun h => ?_⟩
  have a : (0 : ℝ) < 1/2 := by norm_num
  have b : (1/2 : ℝ) < 1 := by norm_num
  obtain ⟨z,_,hz,kz⟩ := h _ _ (lower_open a) (lower_open b)
    (fun x hx => (lt_or_ge x (1/2)).imp (fun e => ⟨hx.1,e⟩) (fun e => ⟨e,hx.2⟩))
    ⟨0,⟨le_rfl,zero_lt_one⟩,le_rfl,a⟩ ⟨1/2,⟨a.le,b⟩,le_rfl,b⟩
  exact (not_lt.mpr kz.1) hz.2
abbrev HalfIntervalChangesConnectedness := p049_l06

theorem exercise_3_11_counterexample (X : Type*) [TopologicalSpace X] [Nonempty X]
    [DiscreteTopology X] :
    IsPreconnected (∅ : Set X) ∧ ¬ ∃ x : X, (∅ : Set X) = {x} :=
  ⟨isPreconnected_empty,by simp⟩
abbrev EmptyDiscreteSetException := exercise_3_11_counterexample

theorem exercise_3_11_corrected [Nonempty X] [DiscreteTopology X] (S : Set X) :
    (IsPreconnected S ↔ S.Subsingleton) ∧
    -- nonemptiness added because of Errata Kinsey-002
    (S.Nonempty → (IsPreconnected S ↔ ∃ x, S = {x})) := by
  refine ⟨⟨fun h => h.subsingleton, fun h => h.isPreconnected⟩, ?_⟩
  rintro ⟨x,hx⟩
  constructor
  · intro h
    exact ⟨x,Subset.antisymm (fun _ hy => h.subsingleton hy hx) (singleton_subset_iff.mpr hx)⟩
  · rintro ⟨x,rfl⟩
    exact isPreconnected_singleton
abbrev NonemptyDiscreteConnectedSets := @exercise_3_11_corrected

theorem exercise_3_12 [Nonempty X] [IndiscreteTopology X] (S : Set X) : IsPreconnected S := by
  rintro U V hu hv _ ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
  have h := ((IndiscreteTopology.isOpen_iff _).mp hv).resolve_left (nonempty_iff_ne_empty.mp ⟨y,hyv⟩)
  exact ⟨x,hx,hxu,h.symm ▸ mem_univ x⟩
abbrev IndiscreteSubsetsConnected := @exercise_3_12

def toothX (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def spine : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {0}
def tooth (n : ℕ) : Set (ℝ × ℝ) := {toothX n} ×ˢ Icc (0 : ℝ) 1
def comb := ⋃ n, spine ∪ tooth n
def figure_3_3 : Set (ℝ × ℝ) := insert (0,1) comb
abbrev FleaAndComb := figure_3_3

theorem exercise_3_13 : IsConnected figure_3_3 := by
  have hs : IsPreconnected spine := isPreconnected_Icc.prod isPreconnected_singleton
  have hc : IsPreconnected comb := by
    apply isPreconnected_iUnion
    · exact ⟨(0,0), mem_iInter.mpr fun _ => Or.inl ⟨⟨le_rfl,zero_le_one⟩,rfl⟩⟩
    · intro n
      have hv : toothX n ∈ Icc (0 : ℝ) 1 := by
        unfold toothX
        exact ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
          (by simp)⟩
      exact hs.union (toothX n,0) ⟨hv,rfl⟩ ⟨rfl,le_rfl,zero_le_one⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
  have ht : Tendsto (fun n => (toothX n,(1 : ℝ))) atTop (𝓝 (0,1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have hl : ((0,1) : ℝ × ℝ) ∈ closure comb :=
    mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
      mem_iUnion.mpr ⟨n,Or.inr ⟨rfl,zero_le_one,le_rfl⟩⟩)
  exact ⟨⟨(0,1),mem_insert _ _⟩, hc.subset_closure (subset_insert _ _)
    (insert_subset hl subset_closure)⟩
abbrev CombWithLimitPointConnected := exercise_3_13

theorem theorem_3_15 [PreconnectedSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : PreconnectedSpace Y :=
  preconnectedSpace_iff_univ.mpr (hs.range_eq ▸ isPreconnected_range hf)
abbrev ContinuousOntoPreservesConnectedness := @theorem_3_15

theorem exercise_3_14 [PreconnectedSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : PreconnectedSpace Y := theorem_3_15 hf hs
abbrev ConnectedQuotientOfContinuousMap := @exercise_3_14

theorem p049_l23 (e : X ≃ₜ Y) : PreconnectedSpace X ↔ PreconnectedSpace Y :=
  ⟨fun h => by letI := h; exact theorem_3_15 e.continuous e.surjective,
   fun h => by letI := h; exact theorem_3_15 e.symm.continuous e.symm.surjective⟩
abbrev PreconnectedHomeomorphismInvariant := @p049_l23

end
end Kinsey.TopologyOfSurfaces.Chapter03
