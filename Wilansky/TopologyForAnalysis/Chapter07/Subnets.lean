import Wilansky.TopologyForAnalysis.Chapter07.FilterTests
import Wilansky.TopologyForAnalysis.Chapter03.Chains
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Chapter03 Chapter04
universe u v
variable {A : Type u} {B : Type*} [Preorder A] [Preorder B] [Nonempty A] [Nonempty B]
  [IsDirectedOrder A] [IsDirectedOrder B] {X : Type v} {net : A → X}

def problem_7_1_204_def (net : A → X) (subnet : B → X) :=
  ∃ selector : B → A, Finalizing selector ∧ subnet = net ∘ selector
abbrev Subnet := @problem_7_1_204_def

theorem problem_7_1_204 (sequence : ℕ → X) {indices : ℕ → ℕ} (increasing : StrictMono indices) :
    Subnet sequence (sequence ∘ indices) := ⟨indices, increasing.tendsto_atTop, rfl⟩
abbrev SubsequenceIsSubnet := @problem_7_1_204

theorem problem_7_1_205 (sequence : ℕ → X) :
    Subnet sequence (fun t : ℝ => sequence ⌊t⌋₊) ∧ ¬ Countable ℝ :=
  ⟨⟨_, tendsto_nat_floor_atTop, rfl⟩, not_countable⟩
abbrev UncountablyIndexedSubnet := @problem_7_1_205

theorem problem_7_3_209 {F : Filter X} [F.NeBot] (refines : F ≤ map net atTop) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (subnet : I → X), Subnet net subnet ∧ map subnet atTop = F := by
  let source := (atTop : Filter A) ⊓ comap net F
  have recovers : map net source = F := by
    unfold source
    rw [Filter.push_pull, inf_eq_right.2 refines]
  haveI : source.NeBot := ⟨fun collapse =>
    (show F.NeBot from inferInstance).ne (by rw [← recovers, collapse, map_bot])⟩
  obtain ⟨inhabited, directed⟩ := example_3_4_6_a (p052_l50 source)
  let selector := CanonicalNet (B := source.sets)
  have exactFilter : map selector atTop = source := canonicalMap source
  refine ⟨CanonicalIndex source.sets, inferInstance, directed, inhabited, net ∘ selector,
    ⟨selector, exactFilter.le.trans inf_le_left, rfl⟩, ?_⟩
  rw [← Filter.map_map, exactFilter, recovers]
abbrev RealizeRefinementBySubnet := @problem_7_3_209

variable [TopologicalSpace X] {x : X}

theorem problem_7_1_206 {subnet : B → X} (sub : Subnet net subnet)
    (limit : Tendsto net atTop (𝓝 x)) : Tendsto subnet atTop (𝓝 x) := by
  obtain ⟨selector, finalMap, rfl⟩ := sub
  exact limit.comp finalMap
abbrev SubnetRetainsLimit := @problem_7_1_206

theorem problem_7_1_207 (cluster : NetCluster net x) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (subnet : I → X), Subnet net subnet ∧ Tendsto subnet atTop (𝓝 x) := by
  obtain ⟨G, proper, finer, limit⟩ := problem_7_1_10.1 cluster
  obtain ⟨I, order, directed, inhabited, subnet, sub, recovers⟩ := problem_7_3_209 finer
  exact ⟨I, order, directed, inhabited, subnet, sub, recovers.le.trans limit⟩
abbrev ClusterIsSubnetLimit := @problem_7_1_207

theorem problem_7_1_208_forward {J : Type*} {spaces : J → Type*}
    [∀ j, TopologicalSpace (spaces j)] (terms : A → ∀ j, spaces j) (point : ∀ j, spaces j)
    (cluster : NetCluster terms point) :
    ∀ j, NetCluster (fun index => terms index j) (point j) :=
  fun j => problem_7_1_9_net (continuous_apply j) cluster
abbrev ProductClustersProject := @problem_7_1_208_forward

theorem problem_7_1_208_reverse :
    ∃ terms : ℕ → Bool → Bool, (∀ j, NetCluster (fun n => terms n j) false) ∧
      ¬ NetCluster terms (fun _ => false) := by
  let terms := fun (n : ℕ) (j : Bool) => if Even n then j else !j
  refine ⟨terms, fun j => ?_, fun cluster => ?_⟩
  · apply (lemma_7_1_1 _).2
    intro U near
    apply frequently_atTop.2
    intro start
    cases j
    · exact ⟨2*start, by omega, by simpa [terms] using mem_of_mem_nhds near⟩
    · exact ⟨2*start+1, by omega, by simpa [terms, Nat.not_even_iff_odd.2
        (show Odd (2*start+1) from ⟨start,rfl⟩)] using mem_of_mem_nhds near⟩
  obtain ⟨n, same⟩ := ((lemma_7_1_1 terms).1 cluster _
    ((isOpen_discrete {(fun _ : Bool => false)}).mem_nhds rfl)).exists
  have left := congrFun (show terms n = _ from same) false
  have right := congrFun (show terms n = _ from same) true
  by_cases parity : Even n <;> simp [terms, parity] at left right
abbrev ProjectedClustersDoNotAssemble := problem_7_1_208_reverse

end Wilansky.TopologyForAnalysis.Chapter07
