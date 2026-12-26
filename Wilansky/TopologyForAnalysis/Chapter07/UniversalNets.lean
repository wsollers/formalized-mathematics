import Wilansky.TopologyForAnalysis.Chapter07.Ultrafilters
import Wilansky.TopologyForAnalysis.Chapter07.Subsequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology
universe u v
variable {D : Type u} [Preorder D] [IsDirectedOrder D] [Nonempty D]
  {X : Type v} {net : D → X}

def problem_7_3_206_def (net : D → X) := ∀ S : Set X,
  (∀ᶠ i in atTop, net i ∈ S) ∨ ∀ᶠ i in atTop, net i ∉ S
abbrev UniversalNet := @problem_7_3_206_def

theorem problem_7_3_206 : UniversalNet net ↔
    ∃ ultra : Ultrafilter X, (ultra : Filter X) = map net atTop := by
  constructor
  · exact fun universal => decide_sets (F := map net atTop) universal
  · rintro ⟨ultra, same⟩ S
    change S ∈ map net atTop ∨ Sᶜ ∈ map net atTop
    rw [← same]
    exact ultra.mem_or_compl_mem S
abbrev UniversalExactlyWhenAssociatedFilterUltra := @problem_7_3_206

theorem problem_7_3_208_a (universal : UniversalNet net) {S : Set X}
    (often : ∃ᶠ i in atTop, net i ∈ S) : ∀ᶠ i in atTop, net i ∈ S :=
  (universal S).resolve_right often
abbrev FrequentUniversalVisitsAreEventual := @problem_7_3_208_a

theorem problem_7_3_207 {sequence : ℕ → X} (universal : UniversalNet sequence) :
    ∃ x, ∀ᶠ n in atTop, sequence n = x := by
  rcases (range sequence).finite_or_infinite with finite | infinite
  · obtain ⟨point, _, often⟩ := p143_l20 finite
    exact ⟨point, problem_7_3_208_a universal (S := {point}) often⟩
  let enumeration := Set.Infinite.natEmbedding (range sequence) infinite
  let terms : ℕ → X := Subtype.val ∘ enumeration
  have distinct : Function.Injective terms :=
    Subtype.val_injective.comp enumeration.injective
  choose indices chosen using (show ∀ k, terms k ∈ range sequence from
    fun k => (enumeration k).property)
  have injective : Function.Injective indices := fun i j same =>
    distinct ((chosen i).symm.trans ((congrArg sequence same).trans (chosen j)))
  have escape : Tendsto indices atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective.tendsto_cofinite
  let alternates := range fun k => terms (2*k)
  exfalso
  rcases universal alternates with inside | outside
  · obtain ⟨start, tail⟩ := eventually_atTop.1 (escape.eventually inside)
    obtain ⟨k, equal⟩ := tail (2*start+1) (by omega)
    have impossible := distinct (equal.trans (chosen _))
    omega
  obtain ⟨start, tail⟩ := eventually_atTop.1 (escape.eventually outside)
  exact tail (2*start) (by omega) ⟨start, (chosen _).symm⟩
abbrev UniversalSequenceStabilizes := @problem_7_3_207

theorem problem_7_3_208_b [TopologicalSpace X] (universal : UniversalNet net) {x : X}
    (cluster : NetCluster net x) : Tendsto net atTop (𝓝 x) :=
  fun _ near => problem_7_3_208_a universal ((lemma_7_1_1 _).1 cluster _ near)
abbrev UniversalNetConvergesToClusters := @problem_7_3_208_b

theorem problem_7_3_210 (net : D → X) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (subnet : I → X), Subnet net subnet ∧ UniversalNet subnet := by
  let ultra := Ultrafilter.of (map net atTop)
  obtain ⟨I, order, directed, inhabited, subnet, sub, same⟩ :=
    problem_7_3_209 (net := net) (F := (ultra : Filter X)) (Ultrafilter.of_le (map net atTop))
  exact ⟨I, order, directed, inhabited, subnet, sub, problem_7_3_206.2 ⟨ultra, same.symm⟩⟩
abbrev UniversalSubnetExists := @problem_7_3_210

theorem problem_7_3_211 [TopologicalSpace X] : CompactSpace X ↔
    ∀ (D : Type v) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
      ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
        (subnet : I → X) (x : X), Subnet net subnet ∧ Tendsto subnet atTop (𝓝 x) := by
  rw [theorem_7_1_4_net]
  constructor
  · intro clusters D order directed inhabited net
    obtain ⟨I, preorder, directedI, inhabitedI, subnet, sub, universal⟩ := problem_7_3_210 net
    obtain ⟨point, cluster⟩ := clusters I subnet
    exact ⟨I, preorder, directedI, inhabitedI, subnet, point, sub, problem_7_3_208_b universal cluster⟩
  intro selection D order directed inhabited net
  obtain ⟨I, preorder, directedI, inhabitedI, subnet, point, ⟨selector, finalMap, rfl⟩, limit⟩ :=
    selection D net
  exact ⟨point, limit.mapClusterPt.of_comp finalMap⟩
abbrev CompactByConvergentSubnets := @problem_7_3_211

end Wilansky.TopologyForAnalysis.Chapter07
