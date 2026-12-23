import Wilansky.TopologyForAnalysis.Chapter04.RegularOpens
import Wilansky.TopologyForAnalysis.Chapter03.Duplication
import Wilansky.TopologyForAnalysis.Chapter03.NetProblems
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
universe u
variable {X : Type u} [topology : TopologicalSpace X]

def interiorForcesOpen (X : Type*) [TopologicalSpace X] :=
  ∀ A : Set X, (interior A).Nonempty → IsOpen A
theorem problem_4_1_116_a : @interiorForcesOpen ℕ .cofinite ∧ @T1Space ℕ .cofinite ∧
    ¬ @T2Space ℕ .cofinite := by
  letI : TopologicalSpace ℕ := .cofinite
  exact ⟨fun A inhabited _ =>
    (show IsOpen (interior A) from isOpen_interior) inhabited |>.subset
      (compl_subset_compl.mpr interior_subset),p067_l08 ℕ,p067_l26 ℕ⟩
abbrev CofiniteInteriorOpenness := problem_4_1_116_a

theorem problem_4_1_116_b [T2Space X] (law : interiorForcesOpen X) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.2
  intro x
  by_cases unique : ∀ y : X, y = x
  · rw [show ({x} : Set X) = univ from eq_univ_of_forall unique]; exact isOpen_univ
  obtain ⟨y,different⟩ := not_forall.mp unique
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
  have opened := law (insert x U) ⟨y,interior_maximal (subset_insert x U) left first⟩
  have equal : insert x U ∩ V = {x} := by
    ext z
    exact ⟨fun member => member.1.resolve_right (fun inside => disjoint_left.1 apart inside member.2),
      fun equal => by rw [mem_singleton_iff.1 equal]; exact ⟨.inl rfl,second⟩⟩
  rw [← equal]; exact opened.inter right
abbrev HausdorffInteriorOpennessDiscrete := @problem_4_1_116_b

def p071_l18 (X : Type*) [TopologicalSpace X] :=
  ∀ (sequence : Sequence X) (x y : X), SequenceLimit sequence x → SequenceLimit sequence y → x = y
abbrev UniqueSequences := @p071_l18

theorem problem_4_1_117_a [T2Space X] : UniqueSequences X :=
  fun _ _ _ first second => tendsto_nhds_unique first second
abbrev HausdorffSequenceUniqueness := @problem_4_1_117_a
theorem problem_4_1_117_b (unique : UniqueSequences X) : T1Space X := by
  apply t1Space_iff_specializes_imp_eq.2
  intro x y follows
  exact unique (fun _ => x) x y tendsto_const_nhds
    (tendsto_const_nhds.mono_right (specializes_iff_nhds.1 follows))
abbrev UniqueSequencesSeparatePoints := @problem_4_1_117_b
theorem problem_4_1_117_c : @T1Space ℕ .cofinite ∧ ¬ @UniqueSequences ℕ .cofinite :=
  ⟨p067_l08 ℕ,fun unique => zero_ne_one (unique id 0 1
    (problem_3_1_102 Function.injective_id 0) (problem_3_1_102 Function.injective_id 1))⟩
abbrev CofiniteManySequenceLimits := problem_4_1_117_c
theorem problem_4_1_117_d (Y : Type*) [Uncountable Y] :
    @UniqueSequences Y (CocountableTopology Y) ∧ ¬ @T2Space Y (CocountableTopology Y) := by
  letI := CocountableTopology Y
  constructor
  · intro sequence x y first second
    obtain ⟨n,left,right⟩ := (((example_3_1_3_a sequence x).1 first).and
      ((example_3_1_3_a sequence y).1 second)).exists
    exact left.symm.trans right
  · intro separated
    obtain ⟨x,y,different⟩ := exists_pair_ne Y
    obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
    obtain ⟨z,inside,other⟩ := cocountableMeet left right ⟨x,first⟩ ⟨y,second⟩
    exact disjoint_left.1 apart inside other
abbrev CocountableUniqueWithoutHausdorff := problem_4_1_117_d
theorem problem_4_1_117_e [FirstCountableTopology X] (unique : UniqueSequences X) : T2Space X := by
  apply t2Space_iff_disjoint_nhds.2
  intro x y different
  by_contra intersect
  haveI : NeBot (𝓝 x ⊓ 𝓝 y) := ⟨fun empty => intersect (_root_.disjoint_iff.2 empty)⟩
  obtain ⟨sequence,limit⟩ := Filter.exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
  exact different (unique sequence x y (limit.mono_right inf_le_left) (limit.mono_right inf_le_right))
abbrev FirstCountableUniqueHausdorff := @problem_4_1_117_e

theorem problem_4_1_118_a [T1Space X] (x : X) : @T1Space (Option X) (DuplicatedPointTopology x) := by
  letI : TopologicalSpace (Option X) := DuplicatedPointTopology x
  refine ⟨fun point => ?_⟩
  apply isOpen_compl_iff.mp
  rw [p055_l52]
  cases point with
  | none =>
    refine .inl ⟨by simp,?_⟩
    rw [show some ⁻¹' ({none}ᶜ : Set (Option X)) = univ by ext z; simp]
    exact isOpen_univ
  | some y =>
    right
    rw [show some ⁻¹' ({some y}ᶜ : Set (Option X)) = {y}ᶜ by ext z; simp]
    by_cases same : x = y
    · subst y
      rw [show insert x ({x}ᶜ : Set X) = univ by ext z; simp <;> tauto]
      exact isOpen_univ
    · rw [insert_eq_of_mem (show x ∈ ({y}ᶜ : Set X) from same)]
      exact isOpen_compl_singleton
abbrev DuplicationPreservesClosedPoints := @problem_4_1_118_a

theorem problem_4_1_118_b (x : X) (nonisolated : ¬ IsolatedPoint x) :
    ¬ @T2Space (Option X) (DuplicatedPointTopology x) := by
  letI := DuplicatedPointTopology x
  intro separated
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation (show some x ≠ none by simp)
  obtain ⟨z,inside,other⟩ := problem_3_2_110_b x nonisolated left right first second
  exact disjoint_left.1 apart inside other
abbrev DuplicationFailsHausdorff := @problem_4_1_118_b

def p071_l23 (X : Type*) [TopologicalSpace X] := ∃! x : X, ¬ IsolatedPoint x
abbrev AlmostDiscrete := @p071_l23
theorem problem_4_1_119 (almost : AlmostDiscrete X) : NormalSpace X := by
  obtain ⟨x,nonisolated,unique⟩ := almost
  have opened {A : Set X} (absent : x ∉ A) : IsOpen A := by
    apply isOpen_iff_forall_mem_open.2
    intro y inside
    have isolated : IsolatedPoint y := by
      by_contra failure
      exact absent (unique y failure ▸ inside)
    exact ⟨{y},singleton_subset_iff.2 inside,isolated,rfl⟩
  constructor
  intro A B left right apart
  by_cases inside : x ∈ A
  · exact ⟨Bᶜ,B,right.isOpen_compl,opened (disjoint_left.1 apart inside),
      fun _ member => disjoint_left.1 apart member,Subset.rfl,disjoint_compl_left⟩
  · exact ⟨A,Aᶜ,opened inside,left.isOpen_compl,Subset.rfl,
      fun _ member => disjoint_left.1 apart.symm member,disjoint_compl_right⟩
abbrev AlmostDiscreteNormal := @problem_4_1_119

theorem problem_4_1_120_a : Hereditary (@FirstCountableTopology.{u}) := by
  intro X topology countable S; infer_instance
abbrev HereditaryFirstCountability := problem_4_1_120_a
theorem problem_4_1_120_b : ¬ Hereditary.{u} (fun X [TopologicalSpace X] => ¬ FirstCountableTopology X) := by
  intro hereditary
  let Y := ULift.{u} ℝ
  letI := CocountableTopology Y
  let singleton : Set Y := {ULift.up (0 : ℝ)}
  exact hereditary Y (problem_3_1_10 Y).2.2 singleton (example_3_1_4 (X := ↥singleton))
abbrev FailureOfFirstCountabilityNotHereditary := problem_4_1_120_b

theorem problem_4_1_121 [T1Space X] (other : TopologicalSpace X)
    (agree : ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
      (∃ x, Tendsto net atTop (@nhds X topology x)) ↔ ∃ x, Tendsto net atTop (@nhds X other x)) :
    topology = other := by
  letI : TopologicalSpace X := topology
  have same (F : Filter X) [F.NeBot] :
      (∃ x, F ≤ 𝓝 x) ↔ ∃ x, F ≤ @nhds X other x := by
    obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 F)
    simpa only [Tendsto,canonicalMap F] using agree (CanonicalIndex F.sets) CanonicalNet
  have finer : other ≤ topology := by
    apply (le_iff_nhds _ _).2
    intro x
    let F := @nhds X other x
    haveI : F.NeBot := @nhds_neBot X other x
    obtain ⟨y,limit⟩ := (same F).2 ⟨x,le_rfl⟩
    have equal : x = y := pure_le_nhds_iff.1 ((@pure_le_nhds X other x).trans limit)
    subst y
    exact limit
  apply le_antisymm _ finer
  apply (le_iff_nhds _ _).2
  intro x
  obtain ⟨y,limit⟩ := (same (𝓝 x)).1 ⟨x,le_rfl⟩
  have equal : x = y := nhds_le_nhds_iff.1 (limit.trans (nhds_mono finer))
  subst y
  exact limit
abbrev UnnamedNetConvergenceDeterminesTOne := @problem_4_1_121

theorem problem_4_1_122 [NormalSpace X] {n : ℕ} {cover : Fin n → Set X}
    (opened : ∀ i, IsOpen (cover i)) (covers : ⋃ i, cover i = univ) :
    ∃ smaller : Fin n → Set X, iUnion smaller = univ ∧ (∀ i, IsOpen (smaller i)) ∧
      ∀ i, closure (smaller i) ⊆ cover i :=
  exists_iUnion_eq_closure_subset opened (fun _ => Set.toFinite _) covers
abbrev FiniteOpenCoverShrinking := @problem_4_1_122

theorem problem_4_1_122_hint [NormalSpace X] {U rest : Set X}
    (opened : IsOpen U) (others : IsOpen rest) (cover : U ∪ rest = univ) :
    ∃ V, IsOpen V ∧ closure V ⊆ U ∧ V ∪ rest = univ := by
  have inside : restᶜ ⊆ U := by
    intro x outside
    exact (show x ∈ U ∪ rest by rw [cover]; trivial).resolve_right outside
  obtain ⟨V,openV,contains,smaller⟩ :=
    normal_exists_closure_subset others.isClosed_compl opened inside
  exact ⟨V,openV,smaller,eq_univ_of_forall fun x =>
    or_iff_not_imp_right.2 fun absent => contains absent⟩
abbrev ShrinkOneCoverMember := @problem_4_1_122_hint

end Wilansky.TopologyForAnalysis.Chapter04
