import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples
import Wilansky.TopologyForAnalysis.Chapter05.TangentDisks
import Wilansky.TopologyForAnalysis.Chapter10.Refinements

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter10

-- A tip sees the tail of its own branch. All the numbered nodes are isolated.
inductive Psi {ι : Type} (s : ι → Set ℕ) where
  | tip : ι → Psi s
  | node : ℕ → Psi s

namespace Psi
variable {ι : Type} {s : ι → Set ℕ}

instance : TopologicalSpace (Psi s) where
  IsOpen U := ∀ i, tip i ∈ U → ∀ᶠ n in atTop, n ∈ s i → node n ∈ U
  isOpen_univ _ _ := Eventually.of_forall fun _ _ => trivial
  isOpen_inter _ _ left right i member :=
    ((left i member.1).and (right i member.2)).mono fun _ both hit =>
      ⟨both.1 hit,both.2 hit⟩
  isOpen_sUnion _ opened i member := by
    obtain ⟨U,belongs,hit⟩ := member
    exact (opened U belongs i hit).mono fun _ inside adjacent =>
      subset_sUnion_of_mem belongs (inside adjacent)

instance : T1Space (Psi s) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  intro i _
  cases x with
  | tip j => exact Eventually.of_forall fun _ _ same => by cases same
  | node k => exact (eventually_gt_atTop k).mono fun _ later _ same =>
      later.ne' (node.inj same)

theorem isolated (n : ℕ) : IsOpen ({node n} : Set (Psi s)) := by
  intro _ impossible
  cases impossible

def tailSet (s : ι → Set ℕ) (i : ι) (k : ℕ) : Set (Psi s) :=
  insert (tip i) (node '' (s i ∩ Ici k))

theorem tailOpen (s : ι → Set ℕ) (i : ι) (k : ℕ) : IsOpen (tailSet s i k) := by
  rintro j (same | ⟨_,_,impossible⟩)
  · rw [tip.inj same]
    exact (eventually_ge_atTop k).mono fun n later hit => .inr ⟨n,⟨hit,later⟩,rfl⟩
  · cases impossible

theorem tailInside {i : ι} {U : Set (Psi s)} (near : U ∈ 𝓝 (tip i)) :
    ∃ k, tailSet s i k ⊆ U := by
  obtain ⟨V,inside,opened,hit⟩ := mem_nhds_iff.mp near
  obtain ⟨k,later⟩ := eventually_atTop.1 (opened i hit)
  refine ⟨k,?_⟩
  rintro _ (rfl | ⟨n,⟨member,above⟩,rfl⟩)
  · exact inside hit
  · exact inside (later n above member)

instance : FirstCountableTopology (Psi s) := by
  constructor
  rintro (i | n)
  · apply HasBasis.isCountablyGenerated (s := tailSet s i) (p := fun _ => True)
    constructor
    intro U
    constructor
    · intro near
      obtain ⟨k,small⟩ := tailInside near
      exact ⟨k,trivial,small⟩
    · rintro ⟨k,_,small⟩
      exact mem_of_superset ((tailOpen s i k).mem_nhds (.inl rfl)) small
  · rw [(isOpen_singleton_iff_nhds_eq_pure _).mp (isolated (s := s) n)]
    infer_instance

theorem tychonoff (apart : Pairwise fun i j => (s i ∩ s j).Finite) : T35Space (Psi s) := by
  haveI : CompletelyRegularSpace (Psi s) := by
    apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ both => both.2)
    rintro (i | n) U hit opened
    · obtain ⟨k,inside⟩ := tailInside (opened.mem_nhds hit)
      refine ⟨_,⟨isOpen_compl_iff.mp ?_,tailOpen s i k⟩,.inl rfl,inside⟩
      intro j outside
      have different : j ≠ i := fun same => outside (.inl (congrArg tip same))
      have avoids := (apart different).eventually_cofinite_notMem
      rw [Nat.cofinite_eq_atTop] at avoids
      filter_upwards [avoids] with m missing member
      rintro (impossible | ⟨l,⟨belongs,_⟩,same⟩)
      · cases impossible
      · exact missing ⟨member,node.inj same ▸ belongs⟩
    · exact ⟨_,⟨isClosed_singleton,isolated n⟩,rfl,singleton_subset_iff.mpr hit⟩
  exact ⟨⟩

abbrev tips (s : ι → Set ℕ) := range (tip (s := s))
abbrev nodes (s : ι → Set ℕ) := range (node (s := s))

theorem tipsClosed (s : ι → Set ℕ) : IsClosed (tips s) := by
  apply isOpen_compl_iff.mp
  exact fun i absent => (absent (mem_range_self i)).elim

theorem tipsDiscrete (s : ι → Set ℕ) : DiscreteTopology (tips s) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨_,tailOpen s i 0,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨.inl rfl,mem_range_self i⟩)⟩
  rintro _ ⟨same | ⟨_,_,rfl⟩,member⟩
  · exact same
  · obtain ⟨_,impossible⟩ := member
    cases impossible

theorem nodesDiscrete (s : ι → Set ℕ) : DiscreteTopology (nodes s) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨n,rfl⟩
  exact ⟨_,isolated n,inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_range_self n))⟩

theorem nodesDense (many : ∀ i, (s i).Infinite) : Dense (nodes s) := by
  rintro (i | n)
  · apply mem_closure_iff.mpr
    intro U opened hit
    have often : ∃ᶠ n in atTop, n ∈ s i := Nat.frequently_atTop_iff_infinite.mpr (many i)
    obtain ⟨n,member,inside⟩ := (often.and_eventually (opened i hit)).exists
    exact ⟨_,inside member,mem_range_self n⟩
  · exact subset_closure (mem_range_self n)

theorem notCountablyCompact [Infinite ι] (s : ι → Set ℕ) : ¬ CountablyCompactSpace (Psi s) := by
  intro compact
  letI := tipsDiscrete s
  haveI : Infinite (tips s) := Infinite.of_injective
    (fun i => (⟨tip i,mem_range_self i⟩ : tips s)) (fun _ _ h => tip.inj (congrArg Subtype.val h))
  exact Chapter05.problem_5_4_13 (Chapter05.theorem_5_4_2_b (tipsClosed s))

-- Each subset of the tips is closed. Only countably many isolated nodes
-- need to be removed from the complementary open set.
theorem allDelta (S : Set (Psi s)) : IsGδ S := by
  have opened : IsOpen (S ∪ nodes s) := fun _ _ =>
    Eventually.of_forall fun n _ => .inr (mem_range_self n)
  have few : (nodes s \ S).Countable :=
    (countable_range (node (s := s))).mono fun _ h => h.1
  have identity : S = (S ∪ nodes s) ∩ (nodes s \ S)ᶜ := by
    ext x
    change x ∈ S ↔ (x ∈ S ∨ x ∈ nodes s) ∧ ¬ (x ∈ nodes s ∧ x ∉ S)
    tauto
  rw [identity]
  exact opened.isGδ.inter few.isGδ_compl

theorem closedCover (s : ι → Set ℕ) :
    ∃ F : ℕ → Set (Psi s), (∀ n, IsClosed (F n) ∧ RegularParacompact (F n)) ∧
      ⋃ n, F n = univ := by
  let F : ℕ → Set (Psi s)
    | 0 => tips s
    | n+1 => {node n}
  refine ⟨F,?_,eq_univ_of_forall ?_⟩
  · rintro (_ | n)
    · letI := tipsDiscrete s
      exact ⟨tipsClosed s,problem_10_2_123_discrete⟩
    · change IsClosed ({node n} : Set (Psi s)) ∧ RegularParacompact ↥({node n} : Set (Psi s))
      exact ⟨isClosed_singleton,problem_10_2_123_discrete⟩
  · rintro (i | n)
    · exact mem_iUnion.mpr ⟨0,show tip i ∈ tips s from mem_range_self i⟩
    · exact mem_iUnion.mpr ⟨n+1,rfl⟩

def height (s : ι → Set ℕ) : Psi s → ℝ
  | tip _ => 0
  | node n => reciprocal n

theorem heightContinuous (s : ι → Set ℕ) : Continuous (height s) := by
  apply continuous_def.mpr
  intro U opened i hit
  have limit : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (limit.eventually (opened.mem_nhds (show (0 : ℝ) ∈ U from hit))).mono fun _ h _ => h

theorem tipsZero (s : ι → Set ℕ) : IsContinuousZeroSet (tips s) := by
  refine ⟨⟨height s,heightContinuous s⟩,Set.ext ?_⟩
  rintro (i | n)
  · exact iff_of_true (mem_range_self i) rfl
  · exact iff_of_false (by rintro ⟨_,same⟩; cases same) (reciprocalPositive n).ne'

end Psi
end Wilansky.TopologyForAnalysis.Appendix
