import Vasudeva.MetricSpaces.Chapter02.Bases
import Vasudeva.MetricSpaces.Chapter04.Components
import Mathlib.Topology.Instances.Nat

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Topology TopologicalSpace Chapter02

theorem definition_4_2_1 (X : Type*) [MetricSpace X] :
    LocallyConnectedSpace X ↔ ∀ x : X,
      (𝓝 x).HasBasis (fun S : Set X => IsOpen S ∧ x ∈ S ∧ IsConnected S) id :=
  locallyConnectedSpace_iff_hasBasis_isOpen_isConnected
abbrev ConnectedNeighborhoodBasis := @definition_4_2_1

theorem p170_l29 (X : Type*) [MetricSpace X] :
    LocallyConnectedSpace X ↔ definition_2_3_4 {S : Set X | IsOpen S ∧ IsConnected S} := by
  have excludes : ∅ ∉ {S : Set X | IsOpen S ∧ IsConnected S} :=
    fun member => member.2.nonempty.ne_empty rfl
  rw [(p090_l04 excludes (fun _ member => member.1)).2,
    locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  constructor
  · intro basis x G inside opened
    obtain ⟨V, subset, openV, contains, together⟩ := basis x G (opened.mem_nhds inside)
    exact ⟨V, ⟨openV, together⟩, contains, subset⟩
  · intro basis x U near
    obtain ⟨G, subset, opened, inside⟩ := mem_nhds_iff.mp near
    obtain ⟨V, ⟨openV, together⟩, contains, fits⟩ := basis x G inside opened
    exact ⟨V, fits.trans subset, openV, contains, together⟩
abbrev OpenConnectedSetsFormBasis := @p170_l29

theorem example_4_2_2_i {a b c d : ℝ} (left : a < b) (gap : b < c) (right : c < d) :
    LocallyConnectedSpace (Ioo a b ∪ Ioo c d : Set ℝ) ∧
      ¬IsPreconnected (Ioo a b ∪ Ioo c d) :=
  ⟨(isOpen_Ioo.union isOpen_Ioo).locallyConnectedSpace, p163_l19 left gap right⟩
abbrev LocalButDisconnectedIntervals := @example_4_2_2_i

theorem example_4_2_2_ii :
    LocallyConnectedSpace Bool ∧ ¬ConnectedSpace Bool ∧
      IsTopologicalBasis ({{false}, {true}} : Set (Set Bool)) ∧
      ∀ S ∈ ({{false}, {true}} : Set (Set Bool)), IsConnected S := by
  refine ⟨inferInstance, fun connected => ?_, ?_, ?_⟩
  · letI := connected
    have full := (isClopen_discrete ({false} : Set Bool)).eq_univ (singleton_nonempty _)
    have impossible : true ∈ ({false} : Set Bool) := by rw [full]; trivial
    simp at impossible
  · apply isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _)
    intro x U inside _
    exact ⟨{x}, by cases x <;> simp, mem_singleton _, singleton_subset_iff.mpr inside⟩
  · intro S member
    simp only [mem_insert_iff, mem_singleton_iff] at member
    rcases member with rfl | rfl <;> exact isConnected_singleton
abbrev LocalButDisconnectedBits := example_4_2_2_ii

theorem theorem_4_2_3 (X : Type*) [MetricSpace X] :
    LocallyConnectedSpace X ↔ ∀ S : Set X, IsOpen S → ∀ x ∈ S,
      IsOpen (connectedComponentIn S x) :=
  locallyConnectedSpace_iff_connectedComponentIn_open
abbrev ComponentsOfOpenSetsCriterion := @theorem_4_2_3

theorem p171_l09 {X : Type*} [MetricSpace X] {S : Set X} {x : X} (member : x ∈ S) :
    connectedComponentIn S x = Subtype.val '' connectedComponent (⟨x, member⟩ : S) :=
  connectedComponentIn_eq_image member
abbrev RelativeComponent := @p171_l09

theorem theorem_4_2_4 {G : Set ℝ} (inhabited : G.Nonempty) (opened : IsOpen G) :
    ∃ intervals : Set (Set ℝ), intervals.Nonempty ∧ intervals.Countable ∧
      intervals.PairwiseDisjoint id ∧ ⋃₀ intervals = G ∧
      ∀ I ∈ intervals, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected := by
  obtain ⟨pieces, small, apart, cover, properties⟩ := theorem_2_1_11 opened
  obtain ⟨x, inside⟩ := inhabited
  rw [← cover] at inside
  obtain ⟨I, member, _⟩ := inside
  refine ⟨pieces, ⟨I, member⟩, small, apart, cover, fun J belongs => ?_⟩
  obtain ⟨nonempty, openJ, interval, _⟩ := properties J belongs
  exact ⟨nonempty, openJ, interval⟩
abbrev DisjointOpenIntervalDecomposition := @theorem_4_2_4

theorem p171_l27 {G : Set ℝ} (opened : IsOpen G) :
    (G ∩ range ((↑) : ℚ → ℝ)).Countable ∧
    connectedComponentIn G '' (G ∩ range ((↑) : ℚ → ℝ)) = connectedComponentIn G '' G := by
  refine ⟨(countable_range _).mono inter_subset_right, Subset.antisymm (image_mono inter_subset_left) ?_⟩
  rintro _ ⟨x, inside, rfl⟩
  obtain ⟨q, member⟩ := p075_l38 (connectedComponentIn G x) opened.connectedComponentIn
    ⟨x, mem_connectedComponentIn inside⟩
  exact ⟨q, ⟨connectedComponentIn_subset G x member, ⟨q, rfl⟩⟩, (connectedComponentIn_eq member).symm⟩
abbrev RationalRepresentativesOfOpenComponents := @p171_l27

def reciprocalMap : ℕ → reciprocalSet
  | 0 => limitPoint
  | n+1 => reciprocalPoint n

theorem remark_4_2_5 :
    (∀ m n : ℕ, dist (m : ℝ) n = dist m n) ∧ LocallyConnectedSpace ℕ ∧
    (∀ n, (reciprocalMap n).val = 1 / (n : ℝ)) ∧ Continuous reciprocalMap ∧
    Function.Surjective reciprocalMap ∧ ¬LocallyConnectedSpace reciprocalSet := by
  refine ⟨Nat.dist_cast_real, inferInstance, ?_, continuous_of_discreteTopology, ?_, ?_⟩
  · rintro (_ | n) <;> simp [reciprocalMap, limitPoint, reciprocalPoint, stepRadius]
  · rintro ⟨x, atZero | ⟨n, rfl⟩⟩
    · exact ⟨0, Subtype.ext atZero.symm⟩
    · exact ⟨n+1, rfl⟩
  · intro localBasis
    letI := localBasis
    apply remark_4_1_21.2
    rw [← remark_4_1_21.1]
    exact isOpen_connectedComponent
abbrev DiscreteImageFailsLocalConnectedness := remark_4_2_5

end Vasudeva.MetricSpaces.Chapter04
