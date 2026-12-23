import Wilansky.TopologyForAnalysis.Chapter11.Expansions
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter04
open scoped Uniformity SetRel
variable {X : Type*} [t : TopologicalSpace X]

abbrev p228_l14 (X : Type*) [TopologicalSpace X] := 𝓝ˢ (diagonal X)
abbrev DiagonalNeighborhoods := p228_l14 -- 228:14-15 =nhdsSet

theorem problem_11_1_107_a [Nonempty X] :
    UniformityLaws (DiagonalNeighborhoods X) ↔
    ∀ U ∈ DiagonalNeighborhoods X, ∃ V ∈ DiagonalNeighborhoods X, V ○ V ⊆ U := by
  refine ⟨fun laws => laws.square,fun square =>
    ⟨nhdsSet_neBot_iff.mpr diagonal_nonempty,
      fun U member x => subset_of_mem_nhdsSet member rfl,?_,square⟩⟩
  intro U near
  apply mem_nhdsSet_iff_forall.mpr
  rintro ⟨x,y⟩ (same : x = y)
  subst y
  exact continuous_swap.continuousAt.preimage_mem_nhds
    (mem_nhdsSet_iff_forall.mp near (x,x) rfl)
abbrev DiagonalSquareCriterion := @problem_11_1_107_a -- 228:14-17 nhdsSet_neBot_iff

private theorem sectionNear {U : SetRel X X} (near : U ∈ DiagonalNeighborhoods X) (x : X) :
    ball x U ∈ 𝓝 x :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (mem_nhdsSet_iff_forall.mp near (x,x) rfl)

theorem problem_11_1_107_b (laws : UniformityLaws (DiagonalNeighborhoods X)) : NormalSpace X := by
  constructor
  intro A B closedA closedB disjoint
  have near : (A ×ˢ B)ᶜ ∈ DiagonalNeighborhoods X := by
    apply (closedA.prod closedB).isOpen_compl.mem_nhdsSet.mpr
    rintro ⟨x,y⟩ (same : x = y) hit
    subst y
    exact disjoint_left.mp disjoint hit.1 hit.2
  obtain ⟨V,member,small⟩ := laws.square _ near
  have covers (S : Set X) {W : SetRel X X} (known : W ∈ DiagonalNeighborhoods X) :
      S ⊆ interior (Expansion W S) :=
    fun ⦃x⦄ hit => mem_interior_iff_mem_nhds.mpr (mem_of_superset (sectionNear known x)
      fun ⦃y⦄ close => expanded.mpr ⟨x,hit,close⟩)
  refine ⟨_,_,isOpen_interior,isOpen_interior,covers A member,covers B (laws.reverse V member),
    disjoint_left.mpr ?_⟩
  intro x left right
  obtain ⟨a,first,start⟩ := expanded.mp (interior_subset left)
  obtain ⟨b,last,finish⟩ := expanded.mp (interior_subset right)
  exact small (show (a,b) ∈ V ○ V from ⟨x,start,finish⟩) ⟨first,last⟩
abbrev DiagonalUniformityForcesNormality := @problem_11_1_107_b -- 228:17-27

def p228_l28 (t : TopologicalSpace X) : TopologicalSpace X :=
  letI := t
  { IsOpen := fun G => ∀ x ∈ G, ∃ U ∈ DiagonalNeighborhoods X, ball x U ⊆ G
    isOpen_univ := fun _ _ => ⟨_,univ_mem,subset_univ _⟩
    isOpen_inter := by
      intro A B first second x hit
      obtain ⟨U,left,small⟩ := first x hit.1
      obtain ⟨V,right,inside⟩ := second x hit.2
      exact ⟨_,inter_mem left right,inter_subset_inter small inside⟩
    isOpen_sUnion := by
      rintro family opened x ⟨G,member,hit⟩
      obtain ⟨U,near,small⟩ := opened G member x hit
      exact ⟨U,near,small.trans (subset_sUnion_of_mem member)⟩ }
abbrev DiagonalTopology := @p228_l28 -- 228:28-31

theorem problem_11_1_108 : t ≤ DiagonalTopology t := by
  intro G opened
  apply isOpen_iff_mem_nhds.mpr
  intro x hit
  obtain ⟨U,near,inside⟩ := opened x hit
  exact mem_of_superset (sectionNear near x) inside
abbrev DiagonalTopologyCoarser := @problem_11_1_108 -- 228:28-31

theorem problem_11_1_109_b : DiagonalTopology t = t ↔ R0Space X := by
  rw [problem_4_1_13]
  constructor
  · intro same G opened x hit y adherent
    have generated : IsOpen[DiagonalTopology t] G := same.symm ▸ opened
    obtain ⟨U,near,inside⟩ := generated x hit
    have left : {z | (z,y) ∈ U} ∈ 𝓝 y :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.mp near (y,y) rfl)
    obtain ⟨z,joined,only⟩ := mem_closure_iff_nhds.mp adherent _ left
    exact inside ((mem_singleton_iff.mp only) ▸ joined)
  · intro saturated
    refine le_antisymm ?_ problem_11_1_108
    intro G opened x hit
    refine ⟨(closure {x} ×ˢ Gᶜ)ᶜ,
      (isClosed_closure.prod opened.isClosed_compl).isOpen_compl.mem_nhdsSet.mpr ?_,?_⟩
    · rintro ⟨a,b⟩ (same : a = b) pair
      subst b
      exact pair.2 (saturated G opened x hit pair.1)
    · intro y close
      exact by_contra fun outside => close ⟨subset_closure rfl,outside⟩
abbrev DiagonalTopologyExactlyForSymmetry := @problem_11_1_109_b -- 228:35-45
theorem problem_11_1_109_regular [RegularSpace X] : DiagonalTopology t = t :=
  problem_11_1_109_b.mpr inferInstance
abbrev RegularityRecoversDiagonalTopology := @problem_11_1_109_regular -- 228:36-37

theorem problem_11_1_109_a :
    letI := ExcludedPointTopology false
    UniformityLaws (DiagonalNeighborhoods Bool) ∧ DiagonalNeighborhoods Bool = ⊤ ∧
      ExcludedPointTopology false < DiagonalTopology (ExcludedPointTopology false) ∧
      ¬ RegularSpace Bool := by
  letI := ExcludedPointTopology false
  have same : DiagonalNeighborhoods Bool = ⊤ := by
    apply top_unique
    intro U near
    have point := mem_nhdsSet_iff_forall.mp near (false,false) rfl
    rw [nhds_prod_eq] at point
    obtain ⟨A,left,B,right,small⟩ := mem_prod_iff.mp point
    have full {G : Set Bool} (near : G ∈ 𝓝 false) : G = univ := by
      obtain ⟨O,inside,opened,contains⟩ := mem_nhds_iff.mp near
      rw [opened contains] at inside
      exact univ_subset_iff.mp inside
    rw [full left,full right,univ_prod_univ] at small
    exact mem_top.mpr (univ_subset_iff.mp small)
  have notRegular := problem_4_1_8_c_corrected false
  refine ⟨problem_11_1_107_a.mpr ?_,same,
    lt_of_le_of_ne problem_11_1_108 (fun equal => ?_),notRegular⟩
  · rw [same]
    intro U member
    rw [mem_top.mp member]
    exact ⟨_,univ_mem,subset_univ _⟩
  · letI := problem_4_1_8_b false
    letI := problem_11_1_109_b.mp equal.symm
    exact notRegular inferInstance
abbrev ExcludedPointDiagonalCollapse := problem_11_1_109_a -- 228:32-35

theorem problem_11_1_110 (laws : UniformityLaws (DiagonalNeighborhoods X)) :
    DiagonalTopology t = t ↔ RegularSpace X := by
  letI := problem_11_1_107_b laws
  rw [problem_11_1_109_b]
  exact ⟨fun _ => inferInstance,fun _ => inferInstance⟩
abbrev RegularityForDiagonalUniformity := @problem_11_1_110 -- 228:46-48
theorem problem_11_1_110_t1 [T1Space X] : DiagonalTopology t = t :=
  problem_11_1_109_b.mpr inferInstance
abbrev ClosedPointsRecoverTopology := @problem_11_1_110_t1 -- 228:36-48

theorem problem_11_1_201 : UniformityLaws (DiagonalNeighborhoods ℝ) := by
  apply problem_11_1_107_a.mpr
  intro U near
  obtain ⟨G,opened,contains,inside⟩ := mem_nhdsSet_iff_exists.mp near
  rcases Gᶜ.eq_empty_or_nonempty with empty | nonempty
  · have full : G = univ := by rw [← compl_compl G,empty,compl_empty]
    rw [full] at inside
    exact ⟨_,univ_mem,(subset_univ _).trans inside⟩
  let radius (x : ℝ) := Metric.infDist (x,x) Gᶜ
  have positive (x : ℝ) : 0 < radius x :=
    (opened.isClosed_compl.notMem_iff_infDist_pos nonempty).mp (not_not.mpr (contains rfl))
  let W : SetRel ℝ ℝ := {p | dist p.1 p.2 < radius p.2}
  have nearW : W ∈ DiagonalNeighborhoods ℝ := by
    have continuousRadius : Continuous radius :=
      (Metric.continuous_infDist_pt Gᶜ).comp (continuous_id.prodMk continuous_id)
    apply (isOpen_lt continuous_dist (continuousRadius.comp continuous_snd)).mem_nhdsSet.mpr
    rintro ⟨x,y⟩ (same : x = y)
    subst y
    simpa using positive x
  have reverse : ConverseRelation W ∈ DiagonalNeighborhoods ℝ := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨x,y⟩ (same : x = y)
    subst y
    exact continuous_swap.continuousAt.preimage_mem_nhds
      (mem_nhdsSet_iff_forall.mp nearW (x,x) rfl)
  refine ⟨_,inter_mem nearW reverse,?_⟩
  rintro ⟨a,b⟩ ⟨x,left,right⟩
  apply inside
  by_contra outside
  have bound : radius x ≤ dist (x,x) (a,b) := Metric.infDist_le_dist_of_mem outside
  rw [Prod.dist_eq,dist_comm x a,dist_comm x b] at bound
  exact (not_lt_of_ge bound) (max_lt left.1 right.2)
abbrev EuclideanDiagonalUniformity := problem_11_1_201 -- 229:17 Metric.infDist_le_dist_of_mem

end Wilansky.TopologyForAnalysis.Chapter11
