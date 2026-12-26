import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter11.Diagonal
import Wilansky.TopologyForAnalysis.Chapter11.Covers
import Mathlib.Topology.EMetricSpace.Paracompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology UniformSpace Chapter10 Chapter11
open scoped Uniformity SetRel
variable {X ι : Type*}

abbrev definition_14_4_1 := DiagonalNeighborhoods
abbrev DiagonalFilter := definition_14_4_1 -- 336:7-11 | The diagonal neighborhood filter of the product. | nhdsSet
abbrev definition_14_4_1_topology := @DiagonalTopology
abbrev DiagonalSectionTopology := @definition_14_4_1_topology -- 336:7-11 | Topology obtained using sections of diagonal neighborhoods.
abbrev p336_l28 := @Chapter11.p230_l39
abbrev CoverByUniformSections := @p336_l28 -- 336:28-31 | An entourage whose sections refine the cover.
abbrev p337_l30 := @Chapter11.theorem_11_2_2
abbrev CompactCoverPrecedent := @p337_l30 -- 337:30-31 | Compact uniform spaces already have uniform open covers.
abbrev p337_l31 := @Chapter11.corollary_11_2_2
abbrev UniquenessInCompactCase := @p337_l31 -- 337:30-31 | Compatible uniformities on a compact space coincide.
abbrev p337_l37 := @Chapter11.corollary_11_2_1
abbrev CompactUniformContinuityPrecedent := @p337_l37 -- 337:37 | Compact-domain continuous functions are uniformly continuous.
section
variable [t : TopologicalSpace X]

def guardRelation (F G : ι → Set X) (i : ι) :=
  G i ×ˢ G i ∪ (F i)ᶜ ×ˢ (F i)ᶜ

theorem lemma_14_4_1 {F G : ι → Set X} (finite : LocallyFinite F)
    (closed : ∀ i, IsClosed (F i)) (opened : ∀ i, IsOpen (G i)) (inside : ∀ i, F i ⊆ G i) :
    (⋂ i, guardRelation F G i) ∈ DiagonalFilter X := by
  apply mem_nhdsSet_iff_forall.mpr
  rintro ⟨x,y⟩ (same : x = y)
  subst y
  obtain ⟨U,near,meets⟩ := finite x
  have guards : ∀ᶠ pair in 𝓝 (x,x), ∀ i ∈ {i | (F i ∩ U).Nonempty},
      pair ∈ guardRelation F G i := by
    apply (eventually_all_finite meets).mpr
    intro i _
    by_cases hit : x ∈ F i
    · have member := (opened i).mem_nhds (inside i hit)
      exact mem_of_superset (prod_mem_nhds member member) subset_union_left
    have member := (closed i).isOpen_compl.mem_nhds hit
    exact mem_of_superset (prod_mem_nhds member member) subset_union_right
  filter_upwards [guards,prod_mem_nhds near near] with pair checked localPair
  refine mem_iInter.mpr fun i => ?_
  by_cases meet : (F i ∩ U).Nonempty
  · exact checked i meet
  exact Or.inr ⟨fun hit => meet ⟨_,hit,localPair.1⟩,fun hit => meet ⟨_,hit,localPair.2⟩⟩
abbrev LocallyFiniteGuardIntersection := @lemma_14_4_1 -- 336:14-27 | Near each point only finitely many closed pieces need checking. | Filter.eventually_all_finite

def p336_l35 (C : Set (Set X)) :=
  ∃ U ∈ DiagonalFilter X, ∀ x : X, ∃ A ∈ C, ball x U ⊆ A
abbrev EvenCover := @p336_l35 -- 336:28-37 | Some diagonal neighborhood has sections refining the family.

private theorem swapNear {U : SetRel X X} (near : U ∈ DiagonalFilter X) :
    Prod.swap ⁻¹' U ∈ DiagonalFilter X := by
  apply mem_nhdsSet_iff_forall.mpr
  rintro ⟨x,y⟩ (same : x = y)
  subst y
  exact continuous_swap.continuousAt.preimage_mem_nhds (mem_nhdsSet_iff_forall.mp near (x,x) rfl)

theorem problem_14_4_1 {C : Set (Set X)} (even : EvenCover C) :
    ∃ U ∈ DiagonalFilter X, SetRel.IsSymm U ∧ ∀ x : X, ∃ A ∈ C, ball x U ⊆ A := by
  obtain ⟨V,near,refines⟩ := even
  refine ⟨_,inter_mem near (swapNear near),⟨fun _ _ pair => ⟨pair.2,pair.1⟩⟩,fun x => ?_⟩
  obtain ⟨A,member,inside⟩ := refines x
  exact ⟨A,member,fun _ pair => inside pair.1⟩
abbrev SymmetricEvenWitness := @problem_14_4_1 -- 338:40 | Intersect a witnessing relation with its transpose.

theorem lemma_14_4_2 (para : RegularParacompact X) {C : Set (Set X)}
    (opened : ∀ A ∈ C, IsOpen A) (cover : ⋃₀ C = univ) : EvenCover C := by
  obtain ⟨F,closed,covers,finite,refines⟩ := problem_10_2_125 para (fun A : C => A.val)
    (fun A => opened _ A.property) (by rw [← sUnion_eq_iUnion]; exact cover)
  choose index inside using refines
  refine ⟨_,lemma_14_4_1 finite closed (fun i => opened _ (index i).property) inside,fun x => ?_⟩
  obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp covers x
  refine ⟨_,(index i).property,fun y pair => ?_⟩
  exact ((mem_iInter.mp pair i).resolve_right fun outside => outside.1 hit).2
abbrev ParacompactOpenCoversEven := @lemma_14_4_2 -- 336:44-60 | Use closed locally finite refinements and guard the corresponding cover members.

private theorem diagonalSquare (para : RegularParacompact X) (U : SetRel X X)
    (near : U ∈ DiagonalFilter X) : ∃ V ∈ DiagonalFilter X, V ○ V ⊆ U := by
  let C := {A : Set X | IsOpen A ∧ A ×ˢ A ⊆ U}
  have cover : ⋃₀ C = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨A,left,B,right,inside⟩ := mem_nhds_prod_iff.mp (mem_nhdsSet_iff_forall.mp near (x,x) rfl)
    exact ⟨interior (A ∩ B),⟨isOpen_interior,fun _ pair =>
      inside ⟨(interior_subset pair.1).1,(interior_subset pair.2).2⟩⟩,
      mem_interior_iff_mem_nhds.mpr (inter_mem left right)⟩
  obtain ⟨V,member,symmetry,refines⟩ :=
    problem_14_4_1 (lemma_14_4_2 para (fun _ witness => witness.1) cover)
  refine ⟨V,member,?_⟩
  rintro ⟨x,y⟩ ⟨z,left,right⟩
  obtain ⟨A,good,inside⟩ := refines z
  exact good.2 ⟨inside (SetRel.symm V left),inside right⟩

def p337_l22 (para : RegularParacompact X) : UniformSpace X :=
  let core := UniformSpace.Core.mk' (DiagonalFilter X)
    (fun _ near _ => subset_of_mem_nhdsSet near rfl) (fun _ => swapNear) (diagonalSquare para)
  .ofCoreEq core t (by
    letI := para.1
    apply TopologicalSpace.ext_nhds
    intro x
    rw [core.nhds_toTopologicalSpace]
    refine le_antisymm ?_ ?_
    · exact tendsto_iff_comap.mp fun U near =>
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (mem_nhdsSet_iff_forall.mp near (x,x) rfl)
    intro S near
    obtain ⟨G,inside,opened,hit⟩ := mem_nhds_iff.mp near
    have generated : IsOpen[DiagonalTopology t] G := by rw [problem_11_1_109_regular]; exact opened
    obtain ⟨U,member,smaller⟩ := generated x hit
    exact mem_comap.mpr ⟨U,member,smaller.trans inside⟩)
abbrev LargestUniformity := @p337_l22 -- 337:22-24 | Compatible uniform structure with exactly the prescribed diagonal filter. | UniformSpace.Core.mk',UniformSpace.ofCoreEq

theorem theorem_14_4_1 (para : RegularParacompact X) :
    𝓤[LargestUniformity para] = DiagonalFilter X ∧ DiagonalTopology t = t := by
  letI := para.1
  exact ⟨rfl,problem_11_1_109_regular⟩
abbrev ParacompactDiagonalUniformity := @theorem_14_4_1 -- 337:3-17 | The square condition and the original topology both hold.
theorem corollary_14_4_1 (para : RegularParacompact X) :
    NormalSpace X ∧ ∃ u : UniformSpace X, u.toTopologicalSpace = t := by
  refine ⟨?_,LargestUniformity para,rfl⟩
  cases isEmpty_or_nonempty X with
  | inl empty => infer_instance
  | inr inhabited => exact problem_11_1_107_b (problem_11_1_107_a.mpr (diagonalSquare para))
abbrev ParacompactNormalUniformizable := @corollary_14_4_1 -- 337:18-21 | Normality and a compatible uniformity.
theorem p337_l26 [CompactSpace X] [RegularSpace X] :
    NormalSpace X ∧ ∃ u : UniformSpace X, u.toTopologicalSpace = t :=
  corollary_14_4_1 problem_10_2_122
abbrev CompactRegularUniformizableAndNormal := @p337_l26 -- 337:25-29 | The compact regular case follows from its locally finite refinement property.
theorem corollary_14_4_2 (para : RegularParacompact X) {C : Set (Set X)}
    (opened : ∀ A ∈ C, IsOpen A) (cover : ⋃₀ C = univ) :
    @UniformCover X (LargestUniformity para) C := lemma_14_4_2 para opened cover
abbrev OpenCoversUniformInLargest := @corollary_14_4_2 -- 337:32-36 | Every open cover is uniform for this structure.
theorem corollary_14_4_3 (para : RegularParacompact X) {Y : Type*} [UniformSpace Y]
    {f : X → Y} (regular : Continuous f) :
    UniformContinuous[LargestUniformity para,inferInstance] f := by
  intro U entourage
  apply mem_nhdsSet_iff_forall.mpr
  rintro ⟨x,y⟩ (same : x = y)
  subst y
  exact (regular.prodMap regular).continuousAt.preimage_mem_nhds
    (mem_nhdsSet_iff_forall.mp (problem_11_1_106_c entourage) (f x,f x) rfl)
abbrev LargestMakesContinuousMapsUniform := @corollary_14_4_3 -- 337:38-44 | Pull back a diagonal neighborhood along the product map.
theorem corollary_14_4_4 (para : RegularParacompact X) (u : UniformSpace X)
    (same : u.toTopologicalSpace = t) : LargestUniformity para ≤ u := by
  subst t
  exact @nhdsSet_diagonal_le_uniformity X u
abbrev DiagonalDominatesAllCompatible := @corollary_14_4_4 -- 337:45-52 | Entourages in every compatible structure are diagonal neighborhoods. | nhdsSet_diagonal_le_uniformity
end

theorem p336_l38 [UniformSpace X] (diagonal : 𝓤 X = DiagonalFilter X) (C : Set (Set X)) :
    UniformCover C ↔ EvenCover C := by
  unfold UniformCover Chapter11.p230_l39
  rw [diagonal]
  rfl
abbrev UniformExactlyEven := @p336_l38 -- 336:38-43 | Uniform and even covers agree for the compatible diagonal structure.

end Wilansky.TopologyForAnalysis.Chapter14
