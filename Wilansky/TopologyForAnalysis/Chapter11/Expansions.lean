import Wilansky.TopologyForAnalysis.Chapter11.Calculus
import Wilansky.TopologyForAnalysis.Chapter04.RegularOpens
import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Mathlib.Topology.UniformSpace.Ultra.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X : Type*} {U V : SetRel X X} {A N : Set X}

theorem expanded {x : X} : x ∈ Expansion U A ↔ ∃ a ∈ A, (a,x) ∈ U := by
  simp [Expansion,p221_l21,ball]

section
variable [UniformSpace X]

theorem withinExpansion (A : Set X) (member : U ∈ 𝓤 X) : closure A ⊆ Expansion U A := by
  rw [theorem_11_1_3 (𝓤 X).basis_sets]
  exact iInter₂_subset U member

theorem problem_11_1_16 (member : U ∈ 𝓤 X) (stable : Expansion U A ⊆ A) :
    Expansion U A = A ∧ IsClopen A := by
  refine ⟨Subset.antisymm stable (subset_closure.trans (withinExpansion A member)),
    isClosed_of_closure_subset ((withinExpansion A member).trans stable),?_⟩
  exact isOpen_iff_ball_subset.mpr fun x hit => ⟨U,member,
    fun ⦃y⦄ close => stable (expanded.mpr ⟨x,hit,close⟩)⟩
abbrev StableExpansionClopen := @problem_11_1_16 -- 227:38-41

theorem problem_11_1_17 (member : U ∈ 𝓤 X) (A : Set X) :
    IsClopen (⋃ n : ℕ, (Expansion U)^[n+1] A) := by
  apply (problem_11_1_16 member ?_).2
  intro y hit
  obtain ⟨x,source,close⟩ := expanded.mp hit
  obtain ⟨n,step⟩ := mem_iUnion.mp source
  apply mem_iUnion.mpr
  refine ⟨n+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact expanded.mpr ⟨x,step,close⟩
abbrev PositiveOrbitClopen := @problem_11_1_17 -- 227:42-46 Function.iterate_succ_apply'

def p227_l54 (A N : Set X) := ∃ U ∈ 𝓤 X, Expansion U A ⊆ N
abbrev UniformNeighborhood := @p227_l54 -- 227:54-55

theorem problem_11_1_104_a (uniform : UniformNeighborhood A N) : N ∈ 𝓝ˢ A := by
  obtain ⟨U,member,inside⟩ := uniform
  exact mem_nhdsSet_iff_forall.mpr fun x hit => mem_of_superset (ball_mem_nhds x member)
    fun ⦃y⦄ close => inside (expanded.mpr ⟨x,hit,close⟩)
abbrev UniformNeighborhoodIsNeighborhood := @problem_11_1_104_a -- 227:55-56 mem_nhdsSet_iff_forall

theorem problem_11_1_104_b :
    let S := Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
    Ioo (0:ℝ) 1 ∈ 𝓝ˢ S ∧ ¬ UniformNeighborhood S (Ioo 0 1) := by
  refine ⟨isOpen_Ioo.mem_nhdsSet.mpr inter_subset_left,?_⟩
  rintro ⟨U,member,inside⟩
  obtain ⟨r,positive,small⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
  obtain ⟨q,above,below⟩ := exists_rat_btwn (lt_min one_pos positive)
  have hit : ((q:ℝ),0) ∈ U := small (by
    change dist (q:ℝ) 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_pos above]
    exact (lt_min_iff.mp below).2)
  exact lt_irrefl _ (inside (expanded.mpr ⟨q,⟨⟨above,(lt_min_iff.mp below).1⟩,q,rfl⟩,hit⟩)).1
abbrev RationalInteriorNoUniformMargin := problem_11_1_104_b -- 227:56-57 exists_rat_btwn

theorem problem_11_1_105 (compact : IsCompact A) (near : N ∈ 𝓝ˢ A) :
    UniformNeighborhood A N := (compact.nhdsSet_basis_uniformity (𝓤 X).basis_sets).mem_iff.mp near
abbrev CompactNeighborhoodUniform := @problem_11_1_105 -- 227:58-66 IsCompact.nhdsSet_basis_uniformity

theorem problem_11_1_105_hint (compact : IsCompact A) (near : N ∈ 𝓝ˢ A) : closure A ⊆ N := by
  obtain ⟨U,member,small⟩ := problem_11_1_105 compact near
  exact (withinExpansion A member).trans small
abbrev CompactClosureInNeighborhood := @problem_11_1_105_hint -- 227:67-69

theorem p225_l39 (compact : IsCompact A) : (𝓝ˢ A).ker = closure A := by
  ext x
  rw [mem_ker]
  constructor
  · intro every
    rw [theorem_11_1_3 (𝓤 X).basis_sets]
    exact mem_iInter₂.mpr fun U member => every _ (problem_11_1_104_a ⟨U,member,Subset.rfl⟩)
  · exact fun hit _ near => problem_11_1_105_hint compact near hit
abbrev CompactNeighborhoodKernel := @p225_l39 -- 225:38-42 Filter.mem_ker

theorem p225_l42 : (𝓝ˢ (Ioo (0:ℝ) 1)).ker ⊂ closure (Ioo (0:ℝ) 1) := by
  rw [isOpen_Ioo.nhdsSet_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  simp only [ker_principal]
  exact ⟨Ioo_subset_Icc_self,fun sub => lt_irrefl _ (sub (left_mem_Icc.mpr zero_le_one)).1⟩
abbrev OpenIntervalKernelStrict := p225_l42 -- 225:41-42 closure_Ioo

theorem problem_11_1_106_a (U V : SetRel X X) (x : X) :
    ball x U ×ˢ ball x V ⊆ ConverseRelation U ○ V :=
  fun ⦃pair⦄ hit => ⟨x,hit.1,hit.2⟩
abbrev SectionRectangle := @problem_11_1_106_a -- 227:70-71
theorem problem_11_1_106_b [V.IsSymm] (x : X) : ball x V ×ˢ ball x V ⊆ V ○ V :=
  fun ⦃pair⦄ hit => ⟨x,V.symm hit.1,hit.2⟩
abbrev SymmetricSectionSquare := @problem_11_1_106_b -- 227:72-73
theorem problem_11_1_106_c (member : U ∈ 𝓤 X) : U ∈ 𝓝ˢ (diagonal X) :=
  nhdsSet_diagonal_le_uniformity member
abbrev EntourageNearDiagonal := @problem_11_1_106_c -- 228:12-13 =nhdsSet_diagonal_le_uniformity

theorem problem_11_1_111 {B : Set (SetRel X X)} (basis : (𝓤 X).HasBasis (· ∈ B) id)
    (near : U ∈ 𝓝ˢ (diagonal X)) : diagonal X ⊆ ⋂₀ B ∧ ⋂₀ B ⊆ U := by
  refine ⟨fun ⦃pair⦄ same => mem_sInter.mpr fun V member =>
    refl_le_uniformity (basis.mem_of_mem member) same,?_⟩
  rintro ⟨x,y⟩ hit
  have tied : Inseparable x y := basis.inseparable_iff_uniformity.mpr fun V member =>
    mem_sInter.mp hit V member
  have close := mem_nhdsSet_iff_forall.mp near (x,x) rfl
  rw [nhds_prod_eq,tied.nhds_eq] at close
  exact mem_of_mem_nhds (show U ∈ 𝓝 (x,y) by rw [nhds_prod_eq,tied.nhds_eq]; exact close)
abbrev BasisCoreBetweenDiagonalAndNeighborhood := @problem_11_1_111 -- 228:49-51 Filter.HasBasis.inseparable_iff_uniformity

theorem problem_11_1_112 [CompactSpace X] : 𝓤 X = 𝓝ˢ (diagonal X) :=
  nhdsSet_diagonal_eq_uniformity.symm
abbrev CompactUniformityFromDiagonal := @problem_11_1_112 -- 228:52-57 nhdsSet_diagonal_eq_uniformity

def p229_l18 (X : Type*) [UniformSpace X] :=
  (𝓤 X).HasBasis (fun U : SetRel X X => U ∈ 𝓤 X ∧ U ○ U ⊆ U) id
abbrev TransitiveUniformity := p229_l18 -- 229:18-19

theorem problem_11_1_203 (transitive : TransitiveUniformity X) : Chapter02.ZeroDimensional X := by
  apply Chapter02.clopenLocalTest.mpr
  intro x G hit opened
  obtain ⟨V,⟨member,square⟩,inside⟩ :=
    (nhds_basis_uniformity' transitive).mem_iff.mp (opened.mem_nhds hit)
  refine ⟨ball x V,(problem_11_1_16 member ?_).2,refl_mem_uniformity member,inside⟩
  intro y reached
  obtain ⟨z,first,last⟩ := expanded.mp reached
  exact square ⟨z,first,last⟩
abbrev TransitiveImpliesClopenBasis := @problem_11_1_203 -- 229:20-21
end

private def partitionBasis [TopologicalSpace X] (U : SetRel X X) :=
  (∀ x, (x,x) ∈ U) ∧ (∀ x y, (x,y) ∈ U → (y,x) ∈ U) ∧ U ○ U ⊆ U ∧
    ∀ x, IsOpen (ball x U)

theorem problem_11_1_204 [t : TopologicalSpace X] :
    (∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @TransitiveUniformity X u) ↔
      Chapter02.ZeroDimensional X := by
  constructor
  · rintro ⟨u,rfl,transitive⟩
    exact @problem_11_1_203 X u transitive
  intro zero
  let base : FilterBasis (X × X) := {
    sets := {U | partitionBasis U}
    nonempty := ⟨univ,fun _ => trivial,fun _ _ _ => trivial,subset_univ _,fun _ => isOpen_univ⟩
    inter_sets := by
      rintro U V ⟨centerU,symU,transU,openU⟩ ⟨centerV,symV,transV,openV⟩
      refine ⟨U ∩ V,⟨fun x => ⟨centerU x,centerV x⟩,
        fun x y hit => ⟨symU x y hit.1,symV x y hit.2⟩,?_,
        fun x => (openU x).inter (openV x)⟩,Subset.rfl⟩
      rintro ⟨x,y⟩ ⟨z,left,right⟩
      exact ⟨transU ⟨z,left.1,right.1⟩,transV ⟨z,left.2,right.2⟩⟩ }
  let u := UniformSpace.ofCore (UniformSpace.Core.mkOfBasis base
    (fun _ member => member.1)
    (fun U member => ⟨U,member,fun _ hit => member.2.1 _ _ hit⟩)
    (fun U member => ⟨U,member,member.2.2.1⟩))
  have basis : (𝓤[u]).HasBasis partitionBasis id := base.hasBasis
  have sectionBasis (x : X) :
      (@nhds X u.toTopologicalSpace x).HasBasis partitionBasis (fun U => ball x U) :=
    @theorem_11_1_2 X u _ _ _ basis x
  refine ⟨u,TopologicalSpace.ext_iff.mpr fun G => ?_,?_⟩
  · rw [@isOpen_iff_mem_nhds X u.toTopologicalSpace, @isOpen_iff_mem_nhds X t]
    constructor
    · intro uniformNear x hit
      obtain ⟨U,basic,small⟩ := (sectionBasis x).mem_iff.mp (uniformNear x hit)
      exact mem_of_superset ((basic.2.2.2 x).mem_nhds (basic.1 x)) small
    · intro near x hit
      obtain ⟨C,clopen,contains,inside⟩ := Chapter02.clopenLocalTest.mp zero x (interior G)
        (mem_interior_iff_mem_nhds.mpr (near x hit)) isOpen_interior
      let R : SetRel X X := {p | (p.1 ∈ C ↔ p.2 ∈ C)}
      apply (sectionBasis x).mem_iff.mpr
      refine ⟨R,⟨fun _ => Iff.rfl,fun _ _ pair => Iff.symm pair,?_,?_⟩,
        fun ⦃y⦄ pair => interior_subset (inside ((show x ∈ C ↔ y ∈ C from pair).mp contains))⟩
      · rintro ⟨a,b⟩ ⟨z,left,right⟩
        exact Iff.trans left right
      · intro a
        by_cases member : a ∈ C
        · rw [show ball a R = C by ext b; simp [R,ball,member]]
          exact clopen.isOpen
        · rw [show ball a R = Cᶜ by ext b; simp [R,ball,member]]
          exact clopen.isClosed.isOpen_compl
  · exact basis.to_hasBasis' (fun U basic => ⟨U,⟨basis.mem_of_mem basic,basic.2.2.1⟩,Subset.rfl⟩)
      fun _ member => member.1
abbrev ClopenPartitionsUniformize := @problem_11_1_204 -- 229:22-24 UniformSpace.Core.mkOfBasis

theorem problem_11_1_202 :
    let usualTopology : TopologicalSpace ℚ := inferInstance
    ∃ u : UniformSpace ℚ, u.toTopologicalSpace = usualTopology ∧ @TransitiveUniformity ℚ u :=
  problem_11_1_204.mpr Chapter02.problem_2_6_105
abbrev TransitiveRationalUniformity := problem_11_1_202 -- 229:18-19

end Wilansky.TopologyForAnalysis.Chapter11
