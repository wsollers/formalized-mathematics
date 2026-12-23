import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces
import Wilansky.TopologyForAnalysis.Chapter03.SequenceExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
variable {X : Type*} [topology : TopologicalSpace X] {U V : Set X}

def p070_l51 (U : Set X) := interior (closure U) = U
abbrev RegularOpen := @p070_l51
theorem regularOpenIsOpen (regular : RegularOpen U) : IsOpen U :=
  regular ▸ isOpen_interior (s := closure U)

theorem problem_4_1_107_a (closed : IsClosed U) : RegularOpen (interior U) :=
  Subset.antisymm (interior_mono (closure_minimal interior_subset closed))
    (interior_maximal subset_closure isOpen_interior)
abbrev InteriorOfClosedIsRegularOpen := @problem_4_1_107_a
theorem problem_4_1_107_b (first : RegularOpen U) (second : RegularOpen V) :
    RegularOpen (U ∩ V) := by
  apply Subset.antisymm
  · exact subset_inter ((interior_mono (closure_mono inter_subset_left)).trans first.le)
      ((interior_mono (closure_mono inter_subset_right)).trans second.le)
  · exact interior_maximal subset_closure ((regularOpenIsOpen first).inter (regularOpenIsOpen second))
abbrev RegularOpensMeet := @problem_4_1_107_b

theorem problem_4_1_108 :
    ¬ RegularOpen (Metric.ball (0 : Set.Icc (0 : ℝ) 1) 1) := by
  let cell := Metric.ball (0 : Set.Icc (0 : ℝ) 1) 1
  have image : Subtype.val '' cell = Ico (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨point,inside,rfl⟩
      refine ⟨point.property.1,?_⟩
      change dist (point : ℝ) 0 < 1 at inside
      simpa [Real.dist_eq,abs_of_nonneg point.property.1] using inside
    · intro member
      refine ⟨⟨y,member.1,member.2.le⟩,?_,rfl⟩
      change dist y (0 : ℝ) < 1
      simpa [Real.dist_eq,abs_of_nonneg member.1] using member.2
  have full : closure cell = univ := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,image,closure_Ico zero_ne_one]
    exact eq_univ_of_forall fun point => point.property
  intro regular
  change interior (closure cell) = cell at regular
  rw [full,interior_univ] at regular
  have inside : (1 : Set.Icc (0 : ℝ) 1) ∈ cell := regular ▸ mem_univ _
  change dist (1 : ℝ) 0 < 1 at inside
  norm_num [Real.dist_eq] at inside
abbrev BoundaryCellNotRegularOpen := problem_4_1_108

theorem cocountableMeet {Y : Type*} [Uncountable Y] {A B : Set Y}
    (left : IsOpen[CocountableTopology Y] A) (right : IsOpen[CocountableTopology Y] B)
    (first : A.Nonempty) (second : B.Nonempty) : (A ∩ B).Nonempty := by
  by_contra empty
  exact not_countable_univ (((left first).union (right second)).mono fun z _ =>
    or_iff_not_imp_left.2 fun inside other => empty ⟨z,not_not.mp inside,other⟩)

theorem problem_4_1_109 (Y : Type*) [Uncountable Y] (A : Set Y) :
    @RegularOpen Y (CocountableTopology Y) A ↔ A = ∅ ∨ A = univ := by
  letI := CocountableTopology Y
  constructor
  · intro regular
    rcases A.eq_empty_or_nonempty with empty | inhabited
    · exact .inl empty
    have dense : Dense A := dense_iff_inter_open.2 fun _ opened nonempty =>
      cocountableMeet opened (regularOpenIsOpen regular) nonempty inhabited
    exact .inr (regular.symm.trans (by rw [dense.closure_eq,interior_univ]))
  · rintro (rfl | rfl) <;> simp [RegularOpen,p070_l51]
abbrev CocountableRegularOpens := problem_4_1_109

def p070_l57 (X : Type*) [TopologicalSpace X] := IsTopologicalBasis {U : Set X | RegularOpen U}
abbrev Semiregular := @p070_l57
theorem problem_4_1_110 [RegularSpace X] : Semiregular X := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ member => regularOpenIsOpen member)
  intro x U inside opened
  obtain ⟨V,near,closed,smaller⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds inside)
  exact ⟨interior V,problem_4_1_107_a closed,mem_interior_iff_mem_nhds.2 near,
    interior_subset.trans smaller⟩
abbrev RegularImpliesSemiregular := @problem_4_1_110

theorem problem_4_1_111 : RegularSpace X ↔
    ∀ (F : Filter X) [F.NeBot] (x : X), F ≤ 𝓝 x → F.lift' closure ≤ 𝓝 x := by
  constructor
  · intro regular F proper x limit
    exact (Filter.lift'_mono limit le_rfl).trans (lift'_nhds_closure x).le
  · exact fun stable => RegularSpace.of_lift'_closure_le fun x => stable (𝓝 x) x le_rfl
abbrev RegularByClosureOfFilters := @problem_4_1_111

abbrev p070_l67 (A : Set X) := nhdsKer A
abbrev NeighborhoodIntersection := @p070_l67
theorem problem_4_1_114_a [T1Space X] (A : Set X) : nhdsKer A = A :=
  nhdsKer_eq_of_t1Space A
abbrev ClosedPointsFixKernel := @problem_4_1_114_a
theorem problem_4_1_114_b [RegularSpace X] (A : Set X) : nhdsKer A ⊆ closure A := by
  intro x member
  obtain ⟨y,inside,follows⟩ := mem_nhdsKer_iff_specializes.1 member
  exact follows.symm.mem_closed isClosed_closure (subset_closure inside)
abbrev RegularKernelInsideClosure := @problem_4_1_114_b

theorem problem_4_1_115 [NormalSpace X] (left : IsClosed U) (right : IsClosed V)
    (apart : Disjoint U V) : ∃ A ∈ 𝓝ˢ U, ∃ B ∈ 𝓝ˢ V, IsClosed A ∧ IsClosed B ∧ Disjoint A B := by
  obtain ⟨A,B,opened,other,first,second,separated⟩ := normal_separation left right apart
  obtain ⟨C,near,closed,inside⟩ := exists_mem_nhdsSet_isClosed_subset (opened.mem_nhdsSet.2 first) left
  obtain ⟨D,around,also,smaller⟩ := exists_mem_nhdsSet_isClosed_subset (other.mem_nhdsSet.2 second) right
  exact ⟨C,near,D,around,closed,also,separated.mono inside smaller⟩
abbrev DisjointClosedNeighborhoods := @problem_4_1_115

-- The topology generated by the old regular opens, written in local form.
def regularization (X : Type*) [TopologicalSpace X] : TopologicalSpace X where
  IsOpen S := ∀ x ∈ S, ∃ U, RegularOpen U ∧ x ∈ U ∧ U ⊆ S
  isOpen_univ x _ := ⟨univ,by simp [RegularOpen,p070_l51],trivial,Subset.rfl⟩
  isOpen_inter A B left right x member := by
    obtain ⟨U,first,inside,smaller⟩ := left x member.1
    obtain ⟨V,second,other,included⟩ := right x member.2
    exact ⟨_,problem_4_1_107_b first second,⟨inside,other⟩,inter_subset_inter smaller included⟩
  isOpen_sUnion family opened x member := by
    obtain ⟨A,belongs,inside⟩ := member
    obtain ⟨U,regular,contains,smaller⟩ := opened A belongs x inside
    exact ⟨U,regular,contains,smaller.trans (subset_sUnion_of_mem belongs)⟩

theorem problem_4_1_203 [T25Space X] : ∃ t : TopologicalSpace X, topology ≤ t ∧
    @Semiregular X t ∧ ∀ x : X, @IsolatedPoint X topology x ↔ @IsolatedPoint X t x := by
  let t := regularization X
  -- Unqualified closures and regular opens below refer to the original topology.
  letI : TopologicalSpace X := topology
  have weaker : topology ≤ t := by
    intro A opened
    apply isOpen_iff_forall_mem_open.2
    intro x inside
    obtain ⟨U,regular,contains,smaller⟩ := opened x inside
    exact ⟨U,smaller,regularOpenIsOpen regular,contains⟩
  have basic {A : Set X} (regular : RegularOpen A) : IsOpen[t] A :=
    fun _ member => ⟨A,regular,member,Subset.rfl⟩
  have stays {A : Set X} (regular : RegularOpen A) : @RegularOpen X t A := by
    have dual : RegularOpen (closure A)ᶜ := by
      unfold RegularOpen p070_l51
      rw [closure_compl,show interior (closure A) = A from regular,interior_compl]
    have closed : IsClosed[t] (closure A) :=
      (@isOpen_compl_iff X (closure A) t).mp (basic dual)
    have smaller : closure[t] A ⊆ closure A :=
      @closure_minimal _ t _ _ subset_closure closed
    exact Subset.antisymm ((interior_maximal
      ((@interior_subset _ t (closure[t] A)).trans smaller)
      (weaker _ (@isOpen_interior _ t _))).trans regular.le)
      (@interior_maximal _ t _ _ (@subset_closure _ t _) (basic regular))
  refine ⟨t,weaker,?_,fun x => ⟨fun opened => basic ?_,fun opened => weaker _ opened⟩⟩
  · letI := t
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ member => regularOpenIsOpen member)
    intro x A inside opened
    obtain ⟨U,regular,contains,smaller⟩ := opened x inside
    exact ⟨U,stays regular,contains,smaller⟩
  · unfold RegularOpen p070_l51
    rw [closure_singleton,IsOpen.interior_eq opened]
abbrev SemiregularCoarseningPreservesIsolation := @problem_4_1_203

end Wilansky.TopologyForAnalysis.Chapter04
