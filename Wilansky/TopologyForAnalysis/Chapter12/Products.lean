import Wilansky.TopologyForAnalysis.Chapter12.GroupUniformities
import Wilansky.TopologyForAnalysis.Chapter02.DistanceTopology
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter Chapter02
open scoped Pointwise
variable {G : Type*} [Group G]

theorem problem_12_1_5_discrete (G : Type*) [Group G] :
    @IsTopologicalGroup G ⊥ _ ∧ BiInvariant (discreteDistance (X := G)) ∧
      DistanceTopology (discreteDistance (X := G)) = ⊥ := by
  classical
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  refine ⟨inferInstance,⟨?_,?_⟩,discreteTopologyFormula G⟩
  all_goals intro a x y; simp [discreteDistance]
abbrev DiscreteGroupByUnitDistance := problem_12_1_5_discrete -- 267:51-55
theorem problem_12_1_5_indiscrete (G : Type*) [Group G] :
    @IsTopologicalGroup G ⊤ _ ∧ BiInvariant (fun _ _ : G => 0) ∧
      DistanceTopology (fun _ _ : G => 0) = ⊤ :=
  ⟨by letI : TopologicalSpace G := ⊤; infer_instance,
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,zeroTopologyFormula G⟩
abbrev IndiscreteGroupByZeroDistance := problem_12_1_5_indiscrete -- 267:51-55
theorem problem_12_1_119_counterexample (G : Type*) [Group G] [Nontrivial G] :
    letI : TopologicalSpace G := ⊤
    ({1} : Set G) * closure ({1} : Set G) ≠ {1} := by
  letI : TopologicalSpace G := ⊤
  obtain ⟨x,different⟩ := exists_ne (1 : G)
  have adherent : x ∈ closure ({1} : Set G) := by
    apply mem_closure_iff_nhds.mpr
    intro U near
    rw [nhds_top, Filter.mem_top] at near
    exact ⟨1,by simp [near],rfl⟩
  intro equal
  exact different (show x ∈ ({1} : Set G) from equal ▸
    (show x ∈ ({1} : Set G) * closure ({1} : Set G) from ⟨1,rfl,x,adherent,one_mul _⟩))
abbrev UnitKernelCanEnlargeSingleton := problem_12_1_119_counterexample -- 270:49-50

theorem problem_12_1_22 : ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧
    closure A + closure B ≠ closure (A+B) := by
  let offset := fun n : ℕ => 1 / ((n : ℝ) + 2)
  let shifted := fun n : ℕ => (n : ℝ) + offset n
  let A := range shifted
  let B := range fun n : ℕ => -(n : ℝ)
  have escape : Tendsto shifted atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right (show 0 ≤ offset n by unfold offset; positivity))
    tendsto_natCast_atTop_atTop
  have closedA : IsClosed A := isClosed_range_of_not_tendsto fun a _ increasing =>
    not_tendsto_nhds_of_tendsto_atTop (escape.comp increasing.tendsto_atTop) a
  have closedB : IsClosed B := by
    have closed : IsClosed (range fun n : ℕ => (n : ℝ)) :=
      Nat.isClosedEmbedding_coe_real.isClosed_range
    simpa only [B,← range_comp,Function.comp_def] using isClosedMap_neg ℝ _ closed
  have limit : Tendsto offset atTop (𝓝 0) := by
    simpa [offset] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
          tendsto_natCast_atTop_atTop)
  have adherent : (0 : ℝ) ∈ closure (A+B) :=
    mem_closure_of_tendsto limit (Eventually.of_forall fun n =>
      ⟨shifted n,mem_range_self n,-(n:ℝ),mem_range_self n,by unfold shifted; ring⟩)
  refine ⟨A,B,closedA,closedB,?_⟩
  rw [closedA.closure_eq,closedB.closure_eq]
  intro same
  rw [← same] at adherent
  obtain ⟨_,⟨n,rfl⟩,_,⟨m,rfl⟩,equal⟩ := adherent
  have positive : 0 < offset n := by unfold offset; positivity
  have small : offset n < 1 := by unfold offset; rw [div_lt_one (by positivity)]; linarith
  unfold shifted at equal
  have lower : n < m := by exact_mod_cast (show (n : ℝ) < m by linarith)
  have upper : m < n+1 := by exact_mod_cast (show (m : ℝ) < n+1 by linarith)
  omega
abbrev ClosedRealSummandsWithNonclosedSum := problem_12_1_22 -- 269:31-34

variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem problem_12_1_21 (A B : Set G) : closure A * closure B ⊆ closure (A*B) := by
  rintro _ ⟨x,first,y,second,rfl⟩
  have inside : (x,y) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨first,second⟩
  exact continuous_mul.closure_preimage_subset (A*B)
    (closure_mono (show A ×ˢ B ⊆ (fun p => p.1*p.2) ⁻¹' (A*B) from
      fun _ hit => mul_mem_mul hit.1 hit.2) inside)
abbrev ProductOfClosuresLiesInClosure := @problem_12_1_21 -- 269:25-30
abbrev problem_12_1_23_a (S : Subgroup G) := S.topologicalClosure
abbrev SubgroupClosure := @problem_12_1_23_a -- 269:35-36 =Subgroup.topologicalClosure
theorem problem_12_1_23_b (S : Subgroup G) [S.Normal] : S.topologicalClosure.Normal :=
  S.is_normal_topologicalClosure
abbrev NormalSubgroupClosure := @problem_12_1_23_b -- 269:36-37 Subgroup.is_normal_topologicalClosure
theorem problem_12_1_104_a {K U : Set G} (compact : IsCompact K) (opened : IsOpen U)
    (sub : K ⊆ U) : ∃ V ∈ 𝓝 (1 : G), K*V ⊆ U :=
  compact_open_separated_mul_right compact opened sub
abbrev ThickenCompactInsideOpen := @problem_12_1_104_a -- 269:49-51 compact_open_separated_mul_right
theorem problem_12_1_104_b {K F : Set G} (compact : IsCompact K) (closed : IsClosed F)
    (apart : Disjoint K F) : ∃ V ∈ 𝓝 (1 : G), Disjoint (K*V) F := by
  obtain ⟨V,near,sub⟩ := problem_12_1_104_a compact closed.isOpen_compl
    (fun _ hit => fun other => Set.disjoint_left.mp apart hit other)
  exact ⟨V,near,Set.disjoint_left.mpr fun _ hit => sub hit⟩
abbrev ThickenCompactAwayFromClosed := @problem_12_1_104_b -- 269:51-54
theorem problem_12_1_105_a {K F : Set G} (compact : IsCompact K) (closed : IsClosed F) :
    IsClosed (K*F) := closed.mul_left_of_isCompact compact
abbrev CompactTimesClosed := @problem_12_1_105_a -- 269:55-62 IsClosed.mul_left_of_isCompact
theorem problem_12_1_105_b {K F : Set G} (compact : IsCompact K) (closed : IsClosed F) :
    IsClosed (F*K) := closed.mul_right_of_isCompact compact
abbrev ClosedTimesCompact := @problem_12_1_105_b -- 269:55-62 IsClosed.mul_right_of_isCompact

theorem problem_12_1_113 (S : Subgroup G) (inside : (interior (S : Set G)).Nonempty) :
    IsClopen (S : Set G) := by
  obtain ⟨x,hit⟩ := inside
  have opened := S.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hit)
  exact ⟨S.isClosed_of_isOpen opened,opened⟩
abbrev SubgroupWithInteriorClopen := @problem_12_1_113 -- 270:19-24 Subgroup.isOpen_of_mem_nhds

theorem problem_12_1_114 {V : Set G} (near : V ∈ 𝓝 1) (symmetry : SymmetricSubset V) :
    ∃ S : Subgroup G, (S : Set G) = ⋃ n : ℕ, V^(n+1) ∧ IsClopen (S : Set G) := by
  let union := ⋃ n : ℕ, V^(n+1)
  have first : V ⊆ union := fun _ hit => mem_iUnion.mpr ⟨0,by simpa⟩
  have inverse (n : ℕ) : ∀ x ∈ V^n, x⁻¹ ∈ V^n := by
    induction n with
    | zero => simp
    | succ n previous =>
      intro x hit
      rw [pow_succ] at hit
      obtain ⟨a,ha,b,hb,rfl⟩ := hit
      rw [mul_inv_rev,pow_succ']
      exact mul_mem_mul (show b ∈ V⁻¹ from symmetry.symm ▸ hb) (previous _ ha)
  have difference : ∀ x ∈ union, ∀ y ∈ union, x*y⁻¹ ∈ union := by
    intro x firstHit y secondHit
    obtain ⟨m,hx⟩ := mem_iUnion.mp firstHit
    obtain ⟨n,hy⟩ := mem_iUnion.mp secondHit
    exact mem_iUnion.mpr ⟨m+1+n,by
      rw [Nat.add_assoc,pow_add]
      exact mul_mem_mul hx (inverse _ _ hy)⟩
  let S := SubgroupFromDifferences union (first (mem_of_mem_nhds near)) difference
  exact ⟨S,rfl,problem_12_1_113 S ⟨1,mem_interior_iff_mem_nhds.mpr (mem_of_superset near first)⟩⟩
abbrev SymmetricPowersGenerateClopenSubgroup := @problem_12_1_114 -- 270:25-29

theorem problem_12_1_119_open {S : Set G} (opened : IsOpen S) :
    S * closure {1} = S := opened.mul_closure_one_eq
abbrev OpenSetSaturatedByUnitClosure := @problem_12_1_119_open -- 270:47-49 IsOpen.mul_closure_one_eq
theorem problem_12_1_119_closed {S : Set G} (closed : IsClosed S) :
    S * closure {1} = S := closed.mul_closure_one_eq
abbrev ClosedSetSaturatedByUnitClosure := @problem_12_1_119_closed -- 270:47-48 IsClosed.mul_closure_one_eq

theorem problem_12_1_204 : DiscreteTopology G ↔ ∃ K : Set G, IsCompact K ∧ IsOpen K ∧
    ∀ x : G, x ≠ 1 → ¬ LeftTranslate x K ⊆ K := by
  constructor
  · intro discrete
    exact ⟨{1},isCompact_singleton,isOpen_discrete _,fun x nonunit sub =>
      nonunit (show x ∈ ({1} : Set G) from sub ⟨1,rfl,mul_one x⟩)⟩
  rintro ⟨K,compact,opened,moves⟩
  obtain ⟨V,near,small⟩ := compact_open_separated_mul_left compact opened Subset.rfl
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  apply mem_of_superset near
  intro x hit
  by_contra different
  apply moves x different
  rintro _ ⟨y,member,rfl⟩
  exact small (mul_mem_mul hit member)
abbrev DiscreteByRigidCompactOpenSet := @problem_12_1_204 -- 271:24-26

end Wilansky.TopologyForAnalysis.Chapter12
