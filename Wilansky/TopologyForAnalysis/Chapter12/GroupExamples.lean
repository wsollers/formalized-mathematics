import Wilansky.TopologyForAnalysis.Chapter12.SidedCompleteness
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter06.IrrationalPartitions
import Wilansky.TopologyForAnalysis.Chapter06.NonnormalPowers
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane
import Wilansky.TopologyForAnalysis.Chapter07.FilterTests
import Wilansky.TopologyForAnalysis.Chapter07.Products
import Wilansky.TopologyForAnalysis.Chapter09.Category
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Irreducible

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter TopologicalSpace Chapter02

theorem problem_12_1_205 :
    ∃ metric : PseudoMetricSpace (Equiv.Perm ℕ),
      letI := metric
      LeftInvariant (dist : Equiv.Perm ℕ → Equiv.Perm ℕ → ℝ) ∧
        ¬ IsTopologicalGroup (Equiv.Perm ℕ) := by
  let discreteNat := asSpace (example_2_2_1 ℕ).1
  let orbit := fun σ : Equiv.Perm ℕ => σ 0
  letI actionMetric := PseudoMetricSpace.induced orbit discreteNat
  refine ⟨actionMetric,?_,?_⟩
  · intro a x y
    change discreteDistance (a (x 0)) (a (y 0)) = discreteDistance (x 0) (y 0)
    simp [discreteDistance]
  intro regular
  let s := Equiv.swap (1 : ℕ) 2
  let t := Equiv.swap (0 : ℕ) 1
  have same : Inseparable s (1 : Equiv.Perm ℕ) := by
    apply Metric.inseparable_iff.mpr
    change discreteDistance (s 0) 0 = 0
    simp [s,Equiv.swap_apply_of_ne_of_ne,discreteDistance]
  have moved := Metric.inseparable_iff.mp (same.mul (Inseparable.refl t))
  change discreteDistance (s (t 0)) (t 0) = 0 at moved
  simp [s,t,discreteDistance] at moved
abbrev LeftInvariantOrbitDistanceDoesNotEnsureGroupTopology := problem_12_1_205 -- 271:27-30

theorem p264_l16_counterexample :
    ∃ d : Equiv.Perm ℕ → Equiv.Perm ℕ → ℝ,
      IsSemimetric d ∧ LeftInvariant d ∧ ¬ AbsoluteValueFunction (fun x => d x 1) := by
  let orbit := fun σ : Equiv.Perm ℕ => σ 0
  letI := PseudoMetricSpace.induced orbit (asSpace (example_2_2_1 ℕ).1)
  refine ⟨dist,distSemimetric,?_,fun valid => ?_⟩
  · intro a x y
    change discreteDistance (a (x 0)) (a (y 0)) = discreteDistance (x 0) (y 0)
    simp [discreteDistance]
  let fixed := Equiv.swap (1 : ℕ) 2
  let move := Equiv.swap (0 : ℕ) 1
  have zero : dist fixed 1 = 0 := by
    change discreteDistance (fixed 0) 0 = 0
    simp [fixed,Equiv.swap_apply_of_ne_of_ne,discreteDistance]
  have positive : dist (move * fixed * move⁻¹) 1 = 1 := by
    change discreteDistance (move (fixed (move.symm 0))) 0 = 1
    norm_num [fixed,move,discreteDistance,Equiv.swap_apply_def]
  have limit : Tendsto (fun _ : ℕ => dist fixed 1) atTop (𝓝 0) := by
    rw [zero]
    exact tendsto_const_nhds
  have conflict := valid.conjugate move (fun _ => fixed) limit
  exact one_ne_zero (positive.symm.trans (tendsto_nhds_unique tendsto_const_nhds conflict))
abbrev BareLeftInvarianceDoesNotGiveConjugationControl := p264_l16_counterexample -- 264:13-17

theorem problem_12_1_205_hint {G : Type*} [Group G] [PseudoMetricSpace G]
    (left : LeftInvariant (dist : G → G → ℝ)) :
    ContinuousAt (Inv.inv : G → G) 1 ∧
    ContinuousAt (fun p : G × G => p.1 * p.2) (1,1) ∧ ∀ a : G, Continuous (a * ·) := by
  have radius := p259_l27 left distSemimetric
  refine ⟨Metric.continuousAt_iff.mpr ?_,Metric.continuousAt_iff.mpr ?_,
    fun a => ((problem_12_1_2.mp left) a).2.continuous⟩
  · intro ε positive
    exact ⟨ε,positive,fun {x} small => by
      change dist x⁻¹ (1 : G)⁻¹ < ε
      rw [inv_one,radius.inverse]
      exact small⟩
  intro ε positive
  refine ⟨ε/2,half_pos positive,fun {p} small => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at small
  change dist (p.1 * p.2) (1 * 1) < ε
  rw [one_mul]
  exact lt_of_le_of_lt (radius.triangle p.1 p.2) (by linarith [small.1,small.2])
abbrev LeftInvarianceControlsTranslationsAndOperationsAtUnit := @problem_12_1_205_hint -- 271:29-30

theorem problem_12_1_207 :
    ∃ t : TopologicalSpace ℝ, @IsTopologicalAddGroup ℝ t _ ∧ @CompactSpace ℝ t ∧
      @ConnectedSpace ℝ t := by
  letI : TopologicalSpace ℝ := ⊤
  exact ⟨⊤,inferInstance,inferInstance,inferInstance⟩
abbrev CompactConnectedRealAdditiveTopologyWithoutSeparation := problem_12_1_207 -- 271:32-33

section Inversion
variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [T2Space G]
theorem problem_12_1_106 : Chapter06.ClosedGraph (Inv.inv : G → G) := by
  have graph : Chapter06.Graph (Inv.inv : G → G) = {p : G × G | p.1*p.2 = 1} := by
    ext p
    change p.2 = p.1⁻¹ ↔ p.1*p.2 = 1
    exact eq_inv_iff_mul_eq_one.trans mul_eq_one_comm
  rw [Chapter06.ClosedGraph,Chapter06.p135_l45,graph]
  exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
abbrev InverseGraphClosedWithoutContinuousInversion := @problem_12_1_106 -- 269:63-65
theorem problem_12_1_109 [CompactSpace G] : IsTopologicalGroup G :=
  { continuous_inv := Chapter07.problem_7_1_108 problem_12_1_106 }
abbrev CompactHausdorffMultiplicationSuffices := @problem_12_1_109 -- 269:73-76
end Inversion

theorem problem_12_1_107_a :
    letI : TopologicalSpace ℝ := RightHalfOpenTopology
    Continuous (fun p : ℝ × ℝ => p.1 + p.2) := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  intro U near
  obtain ⟨b,above,inside⟩ := (rightNeighborhood (x+y) U).mp near
  let δ := (b-(x+y))/2
  have small (a : ℝ) : Ico a (a+δ) ∈ 𝓝 a :=
    (rightNeighborhood _ _).mpr ⟨_,by unfold δ; linarith,Subset.rfl⟩
  rw [mem_map,nhds_prod_eq]
  refine mem_of_superset (prod_mem_prod (small x) (small y)) ?_
  rintro ⟨u,v⟩ ⟨⟨hu,bu⟩,⟨hv,bv⟩⟩
  exact inside ⟨add_le_add hu hv,by unfold δ at bu bv; linarith⟩
abbrev RightHalfOpenAdditionContinuous := problem_12_1_107_a -- 269:66-68
theorem problem_12_1_107_b :
    letI : TopologicalSpace ℝ := RightHalfOpenTopology
    Chapter06.ClosedGraph (Neg.neg : ℝ → ℝ) ∧ ¬ Continuous (Neg.neg : ℝ → ℝ) := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  refine ⟨Chapter06.example_6_7_3_b.1,fun regular => ?_⟩
  have near := (regular.isOpen_preimage _ (p044_l09 0 1).2).mem_nhds
    (show (0 : ℝ) ∈ Neg.neg ⁻¹' Ico 0 1 by simp)
  obtain ⟨b,above,inside⟩ := (rightNeighborhood _ _).mp near
  have impossible : 0 ≤ -(b/2) := (inside ⟨by linarith,by linarith⟩).1
  linarith
abbrev RightHalfOpenNegationHasOnlyClosedGraph := problem_12_1_107_b -- 269:66-68
theorem problem_12_1_108 : ¬ @IsCompact ℝ RightHalfOpenTopology (Ico 0 1) :=
  (Chapter05.problem_5_4_205_hint zero_lt_one).2
abbrev RightHalfOpenUnitIntervalNotCompact := problem_12_1_108 -- 269:69-72
theorem problem_12_1_110 (G : Type*) [Group G] :
    @IsTopologicalGroup G .cofinite _ ↔ Finite G := by
  letI : TopologicalSpace G := .cofinite
  refine ⟨fun compatible => ?_,fun finite => ?_⟩
  · by_contra infinite
    haveI : Infinite G := not_finite_iff_infinite.mp infinite
    exact Chapter06.problem_6_6_101_c G continuous_mul
  haveI := Chapter04.p067_l08 G
  haveI : DiscreteTopology G := inferInstance
  infer_instance
abbrev CofiniteGroupPreciselyWhenFinite := problem_12_1_110 -- 269:77-78
theorem problem_12_1_112 : ∃ structureOnLine : AddGroup ↥Chapter01.IrrationalNumbers,
    @IsTopologicalAddGroup ↥Chapter01.IrrationalNumbers _ structureOnLine := by
  obtain ⟨e⟩ := Chapter06.problem_6_4_203
  letI := e.toEquiv.addGroup
  refine ⟨inferInstance,?_⟩
  exact { continuous_add := e.symm.continuous.comp
            ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
          continuous_neg := e.symm.continuous.comp e.continuous.neg }
abbrev IrrationalLineCarriesAGroup := problem_12_1_112 -- 270:17-18

section Category
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev p270_l30 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  BaireSpace G
abbrev BaireGroup := p270_l30 -- 270:30-31 =BaireSpace
theorem problem_12_1_116 [BaireSpace G] (S : Subgroup G)
    (dense : Dense (S : Set G)) (delta : IsGδ (S : Set G)) : S = ⊤ := by
  apply top_unique
  intro x _
  let translate := Homeomorph.mulLeft x
  have full := Chapter09.problem_9_3_10 dense delta
  have shifted := Chapter09.problem_9_3_10 (dense.preimage translate.isOpenMap)
    (delta.preimage translate.continuous)
  obtain ⟨y,member,other⟩ := (dense_of_mem_residual (inter_mem full shifted)).nonempty
  have hit : x * y ∈ S := other
  simpa using S.mul_mem hit (S.inv_mem member)
abbrev DenseGDeltaSubgroupOfBaireGroupIsWhole := @problem_12_1_116 -- 270:36-39
theorem problem_12_2_127 [LocallyCompactSpace G] : @CompleteSpace G (LeftStructure G) := by
  apply problem_12_2_3.mpr
  letI := RightStructure G
  haveI : IsRightUniformGroup G := { uniformity_eq := rfl }
  exact IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace
abbrev LocallyCompactImpliesLeftComplete := @problem_12_2_127 -- 280:51-53 IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace
theorem problem_12_2_128 [T2Space G] (S : Subgroup G) [LocallyCompactSpace S] :
    IsClosed (S : Set G) := by
  letI := RightStructure G
  haveI : IsRightUniformGroup S := by
    refine { uniformity_eq := ?_ }
    change comap (Prod.map S.subtype S.subtype) (comap (fun p : G × G => p.2*p.1⁻¹) (𝓝 1)) =
      comap (fun p : S × S => p.2*p.1⁻¹) (𝓝 1)
    rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap (1 : S),comap_comap,comap_comap] <;> rfl
  haveI : CompleteSpace S := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace
  exact (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace S›).isClosed
abbrev LocallyCompactSubgroupClosed := @problem_12_2_128 -- 280:54-55
end Category

theorem problem_12_1_117 {G : Type*} [Group G] [PseudoMetricSpace G] [CompleteSpace G]
    [IsTopologicalGroup G] (S : Subgroup G) (delta : IsGδ (S : Set G)) :
    IsClosed (S : Set G) := by
  let C := S.topologicalClosure
  haveI : CompleteSpace C := (S.isClosed_topologicalClosure.isComplete.completeSpace_coe)
  let restricted := S.comap C.subtype
  have dense : Dense (restricted : Set C) := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact closure_mono (show (S : Set G) ⊆ Subtype.val '' (restricted : Set C) from
      fun y member => ⟨⟨y,S.le_topologicalClosure member⟩,member,rfl⟩) x.property
  have trace : IsGδ ((Subtype.val : C → G) ⁻¹' (S : Set G)) :=
    delta.preimage (continuous_subtype_val (p := fun x => x ∈ C))
  have same := problem_12_1_116 restricted dense trace
  exact closure_eq_iff_isClosed.mp (Subset.antisymm (fun x member =>
    show (⟨x,member⟩ : C) ∈ restricted by rw [same]; trivial) subset_closure)
abbrev CompleteSemimetricGDeltaSubgroupClosed := @problem_12_1_117 -- 270:40-44
theorem problem_12_1_122 :
    IsTopologicalAddGroup (ℝ → ℝ) ∧ T2Space (ℝ → ℝ) ∧ SeparableSpace (ℝ → ℝ) ∧
      ¬ NormalSpace (ℝ → ℝ) ∧
      ¬ LindelofSpace (ℝ → ℝ) := by
  refine ⟨inferInstance,inferInstance,?_,Chapter06.problem_6_7_203_b,fun small => ?_⟩
  · let evaluate : C(ℝ,ℝ) → ℝ → ℝ := fun g x => g x
    have regular : Continuous evaluate := continuous_pi fun x => continuous_eval_const x
    suffices dense : DenseRange evaluate from dense.separableSpace regular
    intro f
    apply mem_closure_iff_nhds.mpr
    intro U near
    obtain ⟨S,finite,inside⟩ := Chapter06.p119_l36 near
    haveI : Finite S := finite.to_subtype
    let prescribed : C(S,ℝ) := ⟨fun x => f x,continuous_of_discreteTopology⟩
    obtain ⟨g,agrees⟩ := prescribed.exists_restrict_eq finite.isClosed
    exact ⟨evaluate g,inside _ (fun x hit => DFunLike.congr_fun agrees ⟨x,hit⟩),mem_range_self _⟩
  exact Chapter06.problem_6_7_203_b inferInstance
abbrev SeparatedGroupNeitherNormalNorLindelof := problem_12_1_122 -- 271:3-6
theorem problem_12_1_123 :
    (∃ law : AddGroup (Set ℝ → Bool), @IsTopologicalAddGroup (Set ℝ → Bool) _ law) ∧
    CompactSpace (Set ℝ → Bool) ∧ LindelofSpace (Set ℝ → Bool) ∧
    ¬ SeparableSpace (Set ℝ → Bool) := by
  letI : AddGroup Bool := (finTwoEquiv.symm : Bool ≃ ZMod 2).addGroup
  exact ⟨⟨inferInstance,inferInstance⟩,inferInstance,inferInstance,Chapter07.problem_7_4_106.2.2⟩
abbrev NonseparableCompactBooleanGroup := problem_12_1_123 -- 271:7-8
theorem problem_12_1_124 (f : ℚ →+ ℤ) : f = 0 := by
  ext x
  let n := (f x).natAbs + 1
  have nonzero : (n : ℚ) ≠ 0 := by unfold n; positivity
  have equality : (n : ℤ) * f (x / n) = f x := by
    rw [← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ nonzero]
  by_contra different
  have lower := Int.natAbs_le_of_dvd_ne_zero (show (n : ℤ) ∣ f x from ⟨_,equality.symm⟩)
    (show f x ≠ 0 from different)
  rw [Int.natAbs_natCast] at lower
  exact (Nat.lt_succ_self (f x).natAbs).not_ge lower
abbrev RationalToIntegerMapsVanish := problem_12_1_124 -- 271:9-10

end Wilansky.TopologyForAnalysis.Chapter12
