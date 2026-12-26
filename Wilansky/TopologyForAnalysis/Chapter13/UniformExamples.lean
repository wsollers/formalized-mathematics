import Wilansky.TopologyForAnalysis.Chapter13.UniformTests
import Wilansky.TopologyForAnalysis.Chapter13.WindowExamples
import Wilansky.TopologyForAnalysis.Chapter11.RealChanges
import Mathlib.Topology.Algebra.Module.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology Filter TopologicalSpace UniformSpace Chapter11
open scoped Uniformity UniformConvergence

abbrev Ray := ↥(Ici (0 : ℝ))
def dilatedRay (n : ℕ) (x : Ray) : ℝ := x.val * (1 + 1 / (n + 1 : ℝ))
abbrev example_13_2_1_metrics := example_11_1_2_topology
abbrev CompressionKeepsRealOpens := example_13_2_1_metrics -- 305:14-21 | The Euclidean and compressed distances generate the same topology. | =Homeomorph.isEmbedding
theorem example_13_2_1_bound (n : ℕ) (x : Ray) :
    @dist ℝ CompressedDistance.toDist x.val (dilatedRay n x) =
      x.val / ((1+x.val)*((n+1 : ℝ)*(1+x.val)+x.val)) ∧
    @dist ℝ CompressedDistance.toDist x.val (dilatedRay n x) < 1/(n+1 : ℝ) := by
  have positive := x.property
  change 0 ≤ x.val at positive
  have right : 0 ≤ dilatedRay n x := by unfold dilatedRay; positivity
  change dist (Chapter04.LineToOpenInterval x.val)
    (Chapter04.LineToOpenInterval (dilatedRay n x)) = _ ∧
    dist (Chapter04.LineToOpenInterval x.val) (Chapter04.LineToOpenInterval (dilatedRay n x)) < _
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,Chapter04.p076_l52,Chapter04.p076_l52,
    abs_of_nonneg positive,abs_of_nonneg right]
  have algebra : dilatedRay n x / (1 + dilatedRay n x) - x.val / (1 + x.val) =
      x.val / ((1+x.val)*((n+1 : ℝ)*(1+x.val)+x.val)) := by
    unfold dilatedRay
    field_simp
    ring
  rw [algebra,abs_of_nonneg (by positivity)]
  refine ⟨rfl,(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  nlinarith [show 0 ≤ (n : ℝ) * x.val from by positivity,
    show 0 ≤ (n : ℝ) * x.val ^ 2 from by positivity]
abbrev CompressedDilationError := example_13_2_1_bound -- 305:21-23 | The compressed discrepancy is explicitly smaller than the reciprocal index.
theorem example_13_2_1_compressed :
    @TendstoUniformly Ray ℝ ℕ CompressedDistance.toUniformSpace dilatedRay Subtype.val atTop := by
  have eventuallySmall (ε : ℝ) (positive : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, 1 / (n+1 : ℝ) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive)
  letI := CompressedDistance
  apply Metric.tendstoUniformly_iff.mpr
  intro ε positive
  filter_upwards [eventuallySmall ε positive] with n small x
  exact (example_13_2_1_bound n x).2.trans small
abbrev DilationsConvergeInCompressedMetric := example_13_2_1_compressed -- 305:21-23 | A dilation sequence converges uniformly in the compressed distance. | Metric.tendstoUniformly_iff
theorem example_13_2_1_error (n : ℕ) (x : Ray) :
    dist x.val (dilatedRay n x) = x.val / (n + 1 : ℝ) := by
  rw [Real.dist_eq]
  have positive : 0 ≤ x.val := x.property
  rw [show x.val - dilatedRay n x = -(x.val / (n+1 : ℝ)) by unfold dilatedRay; ring,
    abs_neg,abs_of_nonneg (by positivity)]
abbrev DilationEuclideanError := example_13_2_1_error -- 305:23-24 | The ordinary distance grows linearly with the argument for each fixed dilation.
theorem example_13_2_1_euclidean :
    ¬ TendstoUniformly dilatedRay Subtype.val atTop := by
  intro limit
  obtain ⟨n,small⟩ := (Metric.tendstoUniformly_iff.mp limit 1 zero_lt_one).exists
  let x : Ray := ⟨n+1,by show 0 ≤ (n : ℝ)+1; positivity⟩
  have one : dist x.val (dilatedRay n x) = 1 := by
    rw [example_13_2_1_error]
    exact div_self (by positivity : (n : ℝ)+1 ≠ 0)
  exact (ne_of_lt (small x)) one
abbrev EuclideanDilationErrorPersists := example_13_2_1_euclidean -- 305:23-24 | A moving argument witnesses failure in the Euclidean distance.

variable {X Y F D : Type*}
lemma wholeLimit [UniformSpace Y] {read : F → X → Y} {f : F} {l : Filter D} {family : D → F} :
    Tendsto family l (@nhds _ (TestTopology read {univ}) f) ↔
      TendstoUniformly (read ∘ family) (read f) l := by
  simp [theorem_13_2_1,tendstoUniformlyOn_univ]
def rayTopology (u : UniformSpace ℝ) :=
  letI := u
  TestTopology (id : (Ray → ℝ) → Ray → ℝ) {univ}
theorem example_13_2_1_different :
    rayTopology CompressedDistance.toUniformSpace ≠ rayTopology inferInstance := by
  intro same
  have compressed : Tendsto dilatedRay atTop
      (@nhds _ (rayTopology CompressedDistance.toUniformSpace) Subtype.val) := by
    letI := CompressedDistance.toUniformSpace
    exact wholeLimit.mpr example_13_2_1_compressed
  rw [same] at compressed
  exact example_13_2_1_euclidean (wholeLimit.mp compressed)
abbrev SameRealTopologyDifferentUniformLimits := example_13_2_1_different -- 305:3-27 | Equivalent metrics can yield inequivalent whole-space uniform convergence topologies.

private abbrev usualRealTopology : TopologicalSpace ℝ := inferInstance

theorem rangeTestCollision (u : UniformSpace ℝ) (compatible : u.toTopologicalSpace = usualRealTopology) :
    @SetOpen Ray ℝ (Ray → ℝ) usualRealTopology id {univ} ≠ rayTopology u := by
  letI : TopologicalSpace ℝ := usualRealTopology
  let f : Ray → ℝ := Subtype.val
  let g : Ray → ℝ := fun _ => 0
  have limit : Tendsto (fun _ : Unit => g) (pure ())
      (@nhds _ (SetOpen id {univ}) f) := by
    apply setOpenLimit.mpr
    rintro _ member G opened maps
    obtain rfl := mem_singleton_iff.mp member
    exact Eventually.of_forall fun _ _ _ => maps (mem_univ (⟨0,by simp⟩ : Ray))
  intro equal
  rw [equal] at limit
  have value : Tendsto (fun _ : Unit => (0 : ℝ)) (pure ()) (@nhds ℝ u.toTopologicalSpace 1) := by
    letI := u
    exact (wholeLimit.mp limit).tendsto_at (⟨1,by simp⟩ : Ray)
  rw [compatible] at value
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds value)
theorem problem_13_2_2_counterexample :
    SetOpen (id : (Ray → ℝ) → Ray → ℝ) {univ} ≠ rayTopology inferInstance :=
  rangeTestCollision inferInstance rfl
abbrev WholeRangeTestsMissEuclideanEvaluation := problem_13_2_2_counterexample -- 306:24-25 | The constant zero specializes to the inclusion for the whole test, unlike uniform convergence.
theorem problem_13_2_2_b :
    SetOpen (id : (Ray → ℝ) → Ray → ℝ) {univ} ≠ rayTopology CompressedDistance.toUniformSpace :=
  rangeTestCollision CompressedDistance.toUniformSpace example_11_1_2_topology
abbrev WholeRangeTestsMissCompressedEvaluation := problem_13_2_2_b -- 306:24-25 | Whole-range windows also differ from compressed uniform convergence.

section
variable [UniformSpace Y]
theorem example_13_2_2_inter (V : Set (Y × Y)) :
    TestRelation (id : (X → Y) → X → Y) univ V =
      ⋂ x : X, TestRelation id {x} V := by
  ext pair
  simp [TestRelation,p303_l42]
abbrev WholeEntourageIsIntersection := @example_13_2_2_inter -- 306:9-14 | The all-coordinate relation is the intersection of single-coordinate relations.
theorem finiteConvergence (read : F → X → Y) :
    TestUniformity read {S | S.Finite} = UniformSpace.comap read inferInstance := by
  have same := (UniformOnFun.isUniformEmbedding_toFun_finite X Y).comap_uniformity
  apply UniformSpace.ext
  rw [TestUniformity,p303_l53,uniformity_comap,← same,Filter.comap_comap]
  rfl
theorem example_13_2_2_le :
    TestUniformity (id : (X → Y) → X → Y) {univ} ≤ (inferInstance : UniformSpace (X → Y)) := by
  simpa [finiteConvergence,uniformSpace_comap_id] using
    (problem_13_2_3 (id : (X → Y) → X → Y) (tests := {S | S.Finite}) (larger := {univ})
      (fun _ _ => ⟨univ,rfl,subset_univ _⟩))
abbrev UniformConvergenceDominatesProduct := @example_13_2_2_le -- 306:5-12 | Uniform convergence refines the product uniformity.
theorem example_13_2_2_finite [Finite X] :
    TestUniformity (id : (X → Y) → X → Y) {univ} = (inferInstance : UniformSpace (X → Y)) := by
  simpa [finiteConvergence,uniformSpace_comap_id] using
    (problem_13_2_4 (id : (X → Y) → X → Y) (tests := {S | S.Finite}) (cofinal := {univ})
      ⟨singleton_subset_iff.mpr finite_univ,fun _ _ => ⟨univ,rfl,subset_univ _⟩⟩)
abbrev FiniteProductUniformityIsUniformConvergence := @example_13_2_2_finite -- 306:14-15 | The two uniformities coincide for finite domains.
theorem example_13_2_2_strict :
    TestUniformity (id : (ℕ → ℕ) → ℕ → ℕ) {univ} < (inferInstance : UniformSpace (ℕ → ℕ)) := by
  refine lt_of_le_of_ne example_13_2_2_le fun same => ?_
  have limit : Tendsto spike atTop (@nhds _ (TestTopology id {univ}) (fun _ => 0)) := by
    rw [TestTopology,p303_l54,same]
    exact spikeLimit
  obtain ⟨n,small⟩ := (Metric.tendstoUniformly_iff.mp (wholeLimit.mp limit) 1 zero_lt_one).exists
  simpa [spike,Nat.dist_eq] using small n
abbrev InfiniteProductMayMissWholeEntourage := example_13_2_2_strict -- 306:11-14 | Moving spikes distinguish the infinite product uniformity.
end

theorem problem_13_2_104 {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    {tests : Set (Set X)} (H : Subgroup (X →ᵤ[tests] G)) : IsTopologicalGroup H :=
  inferInstance
abbrev TestConvergenceSubgroupTopology := @problem_13_2_104 -- 307:14-20 | A subgroup with the abelian group uniformity on values inherits a group topology.
theorem problem_13_2_105 {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] {tests : Set (Set X)} (H : Submodule ℝ (X →ᵤ[tests] E))
    (bounded : ∀ f ∈ H, ∀ S ∈ tests, Bornology.IsVonNBounded ℝ (f '' S)) :
    IsTopologicalAddGroup H ∧ ContinuousSMul ℝ H :=
  ⟨inferInstance,UniformOnFun.continuousSMul_submodule_of_image_bounded ℝ X E H bounded⟩
abbrev TestBoundedVectorSubspaceTopology := @problem_13_2_105 -- 307:21-28 | Bounded test images make scalar multiplication jointly continuous on vector subspaces. | UniformOnFun.continuousSMul_submodule_of_image_bounded

def shrinkingLine (n : ℕ) (x : ℝ) := x / (n + 1 : ℝ)
theorem problem_13_2_106_limit : ¬ TendstoUniformly shrinkingLine (fun _ => 0) atTop := by
  intro limit
  obtain ⟨n,small⟩ := (Metric.tendstoUniformly_iff.mp limit 1 zero_lt_one).exists
  simpa [shrinkingLine,div_self (by positivity : (n:ℝ)+1 ≠ 0),Real.dist_eq]
    using small (n+1)
abbrev DividedIdentityNotUniformlyNull := problem_13_2_106_limit -- 307:29-31 | Dividing the identity by increasing integers fails to give uniform convergence.
theorem problem_13_2_106 : ¬ ContinuousSMul ℝ (ℝ →ᵤ ℝ) := by
  intro action
  have scalar : Tendsto (fun n : ℕ => 1 / (n+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have limit := scalar.smul
    (tendsto_const_nhds (x := UniformFun.ofFun (id : ℝ → ℝ)))
  rw [zero_smul] at limit
  apply problem_13_2_106_limit
  convert UniformFun.tendsto_iff_tendstoUniformly.mp limit using 1
  · funext n x
    change x / _ = (1 / _) * x
    ring
  · rfl
abbrev UniformTopologyFailsVectorScaling := problem_13_2_106 -- 307:29-31 | The whole function space does not have continuous real scalar multiplication in the uniform topology.

end Wilansky.TopologyForAnalysis.Chapter13
