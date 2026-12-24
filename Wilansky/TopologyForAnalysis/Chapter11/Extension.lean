import Wilansky.TopologyForAnalysis.Chapter11.Completeness
import Wilansky.TopologyForAnalysis.Chapter11.Diagonal
import Mathlib.Topology.UniformSpace.AbstractCompletion

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X Y : Type*} [UniformSpace X] [UniformSpace Y] {S : Set X}

theorem theorem_11_3_4 [CompleteSpace Y] (dense : Dense S) {g : S → Y}
    (uniform : UniformContinuous g) :
    ∃ G : X → Y, UniformContinuous G ∧ ∀ s : S, G s = g s := by
  classical
  let G (x : X) := if hit : x ∈ S then g ⟨x,hit⟩ else dense.extend g x
  have tied (x : X) : Inseparable (dense.extend g x) (G x) := by
    unfold G
    split
    · rename_i hit
      exact dense.isDenseInducing_val.inseparable_extend (f := g) (a := ⟨x,hit⟩)
        uniform.continuous.continuousAt
    · exact Inseparable.rfl
  refine ⟨G,?_,fun s => by simp [G,s.property]⟩
  apply (problem_11_2_5 G).mpr
  intro U member
  obtain ⟨V,known,small⟩ := comp3_mem_uniformity member
  apply mem_of_superset ((problem_11_2_5 _).mp (dense.uniformContinuous_extend uniform) V known)
  rintro ⟨x,y⟩ close
  exact small ⟨dense.extend g x,(𝓤 Y).basis_sets.inseparable_iff_uniformity.mp (tied x).symm V known,
    dense.extend g y,close,(𝓤 Y).basis_sets.inseparable_iff_uniformity.mp (tied y) V known⟩
abbrev DenseExtensionEvenWithoutSeparation := @theorem_11_3_4 -- 234:29-235:27 Dense.uniformContinuous_extend

theorem p234_l25 (dense : Dense S) {g : S → ℝ} (uniform : UniformContinuous g) :
    ∃ G : X → ℝ, UniformContinuous G ∧ ∀ s : S, G s = g s := theorem_11_3_4 dense uniform
abbrev UniformRealExtension := @p234_l25 -- 234:25-28
theorem p234_l40 (dense : Dense S) (x : X) :
    (𝓝[S] x).NeBot ∧ Cauchy (𝓝[S] x) :=
  ⟨mem_closure_iff_clusterPt.mp (dense x),
    cauchy_nhds.mono' (mem_closure_iff_clusterPt.mp (dense x)) nhdsWithin_le_nhds⟩
abbrev DenseTraceCauchy := @p234_l40 -- 234:39-48
theorem p235_l28 [T0Space Y] (dense : Dense S) {g h : X → Y}
    (first : Continuous g) (second : Continuous h) (same : EqOn g h S) : g = h :=
  funext fun x => (same.closure first second) (dense x)
abbrev UniqueContinuousExtension := @p235_l28 -- 235:28-32 Set.EqOn.closure
theorem problem_11_3_10 (dense : Dense S) {g : X → Y} (continuous : Continuous g)
    (uniform : UniformContinuous (fun s : S => g s)) : UniformContinuous g := by
  apply (problem_11_2_5 _).mpr
  intro W member
  obtain ⟨V,⟨known,closed⟩,small⟩ := uniformity_hasBasis_closed.mem_iff.mp member
  obtain ⟨U,ambient,inside⟩ := mem_comap.mp ((problem_11_2_5 _).mp uniform V known)
  have closedPullback := closed.preimage (continuous.prodMap continuous)
  apply mem_of_superset (interior_mem_uniformity ambient)
  intro pair hit
  apply preimage_mono small
  apply closedPullback.closure_subset
  apply closure_mono (s := interior U ∩ S ×ˢ S)
  · rintro ⟨x,y⟩ ⟨openHit,left,right⟩
    have ambientHit : (x,y) ∈ U := interior_subset openHit
    exact inside (show ((⟨x,left⟩ : S),(⟨y,right⟩ : S)) ∈
      Prod.map ((↑) : S → X) ((↑) : S → X) ⁻¹' U from ambientHit)
  · exact isOpen_interior.inter_closure ⟨hit,dense.prod dense pair⟩
abbrev DenseUniformRestrictionSuffices := @problem_11_3_10 -- 237:18-21 uniformity_hasBasis_closed

def densePackage [CompleteSpace X] [T0Space X] (dense : Dense S) : AbstractCompletion S :=
  ⟨X,Subtype.val,inferInstance,inferInstance,inferInstance,isUniformInducing_val S,dense.denseRange_val⟩

theorem problem_11_3_11 [CompleteSpace X] [CompleteSpace Y] [T0Space X] [T0Space Y]
    {T : Set Y} (source : Dense S) (target : Dense T) (e : S ≃ᵤ T) : Nonempty (X ≃ᵤ Y) :=
  ⟨(densePackage source).mapEquiv (densePackage target) e⟩
abbrev DenseUniformEquivalenceExtends := @problem_11_3_11 -- 237:22-28 AbstractCompletion.mapEquiv

theorem example_11_3_1 : CompleteSpace ℝ ∧ ¬ @CompleteSpace ℝ CompressedDistance.toUniformSpace ∧
    (inferInstance : UniformSpace ℝ) < CompressedDistance.toUniformSpace := by
  refine ⟨inferInstance,fun complete => ?_,example_11_1_2_strict⟩
  have inducing := @IsUniformInducing.mk ℝ (Ioo (-1:ℝ) 1) CompressedDistance.toUniformSpace
    inferInstance Chapter04.LineToOpenInterval rfl
  have intervalComplete := (@IsUniformInducing.completeSpace_congr ℝ (Ioo (-1:ℝ) 1)
    CompressedDistance.toUniformSpace inferInstance Chapter04.LineToOpenInterval inducing
    Chapter04.LineToOpenInterval.surjective).mp complete
  have closed := (completeSpace_coe_iff_isComplete.mp intervalComplete).isClosed
  have boundary : (1:ℝ) ∈ closure (Ioo (-1:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]; norm_num
  exact lt_irrefl _ (closed.closure_subset boundary).2
abbrev CompressionDestroysCompleteness := example_11_3_1 -- 234:8-13 IsUniformInducing.completeSpace_congr

def p238_l30 (X : Type*) [UniformSpace X] :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsComplete K
abbrev UniformLocalCompleteness := p238_l30 -- 238:30

theorem problem_11_3_102_a (locality : UniformLocalCompleteness X) (opened : IsOpen S) :
    UniformLocalCompleteness S := by
  intro x U near
  obtain ⟨V,ambient,trace⟩ := (mem_nhds_subtype S x U).mp near
  obtain ⟨K,around,small,complete⟩ := locality x.val _ (inter_mem ambient (opened.mem_nhds x.property))
  refine ⟨Subtype.val ⁻¹' K,continuous_subtype_val.continuousAt.preimage_mem_nhds around,
    fun _ hit => trace (small hit).1,Subtype.isComplete_iff.mpr ?_⟩
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact small.trans inter_subset_right)]
  exact complete
abbrev UniformLocalCompletenessOpen := @problem_11_3_102_a -- 238:30 Subtype.isComplete_iff
theorem problem_11_3_102_b (locality : UniformLocalCompleteness X) (closed : IsClosed S) :
    UniformLocalCompleteness S := by
  intro x U near
  obtain ⟨V,ambient,trace⟩ := (mem_nhds_subtype S x U).mp near
  obtain ⟨K,around,small,complete⟩ := locality x.val V ambient
  refine ⟨Subtype.val ⁻¹' K,continuous_subtype_val.continuousAt.preimage_mem_nhds around,
    fun _ hit => trace (small hit),Subtype.isComplete_iff.mpr ?_⟩
  rw [image_preimage_eq_inter_range,Subtype.range_coe]
  intro F cauchy supported
  have hit := le_principal_iff.mp supported
  obtain ⟨x,member,limit⟩ := complete F cauchy (le_principal_iff.mpr (mem_of_superset hit inter_subset_left))
  haveI := cauchy.1
  exact ⟨x,⟨member,closed.mem_of_tendsto (tendsto_id.mono_left limit)
    (mem_of_superset hit inter_subset_right)⟩,limit⟩
abbrev UniformLocalCompletenessClosed := @problem_11_3_102_b -- 238:30
theorem problem_11_3_102_c [CompleteSpace X] : UniformLocalCompleteness X := by
  intro x U near
  obtain ⟨K,around,closed,small⟩ := exists_mem_nhds_isClosed_subset near
  exact ⟨K,around,small,closed.isComplete⟩
abbrev CompleteUniformSpaceLocallyComplete := @problem_11_3_102_c -- 238:30
theorem problem_11_3_102_d [T0Space X] (dense : Dense S) (locality : UniformLocalCompleteness S) :
    IsOpen S := by
  apply isOpen_iff_mem_nhds.mpr
  intro x member
  obtain ⟨K,near,_,complete⟩ := locality ⟨x,member⟩ univ univ_mem
  obtain ⟨V,ambient,trace⟩ := (mem_nhds_subtype S ⟨x,member⟩ K).mp near
  apply mem_of_superset (interior_mem_nhds.mpr ambient)
  intro y hit
  have contained : interior V ∩ S ⊆ Subtype.val '' K :=
    fun z both => ⟨⟨z,both.2⟩,trace (show z ∈ V from interior_subset both.1),rfl⟩
  obtain ⟨z,_,rfl⟩ := (Subtype.isComplete_iff.mp complete).isClosed.closure_subset
    (closure_mono contained (isOpen_interior.inter_closure ⟨hit,dense y⟩))
  exact z.property
abbrev DenseSeparatedLocallyCompleteOpen := @problem_11_3_102_d -- 238:30
theorem problem_11_3_102_e [LocallyCompactSpace X] : UniformLocalCompleteness X := by
  intro x U near
  obtain ⟨K,around,small,compact⟩ := local_compact_nhds near
  exact ⟨K,around,small,compact.isComplete⟩
abbrev UniformLocalCompactnessImpliesLocalCompleteness := @problem_11_3_102_e -- 238:30 local_compact_nhds

theorem problem_11_3_109 :
    letI := Chapter04.ExcludedPointTopology false
    ∃ F : Filter Bool, F.NeBot ∧ F ≤ 𝓝 false ∧ ClusterPt true F ∧ ¬ F ≤ 𝓝 true := by
  letI := Chapter04.ExcludedPointTopology false
  refine ⟨⊤,inferInstance,?_,by unfold ClusterPt; simp,?_⟩
  · intro U near
    obtain ⟨V,inside,opened,hit⟩ := mem_nhds_iff.mp near
    rw [opened hit] at inside
    exact mem_top.mpr (univ_subset_iff.mp inside)
  · intro limit
    have opened : IsOpen ({true} : Set Bool) := fun impossible => (Bool.false_ne_true impossible).elim
    exact Bool.false_ne_true (mem_top_iff_forall.mp (limit (opened.mem_nhds rfl)) false)
abbrev ConvergentFilterMayMissCluster := problem_11_3_109 -- 239:5-8

theorem problem_11_3_202 :
    letI : UniformSpace Bool := ⊥
    ¬ Cauchy (⊤ : Filter Bool) ∧
      ∀ x : Chapter03.TrivialIndex Bool → Bool, UniformCauchyNet x := by
  letI : UniformSpace Bool := ⊥
  constructor
  · intro small
    obtain ⟨A,full,inside⟩ := (cauchy_iff.mp small).2 (diagonal Bool) Subset.rfl
    have same : (false,true) ∈ diagonal Bool :=
      inside ⟨mem_top_iff_forall.mp full false,mem_top_iff_forall.mp full true⟩
    exact Bool.false_ne_true same
  · intro x U member
    let i : Chapter03.TrivialIndex Bool := ⟨univ,univ_mem⟩
    have unique (j : Chapter03.TrivialIndex Bool) : j = i := Subtype.ext (mem_top.mp j.property)
    exact ⟨i,fun j _ k _ => mem_uniformity_of_eq member (congrArg x ((unique j).trans (unique k).symm))⟩
abbrev NonCauchyWithOnlyCauchySelections := problem_11_3_202 -- 239:19-21

end Wilansky.TopologyForAnalysis.Chapter11
