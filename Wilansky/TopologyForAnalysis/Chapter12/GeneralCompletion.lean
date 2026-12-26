import Wilansky.TopologyForAnalysis.Chapter12.GroupCompletion
import Wilansky.TopologyForAnalysis.Chapter12.InvariantMetrization
import Wilansky.TopologyForAnalysis.Chapter09.Absolute
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace Chapter02
open scoped Uniformity
universe u

variable {G : Type u} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]

private theorem denseExtensionCountable [FirstCountableTopology G]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : G →* H} (inducing : IsInducing f) (dense : DenseRange f) :
    FirstCountableTopology H := by
  haveI := theorem_12_1_4_regular (G := H)
  have lifted : IsDenseInducing f := ⟨inducing,dense⟩
  obtain ⟨V,basis⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have localBase : (𝓝 (f 1)).HasBasis (fun _ : ℕ => True) (fun n => closure (f '' V n)) := by
    constructor
    intro U
    constructor
    · intro near
      obtain ⟨C,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
      obtain ⟨n,_,small⟩ := basis.toHasBasis.mem_iff.mp
        (inducing.continuous.continuousAt.preimage_mem_nhds around)
      exact ⟨n,trivial,(closure_minimal (image_subset_iff.mpr small) closed).trans inside⟩
    rintro ⟨n,_,inside⟩
    exact mem_of_superset (lifted.closure_image_mem_nhds
      (basis.toHasBasis.mem_of_mem (i := n) trivial)) inside
  rw [map_one] at localBase
  haveI := localBase.isCountablyGenerated
  exact ⟨fun x => by rw [← map_mul_left_nhds_one x]; infer_instance⟩

theorem bilateralComplete_iff_of_surjective
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : G →* H} (induced : IsInducing f) (onto : Function.Surjective f) :
    @CompleteSpace G (BilateralStructure G) ↔ @CompleteSpace H (BilateralStructure H) := by
  have uniform := (@isUniformInducing_iff_uniformSpace G H (BilateralStructure G)
    (BilateralStructure H) f).mpr (p276_l30 (f := f) induced)
  exact @IsUniformInducing.completeSpace_congr G H (BilateralStructure G)
    (BilateralStructure H) f uniform onto

private theorem separatedComplete [T2Space G] [IsCompletelyPseudoMetrizableSpace G] :
    @CompleteSpace G (BilateralStructure G) := by
  letI := upgradeIsCompletelyPseudoMetrizable G
  obtain ⟨H,groupH,topologyH,lawH,e,separated,complete,embedding,dense⟩ :=
    theorem_12_2_4 (G := G)
  have countable := denseExtensionCountable (f := e) embedding.isInducing dense
  haveI : BaireSpace H := by
    suffices @BaireSpace H (BilateralStructure H).toTopologicalSpace by
      rwa [p262_l55] at this
    letI := BilateralStructure H
    haveI : IsCountablyGenerated (𝓤 H) := by
      change IsCountablyGenerated
        (comap (fun p : H × H => p.1⁻¹*p.2) (@nhds H topologyH 1) ⊓
          comap (fun p : H × H => p.2*p.1⁻¹) (@nhds H topologyH 1))
      infer_instance
    haveI : @IsCompletelyPseudoMetrizableSpace H (BilateralStructure H).toTopologicalSpace :=
      @IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable H
        (BilateralStructure H) complete inferInstance
    infer_instance
  have delta := Chapter09.completeImageDelta embedding (by rw [dense.closure_range]; exact isOpen_univ.isGδ)
  have full := problem_12_1_116 e.range dense delta
  exact (bilateralComplete_iff_of_surjective (f := e) embedding.isInducing
    (MonoidHom.range_eq_top.mp full)).mpr complete

theorem problem_12_2_208 [IsCompletelyPseudoMetrizableSpace G] :
    @CompleteSpace G (BilateralStructure G) := by
  letI := upgradeIsCompletelyPseudoMetrizable G
  let q : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  exact (bilateralComplete_iff_of_surjective (f := q) SeparationQuotient.isInducing_mk
    SeparationQuotient.surjective_mk).mpr separatedComplete
abbrev CompleteCompatibleSemimetricForcesBilateralCompleteness := @problem_12_2_208 -- 281:47-50

private theorem generalCompletion :
    ∃ (Y : Type u) (_ : Group Y) (s : TopologicalSpace Y) (_ : @IsTopologicalGroup Y s _)
      (e : G →* Y), @CompleteSpace Y (BilateralStructure Y) ∧ IsEmbedding e ∧ DenseRange e ∧
        ((∀ x y : G, x*y = y*x) → ∀ x y : Y, x*y = y*x) := by
  let q : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  obtain ⟨H,groupH,topologyH,lawH,f,separated,complete,embedding,dense⟩ :=
    theorem_12_2_4 (G := SeparationQuotient G)
  let inclusion := f.comp q
  have induced : IsInducing inclusion := embedding.isInducing.comp SeparationQuotient.isInducing_mk
  have full : DenseRange inclusion := by
    intro y
    apply closure_mono _ (dense y)
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk z
    exact ⟨x,rfl⟩
  let projection := MonoidHom.fst H G
  letI : TopologicalSpace (H × G) := TopologicalSpace.induced projection topologyH
  haveI : IsTopologicalGroup (H × G) := topologicalGroup_induced projection
  have first : IsInducing projection := ⟨rfl⟩
  let diagonal := inclusion.prod (MonoidHom.id G)
  refine ⟨H × G,inferInstance,inferInstance,inferInstance,diagonal,
    (bilateralComplete_iff_of_surjective (f := projection) first (fun y => ⟨(y,1),rfl⟩)).mpr complete,
    ⟨(first.of_comp_iff (f := diagonal)).mp induced,fun x y equal => congrArg Prod.snd equal⟩,?_,?_⟩
  · apply first.dense_iff.mpr
    intro p
    rw [← range_comp]
    exact full (projection p)
  intro commutes x y
  have commuteH : ∀ a b : H, a*b = b*a :=
    isClosed_property2 full (isClosed_eq continuous_mul (continuous_snd.mul continuous_fst))
      (fun a b => by rw [← map_mul,← map_mul,commutes])
  exact Prod.ext (commuteH _ _) (commutes _ _)

theorem problem_12_2_210 {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] :
    ∃ (Y : Type u) (_ : CommGroup Y) (s : TopologicalSpace Y) (_ : @IsTopologicalGroup Y s _)
      (e : A →* Y), @CompleteSpace Y (BilateralStructure Y) ∧ IsEmbedding e ∧ DenseRange e := by
  obtain ⟨Y,groupY,topologyY,lawY,e,complete,embedding,dense,commutes⟩ := generalCompletion (G := A)
  let commutative : CommGroup Y := { groupY with mul_comm := commutes mul_comm }
  exact ⟨Y,commutative,topologyY,lawY,e,complete,embedding,dense⟩
abbrev CommutativeGroupCompletionWithoutSeparation := @problem_12_2_210 -- 281:54-56

private theorem bilateralMetric [FirstCountableTopology G] :
    ∃ m : PseudoMetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      BilateralSemimetric (@dist G m.toDist) := by
  obtain ⟨m,compatible,left⟩ := theorem_12_2_3 (G := G)
  have same : m.toUniformSpace.toTopologicalSpace = t :=
    (congrArg (fun u : UniformSpace G => u.toTopologicalSpace) compatible).trans theorem_12_1_1.2
  let d := @dist G m.toDist
  have law := @distSemimetric G m
  let D (x y : G) := d x y + d x⁻¹ y⁻¹
  have valid : IsSemimetric D := by
    refine ⟨fun x y => add_nonneg (law.nonnegative x y) (law.nonnegative _ _),
      fun x y => congrArg₂ (· + ·) (law.symmetric x y) (law.symmetric _ _),
      fun x => by simp only [D,d,law.diagonal,add_zero],fun x y z => ?_⟩
    unfold D
    linarith [law.triangle x y z,law.triangle x⁻¹ y⁻¹ z⁻¹]
  refine ⟨asSpace valid,?_,d,law,left,fun _ _ => rfl⟩
  apply TopologicalSpace.ext_nhds
  intro x
  have basic : (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | d y x < r}) := by
    rw [← same]
    exact @Metric.nhds_basis_ball G m x
  have inverse : (𝓝 x⁻¹).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | d y x⁻¹ < r}) := by
    rw [← same]
    exact @Metric.nhds_basis_ball G m x⁻¹
  refine le_antisymm (basic.ge_iff.mpr fun r positive => ?_)
    ((@Metric.nhds_basis_ball G (asSpace valid) x).ge_iff.mpr fun r positive => ?_)
  · exact mem_of_superset (@Metric.ball_mem_nhds G (asSpace valid) x r positive)
      (fun y hit => (le_add_of_nonneg_right (law.nonnegative y⁻¹ x⁻¹)).trans_lt hit)
  filter_upwards [basic.mem_of_mem (half_pos positive),
    continuous_inv.continuousAt.preimage_mem_nhds (inverse.mem_of_mem (half_pos positive))]
    with y first second
  exact show d y x + d y⁻¹ x⁻¹ < r from by
    simpa only [add_halves] using add_lt_add first second

theorem problem_12_2_202 [FirstCountableTopology G] :
    ∃ (Y : Type u) (_ : Group Y) (m : PseudoMetricSpace Y)
      (_ : @IsTopologicalGroup Y m.toUniformSpace.toTopologicalSpace _) (e : G →* Y),
      BilateralSemimetric (@dist Y m.toDist) ∧ @CompleteSpace Y m.toUniformSpace ∧
        IsEmbedding e ∧ DenseRange e := by
  obtain ⟨Y,groupY,topologyY,lawY,e,complete,embedding,dense,_⟩ := generalCompletion (G := G)
  haveI := denseExtensionCountable (f := e) embedding.isInducing dense
  obtain ⟨m,same,bilateral⟩ := bilateralMetric (G := Y)
  subst topologyY
  exact ⟨Y,groupY,m,lawY,e,bilateral,by rw [example_12_1_8 bilateral]; exact complete,
    embedding,dense⟩
abbrev SemimetricGroupsHaveBilateralSemimetricCompletions := @problem_12_2_202 -- 281:21-28

theorem p273_l33 [IsCountablyGenerated (𝓝 (1 : G))] :
    ∃ m : PseudoMetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      BilateralSemimetric (@dist G m.toDist) := by
  haveI : FirstCountableTopology G := ⟨fun x => by
    rw [← map_mul_left_nhds_one x]
    infer_instance⟩
  exact bilateralMetric
abbrev CountabilityAtIdentityAlsoGivesBilateralDistance := @p273_l33 -- 273:32-36

private def stableConjugation (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  ∀ u x : ℕ → G, @Cauchy G (LeftStructure G) (map u atTop) → Tendsto x atTop (𝓝 1) →
    Tendsto (fun n => u n * x n * (u n)⁻¹) atTop (𝓝 1)

private theorem rightFromConjugation [FirstCountableTopology G] (stable : stableConjugation G)
    {F : Filter G} (small : @Cauchy G (LeftStructure G) F) :
    @Cauchy G (RightStructure G) F := by
  refine (@Filter.HasBasis.cauchy_iff G (RightStructure G) _ _ _
    problem_12_1_18_a F).mpr ⟨small.1,?_⟩
  letI := LeftStructure G
  intro U near
  by_contra failure
  push_neg at failure
  obtain ⟨V,basis⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose A member close using fun i => (theorem_12_1_1.1.cauchy_iff.mp small).2
    (V i) (basis.toHasBasis.mem_of_mem trivial)
  let B (n : ℕ) := {z | ∀ i ≤ n, z ∈ A i}
  have valid (n : ℕ) : B n ∈ F := by
    induction n with
    | zero => simpa [B] using member 0
    | succ n previous =>
      filter_upwards [previous,member n.succ] with z earlier last
      intro i bound
      rcases Nat.eq_or_lt_of_le bound with rfl | less
      · exact last
      exact earlier i (Nat.le_of_lt_succ less)
  choose u hitU v hitV far using fun n => failure (B n) (valid n)
  have cauchy : @Cauchy G (LeftStructure G) (map u atTop) := by
    refine theorem_12_1_1.1.cauchy_iff.mpr ⟨by infer_instance,fun W around => ?_⟩
    obtain ⟨i,_,inside⟩ := basis.toHasBasis.mem_iff.mp around
    refine ⟨A i,mem_map.mpr (mem_of_superset (Ici_mem_atTop i) (fun n large =>
      hitU n i large)),fun a ha b hb => inside (close i a ha b hb)⟩
  have null : Tendsto (fun n => (u n)⁻¹ * v n) atTop (𝓝 1) := by
    intro W around
    obtain ⟨i,_,inside⟩ := basis.toHasBasis.mem_iff.mp around
    change ∀ᶠ n in atTop, (u n)⁻¹ * v n ∈ W
    filter_upwards [eventually_ge_atTop i] with n large
    exact inside (close i _ (hitU n i large) _ (hitV n i large))
  obtain ⟨n,conflict⟩ := ((stable _ _ cauchy null).eventually_mem near).exists
  apply far n
  change v n * (u n)⁻¹ ∈ U
  simpa using conflict

theorem problem_12_2_204 [FirstCountableTopology G] :
    (∃ (Y : Type u) (_ : Group Y) (s : TopologicalSpace Y) (_ : @IsTopologicalGroup Y s _)
      (e : G →* Y), @CompleteSpace Y (LeftStructure Y) ∧ IsEmbedding e ∧ DenseRange e) ↔
    ∀ u x : ℕ → G, @Cauchy G (LeftStructure G) (map u atTop) → Tendsto x atTop (𝓝 1) →
      Tendsto (fun n => u n * x n * (u n)⁻¹) atTop (𝓝 1) := by
  constructor
  · rintro ⟨Y,groupY,spaceY,lawY,e,complete,embedding,_⟩ u x small limit
    exact problem_12_2_201 (cauchy_inf_uniformSpace.mpr
      ⟨small,(p276_l27 (f := e) embedding.isInducing complete _).mp small⟩) limit
  intro stable
  obtain ⟨Y,groupY,spaceY,lawY,e,complete,embedding,dense,_⟩ := generalCompletion (G := G)
  refine ⟨Y,groupY,spaceY,lawY,e,?_,embedding,dense⟩
  apply @completeSpace_extension Y G (LeftStructure Y) (LeftStructure G) e
    (inducedLeft (f := e) embedding.isInducing) dense
  intro F small
  have both : @Cauchy G (BilateralStructure G) F :=
    cauchy_inf_uniformSpace.mpr ⟨small,rightFromConjugation stable small⟩
  have same := p276_l30 (f := e) embedding.isInducing
  letI := BilateralStructure G
  letI := BilateralStructure Y
  have comparison : IsUniformInducing e := isUniformInducing_iff_uniformSpace.mpr same
  obtain ⟨y,limit⟩ := @CompleteSpace.complete Y (BilateralStructure Y) complete _
    (comparison.cauchy_map_iff.mpr both)
  rw [p262_l55] at limit
  exact ⟨y,limit⟩
abbrev LeftCompletionExactlyUnderMovingConjugationTest := @problem_12_2_204 -- 281:33-34 completeSpace_extension

end Wilansky.TopologyForAnalysis.Chapter12
