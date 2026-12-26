import Wilansky.TopologyForAnalysis.Chapter11.CountableTests
import Wilansky.TopologyForAnalysis.Chapter08.RealComparisons
import Wilansky.TopologyForAnalysis.Chapter08.Saturation
import Mathlib.Topology.UniformSpace.DiscreteUniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Topology TopologicalSpace Filter UniformSpace Chapter04 Chapter08
open scoped Uniformity
variable {X : Type*} [TopologicalSpace X]

theorem compactUpsilon [T35Space X] :
    CompactSpace (↥(Upsilon X)) ↔ Pseudocompact X := by
  rw [← problem_8_6_1,← isCompact_iff_compactSpace]
  constructor
  · intro compact
    exact eq_univ_of_forall fun z => compact.isClosed.closure_subset
      (closure_mono p180_l43 (etaDense z))
  · rintro full
    rw [full]
    exact isCompact_univ

theorem problem_11_3_208_b :
    ∃ (A : Type) (u : UniformSpace A), @LocallyCompactSpace A u.toTopologicalSpace ∧
      ∀ v : UniformSpace A, EquivalentUniformities u v → ¬ @CompleteSpace A v := by
  obtain ⟨z,outside⟩ := betaNatOutside
  let D : Set (Beta ℕ) := {z}ᶜ
  obtain ⟨localSpace,hausdorff,change,_⟩ := problem_8_6_201_one outside
  have bounded : Pseudocompact D := compactUpsilon.mp change.symm.compactSpace
  have notCompact : ¬ CompactSpace D := by
    intro compact
    have closed : IsClosed D := (isCompact_iff_compactSpace.mpr compact).isClosed
    have inside : range eta ⊆ D := fun _ hit same => outside (same ▸ hit)
    exact closed.closure_subset (closure_mono inside (etaDense z)) rfl
  have topology := example_11_4_4_b (X := D)
  refine ⟨D,RealUniformity D,by rw [topology]; exact localSpace,?_⟩
  intro v same complete
  unfold EquivalentUniformities p223_l47 at same
  have compatible := same.symm.trans topology
  have compact := @problem_11_3_22_b D v complete (by rw [compatible]; exact bounded)
  rw [compatible] at compact
  exact notCompact compact
abbrev LocallyCompactWithoutCompatibleCompleteUniformity := problem_11_3_208_b -- 239:33-37

theorem p242_l30 :
    ∃ (A : Type) (t : TopologicalSpace A), ¬ @CompactSpace A t ∧
      ∃! u : UniformSpace A, u.toTopologicalSpace = t := by
  obtain ⟨z,outside⟩ := betaNatOutside
  let D : Set (Beta ℕ) := {z}ᶜ
  have inside : range eta ⊆ D := fun _ hit same => outside (same ▸ hit)
  obtain ⟨localSpace,hausdorff,change,_⟩ := problem_8_6_201_one outside
  obtain ⟨_,_,same⟩ := problem_8_5_8 outside
  have bounded : Pseudocompact D := compactUpsilon.mp change.symm.compactSpace
  refine ⟨D,inferInstance,fun compact => ?_,uniqueAtOnePoint bounded same⟩
  have closed : IsClosed D := (isCompact_iff_compactSpace.mpr compact).isClosed
  exact closed.closure_subset (closure_mono inside (etaDense z)) rfl
abbrev NoncompactPunctureWithUniqueUniformity := p242_l30 -- 242:29-31

theorem example_11_4_2_puncture :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : LocallyCompactSpace A) (_ : T2Space A),
      ¬ CompactSpace A ∧ BetaUniformity A = AlphaUniformity A := by
  obtain ⟨z,outside⟩ := betaNatOutside
  let D : Set (Beta ℕ) := {z}ᶜ
  obtain ⟨localSpace,hausdorff,same⟩ := problem_8_5_8 outside
  obtain ⟨_,_,change,_⟩ := problem_8_6_201_one outside
  have bounded : Pseudocompact D := compactUpsilon.mp change.symm.compactSpace
  refine ⟨D,inferInstance,localSpace,hausdorff,?_,
    (uniqueAtOnePoint bounded same).unique example_11_4_2_topology example_11_4_2_alphaTopology⟩
  intro compact
  have closed : IsClosed D := (isCompact_iff_compactSpace.mpr compact).isClosed
  have inside : range eta ⊆ D := fun _ hit equal => outside (equal ▸ hit)
  exact closed.closure_subset (closure_mono inside (etaDense z)) rfl
abbrev NoncompactAlphaEqualsBeta := example_11_4_2_puncture -- 242:49-50

theorem problem_11_5_3_hint :
    ∃ u : UniformSpace (Beta ℕ), @SeparableSpace (Beta ℕ) u.toTopologicalSpace ∧
      ¬ @SecondCountableTopology (Beta ℕ) u.toTopologicalSpace :=
  ⟨inferInstance,problem_8_3_203_b.1,problem_8_3_203_b.2.2⟩
abbrev SeparableStoneCechNaturalsWithoutCountableBase := problem_11_5_3_hint -- 254:42

theorem problem_11_5_102 :
    ∃ (u : UniformSpace ℕ) (z : Beta ℕ), u.toTopologicalSpace = ⊥ ∧
      ¬ SemimetrizableUniformity u ∧
      @SeparatedCompletion ℕ (↥(AddedNaturalPoint z)) u (RealUniformity (↥(AddedNaturalPoint z)))
        (naturalIn z) ∧ (range (naturalIn z))ᶜ = {added z} := by
  obtain ⟨z,outside⟩ := betaNatOutside
  let A := ↥(AddedNaturalPoint z)
  haveI : Countable A := (problem_8_3_103_count z).to_subtype
  let v := RealUniformity A
  let u := v.comap (naturalIn z)
  have induced := @IsUniformInducing.mk ℕ A u v (naturalIn z) rfl
  have dense : DenseRange (naturalIn z) := liftDense (subset_insert z _) etaDense
  have embedded : IsEmbedding (naturalIn z) := IsEmbedding.subtypeVal.of_comp_iff.mp etaEmbedding
  have topology : v.toTopologicalSpace = (inferInstance : TopologicalSpace A) := example_11_4_4_b
  have discrete : u.toTopologicalSpace = (inferInstance : TopologicalSpace ℕ) := by
    unfold u
    rw [UniformSpace.toTopologicalSpace_comap,topology]
    exact embedded.eq_induced.symm
  have sequential : @SequentialCompleteness ℕ u := by
    intro x small
    have mapped := @Cauchy.map ℕ A u v (map x atTop) (naturalIn z) small
      (@IsUniformInducing.uniformContinuous ℕ A u v (naturalIn z) induced)
    obtain ⟨a,limit⟩ := @CompleteSpace.complete A v
      (example_11_4_5.mpr theorem_8_6_3) _ mapped
    rw [topology,map_map] at limit
    obtain ⟨n,rfl⟩ := (problem_8_3_103_seq outside).1 (x := naturalIn z ∘ x)
      (fun _ => mem_range_self _) limit
    refine ⟨n,?_⟩
    rw [discrete,embedded.toIsInducing.nhds_eq_comap]
    exact tendsto_comap_iff.mpr limit
  refine ⟨u,z,discrete.trans DiscreteTopology.eq_bot,?_,
    ⟨⟨example_11_4_5.mpr theorem_8_6_3,
      @IsUniformEmbedding.mk ℕ A u v (naturalIn z) induced embedded.injective,
      by rw [topology]; exact dense⟩,
      by rw [topology]; infer_instance⟩,?_⟩
  · rintro ⟨d,same⟩
    have complete : @CompleteSpace ℕ u := by
      rw [← same] at sequential ⊢
      exact (@problem_11_3_1_b ℕ d).mpr sequential
    have separated : @T0Space A v.toTopologicalSpace := by rw [topology]; infer_instance
    have closed := @IsComplete.isClosed A v separated _
      ((@completeSpace_iff_isComplete_range ℕ A u v (naturalIn z) induced).mp complete)
    rw [topology] at closed
    exact (problem_8_3_103_seq outside).2 closed
  · ext p
    constructor
    · intro miss
      rcases p.property with equal | ⟨n,equal⟩
      · exact Subtype.ext equal
      · exact (miss ⟨n,Subtype.ext equal⟩).elim
    · rintro rfl ⟨n,equal⟩
      exact outside ⟨n,congrArg Subtype.val equal⟩
abbrev NonmetricNaturalUniformityWithOnePointCompletion := problem_11_5_102 -- 254:48-255:15

private theorem preRealcompactOfComplete {A : Type*} [UniformSpace A] [T0Space A]
    [CompleteSpace A] (real : Realcompact A) : PreRealcompact A := by
  haveI : T35Space A := @T35Space.mk _ _ inferInstance (theorem_11_5_2 (X := A))
  haveI : T35Space (Gamma A) :=
    @T35Space.mk _ _ inferInstance (theorem_11_5_2 (X := Gamma A))
  obtain ⟨h,_⟩ := theorem_11_5_6_b (theorem_11_5_6_a (X := A))
    (show SeparatedCompletion (id : A → A) from
      ⟨⟨inferInstance,⟨IsUniformInducing.id,Function.injective_id⟩,denseRange_id⟩,inferInstance⟩)
  exact lemma_8_6_3 real ⟨h,h.continuous⟩ ⟨h.symm,h.symm.continuous⟩ h.symm_apply_apply

theorem problem_11_5_107 :
    letI : UniformSpace ℝ := ⊥
    PreRealcompact ℝ ∧ ¬ RealUniformity ℝ ≤ (inferInstance : UniformSpace ℝ) := by
  letI : UniformSpace ℝ := ⊥
  haveI := problem_11_3_2_a ℝ
  exact ⟨preRealcompactOfComplete (problem_8_6_111 Cardinal.mk_real.le),
    problem_11_4_117_b.not_ge⟩
abbrev DiscretePreRealcompactStrictlyFinerThanRealTests := problem_11_5_107 -- 255:32-33

theorem problem_11_5_112_note [T35Space X] :
    CompactSpace X ↔ @NeumannComplete X (BetaUniformity X) := by
  constructor
  · intro compact
    exact @problem_11_5_110_a X (BetaUniformity X) (example_11_4_2_complete.mpr compact)
  · intro neumann
    have compact := neumann univ (@isClosed_univ X (BetaUniformity X).toTopologicalSpace)
      example_11_4_2_total
    rw [example_11_4_2_topology] at compact
    exact isCompact_univ_iff.mp compact
abbrev NeumannCompleteBetaExactlyOnCompactSpaces := @problem_11_5_112_note -- 255:56-58
end Wilansky.TopologyForAnalysis.Chapter11
