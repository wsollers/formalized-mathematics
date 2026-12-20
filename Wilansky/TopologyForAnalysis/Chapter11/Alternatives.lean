import Wilansky.TopologyForAnalysis.Chapter11.RealTests
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace Chapter07
open scoped Uniformity
variable {X : Type*}

theorem p225_l36 [UniformSpace X] : T0Space X ↔ T35Space X :=
  ⟨fun separated => ⟨separated,theorem_11_5_2⟩,fun separated => separated.toT0Space⟩
abbrev UniformSeparationEquivalentToTychonoff := @p225_l36 -- 225:35-37

theorem p233_l33 [UniformSpace X] {Y : Type*} [UniformSpace Y] (e : X ≃ᵤ Y) :
    (CompleteSpace X ↔ CompleteSpace Y) ∧
      (SequentialCompleteness X ↔ SequentialCompleteness Y) := by
  have transfer {A B : Type*} [UniformSpace A] [UniformSpace B] (h : A ≃ᵤ B)
      (complete : SequentialCompleteness B) : SequentialCompleteness A := by
    intro x small
    obtain ⟨b,limit⟩ := complete (h ∘ x) (by
      unfold CauchySeq
      rw [← Filter.map_map]
      exact Cauchy.map small h.uniformContinuous)
    refine ⟨h.symm b,?_⟩
    simpa [Function.comp_def] using (h.symm.continuous.tendsto b).comp limit
  exact ⟨e.completeSpace_iff,transfer e.symm,transfer e⟩
abbrev BothCompletenessPropertiesUniformlyInvariant := @p233_l33 -- 233:31-34 UniformEquiv.completeSpace_iff

theorem problem_11_3_22_c [t : TopologicalSpace X] (bounded : Chapter04.Pseudocompact X)
    (noncompact : ¬ CompactSpace X) (u : UniformSpace X) (same : u.toTopologicalSpace = t) :
    ¬ @CompleteSpace X u := by
  subst t
  exact fun complete => noncompact (@problem_11_3_22_b X u complete bounded)
abbrev NoncompactPseudocompactSpacesCannotBeUniformlyComplete := @problem_11_3_22_c -- 238:27-28

theorem problem_11_3_22_d [TopologicalSpace X] [T35Space X]
    (bounded : Chapter04.Pseudocompact X) (real : Chapter08.Realcompact X) : CompactSpace X :=
  Chapter08.problem_8_6_1_pseudo real bounded
abbrev PseudocompactRealcompactSpacesAreCompact := @problem_11_3_22_d -- 238:27-28

theorem p247_l48_a :
    ∃ u : UniformSpace ℝ, CountableUniformBase u ∧
      ¬ @SecondCountableTopology ℝ u.toTopologicalSpace := by
  letI : UniformSpace ℝ := ⊥
  refine ⟨⊥,?_,fun second => ?_⟩
  · change IsCountablyGenerated (𝓟 (diagonal ℝ))
    infer_instance
  · haveI : DiscreteTopology ℝ := ⟨rfl⟩
    exact not_countable (separableSpace_iff_countable.mp inferInstance)
abbrev CountableUniformBaseWithoutSecondCountability := p247_l48_a -- 247:47-48

theorem p247_l48_b :
    ∃ u : UniformSpace ℕ, @SecondCountableTopology ℕ u.toTopologicalSpace ∧
      @PseudoMetrizableSpace ℕ u.toTopologicalSpace ∧ ¬ CountableUniformBase u := by
  obtain ⟨u,same,notMetric⟩ := problem_11_4_3 (X := ℕ)
  refine ⟨u,?_,?_,mt (p247_l43 u).mpr notMetric⟩ <;> rw [same] <;> infer_instance
abbrev SecondCountableMetricTopologyWithoutCountableUniformBase := p247_l48_b -- 247:48-248:3

private def corner : BinaryCube := fun _ => true
private def horizontal (x : BinaryCube) := (x,corner)
private def vertical (y : BinaryCube) := (corner,y)
private def arms := horizontal '' thin false ∪ vertical '' thin false
private def firstArm : Set arms := {p | p.val.2 = corner}

private theorem missesCorner : corner ∉ thin false := by
  intro support
  obtain ⟨i,absent⟩ := (show {i : ℝ | true ≠ false}.Countable from support).exists_notMem
  exact absent Bool.true_ne_false

private theorem firstArmClopen : IsClopen firstArm := by
  have other : firstArmᶜ = {p : arms | p.val.1 = corner} := by
    ext p
    change (p.val.2 ≠ corner) ↔ p.val.1 = corner
    rcases p.property with ⟨x,hit,equal⟩ | ⟨x,hit,equal⟩
    · rw [← equal]
      exact ⟨fun impossible => (impossible rfl).elim,fun same _ => missesCorner
        ((show x = corner from same) ▸ hit)⟩
    · rw [← equal]
      exact ⟨fun _ => rfl,fun _ same => missesCorner ((show x = corner from same) ▸ hit)⟩
  refine ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const,
    isClosed_compl_iff.mp ?_⟩
  rw [other]
  exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

private theorem adjoiningCorner : corner ∈ closure (thin false) := by
  classical
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨indices,finite,inside⟩ := Chapter06.p119_l36 near
  let point := fun i => if i ∈ indices then true else false
  exact ⟨point,inside _ (fun _ member => if_pos member),
    finite.countable.mono fun i changed => Classical.byContradiction fun absent =>
      changed (if_neg absent)⟩

private theorem armTestNotUniform : ¬ UniformContinuous firstArm.boolIndicator := by
  intro uniform
  have diagonalMember : diagonal Bool ∈ 𝓤 Bool := Subset.rfl
  obtain ⟨U,member,inside⟩ := mem_comap.mp
    ((problem_11_2_5 _).mp uniform _ diagonalMember)
  obtain ⟨V,known,symmetric,short⟩ := comp_symm_of_uniformity member
  let joint := (corner,corner)
  have near := ball_mem_nhds joint known
  have along : Continuous horizontal := continuous_id.prodMk continuous_const
  have across : Continuous vertical := continuous_const.prodMk continuous_id
  obtain ⟨x,first,sparse⟩ := mem_closure_iff_nhds.mp adjoiningCorner (horizontal ⁻¹' ball joint V)
    (along.continuousAt.preimage_mem_nhds near)
  obtain ⟨y,last,rare⟩ := mem_closure_iff_nhds.mp adjoiningCorner (vertical ⁻¹' ball joint V)
    (across.continuousAt.preimage_mem_nhds near)
  let a : arms := ⟨horizontal x,Or.inl ⟨x,sparse,rfl⟩⟩
  let b : arms := ⟨vertical y,Or.inr ⟨y,rare,rfl⟩⟩
  have close : (a.val,b.val) ∈ U := short ⟨joint,symmetric first,last⟩
  have same : firstArm.boolIndicator a = firstArm.boolIndicator b := inside
    (show (a,b) ∈ Prod.map Subtype.val Subtype.val ⁻¹' U from close)
  have chosen := (firstArm.mem_iff_boolIndicator b).mpr
    (same.symm.trans ((firstArm.mem_iff_boolIndicator a).mp rfl))
  exact missesCorner ((show y = corner from chosen) ▸ rare)

theorem p244_l12 :
    ∃ (A : Type) (u v : UniformSpace A), @CountablyCompactSpace A u.toTopologicalSpace ∧
      @Chapter04.Pseudocompact A u.toTopologicalSpace ∧ EquivalentUniformities u v ∧ u ≠ v := by
  have compact := p154_l09.2.2.1
  have along : Continuous horizontal := continuous_id.prodMk continuous_const
  have across : Continuous vertical := continuous_const.prodMk continuous_id
  haveI : CountablyCompactSpace arms := isCountablyCompact_iff_countablyCompactSpace.mp
    ((compact.image along).union (compact.image across))
  have regular := (continuous_boolIndicator_iff_isClopen firstArm).mpr firstArmClopen
  let u := (inferInstance : UniformSpace arms)
  exact ⟨arms,u,u ⊓ WeakUniformity firstArm.boolIndicator,inferInstance,problem_7_1_114,
    (show (u ⊓ WeakUniformity firstArm.boolIndicator).toTopologicalSpace = u.toTopologicalSpace
      from (problem_11_4_9_a _).mpr regular).symm,
    fun same => armTestNotUniform ((problem_11_4_9_b _).mp same.symm)⟩
abbrev CountablyCompactSpaceWithDistinctCompatibleUniformities := p244_l12 -- 244:11-13 IsCountablyCompact.union
end Wilansky.TopologyForAnalysis.Chapter11
