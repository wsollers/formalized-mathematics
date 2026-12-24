import OSearcoid.MetricSpaces.Chapter13.Spaces
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Metric Chapter04 Chapter07 Chapter10 UniformSpace
universe u

theorem exercise_13_8_open : HomeomorphicSpaces (Ioo (0 : ℝ) 1) ℝ := by
  let affine : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun x => ⟨2*x.val-1, by constructor <;> linarith [x.property.1, x.property.2]⟩
      invFun := fun y => ⟨(y.val+1)/2, by constructor <;> linarith [y.property.1, y.property.2]⟩
      left_inv := fun _ => Subtype.ext (by dsimp; ring)
      right_inv := fun _ => Subtype.ext (by dsimp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨affine.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm⟩
abbrev TheOpenUnitIntervalIsHomeomorphicToTheLine := exercise_13_8_open

theorem punctureObstruction {X : Type*} [MetricSpace X] (x : X)
    (connected : IsPreconnected ({x}ᶜ : Set X)) : ¬ HomeomorphicSpaces X ℝ := by
  rintro ⟨pairing⟩
  have image := pairing.isPreconnected_image.mpr connected
  rw [image_compl_eq pairing.bijective, image_singleton] at image
  have between := isPreconnected_iff_ordConnected.mp image
  have below : pairing x - 1 ∈ ({pairing x}ᶜ : Set ℝ) := by
    change pairing x - 1 ≠ pairing x
    linarith
  have above : pairing x + 1 ∈ ({pairing x}ᶜ : Set ℝ) := by
    change pairing x + 1 ≠ pairing x
    linarith
  exact (between.out below above (show pairing x ∈ Icc (pairing x-1) (pairing x+1)
    by constructor <;> linarith)) rfl

theorem exercise_13_8_half : ¬ HomeomorphicSpaces (Ico (0 : ℝ) 1) ℝ := by
  let endpoint : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  apply punctureObstruction endpoint
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have image : Subtype.val '' ({endpoint}ᶜ : Set (Ico (0 : ℝ) 1)) = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x, different, rfl⟩
      exact ⟨x.property.1.lt_of_ne (fun equal => different (Subtype.ext equal.symm)), x.property.2⟩
    intro member
    exact ⟨⟨t, member.1.le, member.2⟩, fun equal => member.1.ne'
      (congrArg Subtype.val (show (⟨t, member.1.le, member.2⟩ : Ico (0 : ℝ) 1) = endpoint from equal)), rfl⟩
  rw [image]
  exact isPreconnected_Ioo
abbrev DeletingTheEndpointSeparatesTheHalfOpenIntervalFromTheLine := exercise_13_8_half

theorem exercise_13_8_closed : ¬ HomeomorphicSpaces (Icc (0 : ℝ) 1) ℝ := by
  rintro ⟨pairing⟩
  haveI := pairing.compactSpace
  exact (not_bddAbove_univ : ¬ BddAbove (univ : Set ℝ)) isCompact_univ.bddAbove
abbrev CompactnessSeparatesTheClosedIntervalFromTheLine := exercise_13_8_closed

private theorem noUniformInterval {S : Set ℝ} (inside : S ⊆ Icc 0 1) :
    ¬ UniformlyEquivalentSpaces S ℝ := by
  rintro ⟨pairing⟩
  have total : TotallyBounded (univ : Set S) := by
    rw [← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing,
      image_univ, Subtype.range_coe]
    exact isCompact_Icc.totallyBounded.subset inside
  have image := (theorem_13_6_2_ii_total pairing _).mpr total
  rw [image_univ, pairing.surjective.range_eq] at image
  exact not_bddAbove_univ image.isBounded.bddAbove

theorem exercise_13_11_open : ¬ UniformlyEquivalentSpaces (Ioo (0 : ℝ) 1) ℝ :=
  noUniformInterval Ioo_subset_Icc_self
abbrev TheOpenUnitIntervalIsNotUniformlyEquivalentToTheLine := exercise_13_11_open

theorem exercise_13_11_half : ¬ UniformlyEquivalentSpaces (Ico (0 : ℝ) 1) ℝ :=
  noUniformInterval Ico_subset_Icc_self
abbrev TheHalfOpenUnitIntervalIsNotUniformlyEquivalentToTheLine := exercise_13_11_half

theorem exercise_13_11_closed : ¬ UniformlyEquivalentSpaces (Icc (0 : ℝ) 1) ℝ :=
  noUniformInterval (Subset.refl _)
abbrev TheClosedUnitIntervalIsNotUniformlyEquivalentToTheLine := exercise_13_11_closed

theorem exercise_13_10 (X : Type u) [space : MetricSpace X] [LocallyCompactSpace X] :
    ∃ Y : Type u, ∃ metric : MetricSpace Y, completeFor metric ∧ @HomeomorphicSpaces X Y space metric := by
  let embed : X → Completion X := fun x => x
  have copy : Isometry embed := Completion.coe_isometry
  have opened := Chapter12.theorem_12_7_6 copy Completion.denseRange_coe
  have available := exercise_13_2 (countable_singleton (range embed))
    (by
      intro neighborhood member
      rw [mem_singleton_iff.mp member]
      exact opened)
  rw [sInter_singleton] at available
  obtain ⟨enhanced, same, complete⟩ := available
  obtain ⟨identity⟩ := p257_l04_topological same
  exact ⟨range embed, enhanced, complete,
    ⟨@Homeomorph.trans _ _ _ _ _ (underlyingTopology enhanced) copy.isEmbedding.toHomeomorph
      (@Homeomorph.symm _ _ (underlyingTopology enhanced) _ identity)⟩⟩
abbrev EveryLocallyCompactMetricSpaceHasACompleteHomeomorphicCopy := @exercise_13_10

end OSearcoid.MetricSpaces.Chapter13
