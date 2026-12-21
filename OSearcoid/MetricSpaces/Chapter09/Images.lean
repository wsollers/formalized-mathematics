import OSearcoid.MetricSpaces.Chapter09.Contractions
import OSearcoid.MetricSpaces.Chapter09.Examples

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Function Metric Chapter02 Chapter06 Chapter07

theorem exercise_9_7 : definition_7_11_2 UpperRay ∧
    UniformContinuous (fun x : UpperRay => x.val⁻¹) ∧
    ¬ definition_7_11_2 (range (fun x : UpperRay => x.val⁻¹)) := by
  have estimate : PositiveLipschitzConstant 1 (fun x : UpperRay => x.val⁻¹) := by
    refine ⟨zero_lt_one, fun x y => ?_⟩
    have first : 0 < x.val := zero_lt_one.trans_le x.property
    have second : 0 < y.val := zero_lt_one.trans_le y.property
    have product := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ x.val from x.property) (show 1 ≤ y.val from y.property)
    change dist x.val⁻¹ y.val⁻¹ ≤ 1 * dist x.val y.val
    rw [one_mul, Real.dist_eq, Real.dist_eq, show x.val⁻¹-y.val⁻¹ =
      (y.val-x.val)/(x.val*y.val) by field_simp <;> ring, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos first second)]
    exact div_le_self (abs_nonneg _) product
  refine ⟨example_7_12_2_closed isClosed_Ici, (asLipschitz estimate).uniformContinuous, ?_⟩
  intro nearest
  have covered (n : ℕ) : reciprocal n ∈ range (fun x : UpperRay => x.val⁻¹) :=
    ⟨⟨(n:ℝ)+1, by simp⟩, by simp [reciprocal, one_div]⟩
  obtain ⟨x, zero⟩ := (closedOfNearest nearest).mem_of_tendsto example_6_1_7
    (Filter.Eventually.of_forall covered)
  exact (inv_pos.mpr (zero_lt_one.trans_le (show 1 ≤ x.val from x.property))).ne' zero
abbrev UniformImagesCanLoseTheNearestPointProperty := exercise_9_7

abbrev Origin := ({0} : Set ℝ)

theorem exercise_9_8_isometry :
    Isometry (Subtype.val : Origin → ℝ) ∧ IsOpen (univ : Set Origin) ∧
      ¬ IsOpen (Subtype.val '' (univ : Set Origin)) := by
  refine ⟨isometry_subtype_coe, isOpen_univ, ?_⟩
  rw [image_univ, Subtype.range_coe]
  exact not_isOpen_singleton (0:ℝ)
abbrev IsometricInclusionsNeedNotSendOpenSetsToOpenSets := exercise_9_8_isometry

theorem exercise_9_8_lipschitz :
    hasConstant (Subtype.val : Origin → ℝ) ∧ IsOpen (univ : Set Origin) ∧
      ¬ IsOpen (Subtype.val '' (univ : Set Origin)) :=
  ⟨⟨_, example_9_4_4 exercise_9_8_isometry.1⟩, exercise_9_8_isometry.2⟩
abbrev LipschitzImagesOfOpenSetsNeedNotBeOpen := exercise_9_8_lipschitz

theorem exercise_9_8_uniform :
    UniformContinuous (Subtype.val : Origin → ℝ) ∧ IsOpen (univ : Set Origin) ∧
      ¬ IsOpen (Subtype.val '' (univ : Set Origin)) :=
  ⟨exercise_9_8_isometry.1.uniformContinuous, exercise_9_8_isometry.2⟩
abbrev UniformImagesOfOpenSetsNeedNotBeOpen := exercise_9_8_uniform

theorem exercise_9_8_contraction :
    p177_l32 (fun _ : ℝ => (0:ℝ)) ∧ IsOpen (univ : Set ℝ) ∧
      ¬ IsOpen ((fun _ : ℝ => (0:ℝ)) '' univ) := by
  refine ⟨⟨1, le_rfl, zero_lt_one, fun x y => by simpa using (dist_nonneg (x := x) (y := y))⟩,
    isOpen_univ, ?_⟩
  simpa using not_isOpen_singleton (0:ℝ)
abbrev ContractionsNeedNotBeOpenMaps := exercise_9_8_contraction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {k : ℝ}
  (positive : 0 < k) (lower : ∀ a b, k * dist a b ≤ dist (f a) (f b))
include positive lower

theorem exercise_9_9_injective : Injective f := by
  intro a b equal
  by_contra different
  have strict := (mul_pos positive (dist_pos.mpr different)).trans_le (lower a b)
  simpa [equal] using strict
abbrev APositiveLowerDistanceFactorForcesInjectivity := @exercise_9_9_injective

theorem exercise_9_9_inverse :
    PositiveLipschitzConstant k⁻¹ (Equiv.ofInjective f (exercise_9_9_injective positive lower)).symm := by
  let pairing := Equiv.ofInjective f (exercise_9_9_injective positive lower)
  refine ⟨inv_pos.mpr positive, fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := pairing.surjective x
  obtain ⟨b, rfl⟩ := pairing.surjective y
  change dist (pairing.symm (pairing a)) (pairing.symm (pairing b)) ≤ k⁻¹ * dist (f a) (f b)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, le_inv_mul_iff₀ positive]
  exact lower a b
abbrev InverseOnTheRangeHasTheReciprocalLipschitzConstant := @exercise_9_9_inverse

theorem exercise_9_9_open (opened : IsOpen (range f)) : IsOpenMap f := by
  let pairing := Equiv.ofInjective f (exercise_9_9_injective positive lower)
  intro U domainOpen
  have inverse : Continuous pairing.symm := (asLipschitz (exercise_9_9_inverse positive lower)).continuous
  have equality : f '' U = Subtype.val '' (pairing.symm ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, inside, rfl⟩
      exact ⟨pairing x, by simpa using inside, rfl⟩
    rintro ⟨z, inside, rfl⟩
    exact ⟨pairing.symm z, inside, congrArg Subtype.val (pairing.apply_symm_apply z)⟩
  rw [equality]
  exact opened.isOpenMap_subtype_val _ (domainOpen.preimage inverse)
abbrev AnOpenRangeAndALowerDistanceBoundGiveAnOpenMap := @exercise_9_9_open

end OSearcoid.MetricSpaces.Chapter09
