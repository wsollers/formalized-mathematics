import OSearcoid.MetricSpaces.Chapter08.Separation
import OSearcoid.MetricSpaces.Chapter04.Subspaces
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Function Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

abbrev definition_8_4_1_open (f : X → Y) := IsOpenMap f
abbrev OpenMapping := @definition_8_4_1_open
abbrev definition_8_4_1_closed (f : X → Y) := IsClosedMap f
abbrev ClosedMapping := @definition_8_4_1_closed

theorem p302_l23 (X : Type*) (x : X) (r : ℝ) (positive : 0 < r) :
    letI := (example_1_1_7 X).toSpace
    closedBall x r = {x} ∨ closedBall x r = univ := by
  classical
  letI := (example_1_1_7 X).toSpace
  rcases lt_or_ge r 1 with small | large
  · left; ext y
    change discrete y x ≤ r ↔ y = x
    by_cases equal : y = x <;> simp [discrete, equal, positive.le, small.not_ge]
  right
  apply eq_univ_of_forall
  intro y
  change discrete y x ≤ r
  unfold discrete; split <;> linarith
abbrev PositiveClosedBallsInTheUnitDiscreteMetric := p302_l23

theorem p302_l25 (nondiscrete : ¬ DiscreteTopology X) :
    let sourceTopology : TopologicalSpace X := inferInstance
    let target := (example_1_1_7 X).toSpace
    (¬ @Continuous X X sourceTopology (underlyingTopology target) id) ∧
      ∀ x : X, ∀ r > 0, IsClosed[sourceTopology] (id ⁻¹' (letI := target; closedBall x r)) := by
  constructor
  · intro continuous
    apply nondiscrete
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    letI : Nonempty X := ⟨x⟩
    exact continuous_def.mp continuous {x} (((example_4_3_6 X).2.2 {x}).2)
  intro x r positive
  rcases p302_l23 X x r positive with singleton | all
  · rw [singleton, preimage_id]; exact isClosed_singleton
  rw [all, preimage_univ]; exact isClosed_univ
abbrev NondiscreteToDiscreteIdentityPassesOnlyTheClosedBallTest := @p302_l25

theorem exercise_8_5 :
    let sourceTopology : TopologicalSpace ℚ := inferInstance
    ∃ target : MetricSpace ℚ, (¬ @Continuous ℚ ℚ sourceTopology (underlyingTopology target) id) ∧
      ∀ x : ℚ, ∀ r > 0, IsClosed[sourceTopology]
        (id ⁻¹' (@Metric.closedBall ℚ target.toPseudoMetricSpace x r)) :=
  ⟨(example_1_1_7 ℚ).toSpace, p302_l25 exercise_4_15.2⟩
abbrev ClosedBallPreimagesDoNotTestContinuity := exercise_8_5

theorem p302_l37 (injective : Injective f) (U : Set X) :
    (Equiv.ofInjective f injective).symm ⁻¹' U = Subtype.val ⁻¹' (f '' U) := by
  ext y
  obtain ⟨x, rfl⟩ := (Equiv.ofInjective f injective).surjective y
  rw [mem_preimage, Equiv.symm_apply_apply]
  change x ∈ U ↔ f x ∈ f '' U
  exact injective.mem_set_image.symm
abbrev InversePreimageIsTheRelativeDirectImage := @p302_l37

theorem exercise_8_9 (injective : Injective f) (opened : IsOpenMap f) :
    Continuous (Equiv.ofInjective f injective).symm := by
  apply continuous_def.mpr
  intro U openU
  rw [p302_l37]
  exact (opened _ openU).preimage continuous_subtype_val
abbrev InjectiveOpenMapHasContinuousInverseOnItsRange := @exercise_8_9

theorem exercise_8_17 : IsOpenMap f ↔ ∀ x : X, ∀ r > 0, IsOpen (f '' ball x r) := by
  refine ⟨fun opened _ _ _ => opened _ isOpen_ball, fun test U openU => ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, inside, rfl⟩
  obtain ⟨r, positive, included⟩ := Metric.isOpen_iff.mp openU x inside
  exact mem_of_superset ((test x r positive).mem_nhds
    (mem_image_of_mem f (mem_ball_self positive))) (image_mono included)
abbrev OpenMappingExactlyByOpenImagesOfBalls := @exercise_8_17

theorem p303_l16 (bijection : Bijective f) (S : Set X) : f '' Sᶜ = (f '' S)ᶜ :=
  image_compl_eq bijection
abbrev BijectionsCommuteWithComplementOfAnImage := @p303_l16

theorem exercise_8_19 (bijection : Bijective f) : IsOpenMap f ↔ IsClosedMap f := by
  constructor
  · intro opened F closed
    have result := opened _ closed.isOpen_compl
    rwa [p303_l16 bijection, isOpen_compl_iff] at result
  intro closed U opened
  have result := closed _ opened.isClosed_compl
  rwa [p303_l16 bijection, isClosed_compl_iff] at result
abbrev BijectiveOpenMapsAreExactlyClosedMaps := @exercise_8_19

theorem restrictedImage (f : X → Y) (S V : Set X) :
    S.restrict f '' (Subtype.val ⁻¹' V) = f '' (V ∩ S) := by
  ext y
  constructor
  · rintro ⟨x, member, rfl⟩
    exact ⟨x, ⟨member, x.property⟩, rfl⟩
  rintro ⟨x, ⟨inside, belongs⟩, rfl⟩
  exact ⟨⟨x, belongs⟩, inside, rfl⟩

theorem exercise_8_21 (opened : IsOpenMap f) (S : Set X) (imageOpen : IsOpen (f '' S))
    (saturated : f ⁻¹' (f '' S) ⊆ S) :
    (∀ V : Set X, IsOpen V → f '' (V ∩ S) = f '' V ∩ f '' S ∧
      IsOpen (f '' V ∩ f '' S)) ∧ IsOpenMap (S.restrict f) := by
  have trace (V : Set X) (openV : IsOpen V) :
      f '' (V ∩ S) = f '' V ∩ f '' S ∧ IsOpen (f '' V ∩ f '' S) := by
    refine ⟨Subset.antisymm (image_inter_subset _ _ _) ?_, (opened V openV).inter imageOpen⟩
    rintro _ ⟨⟨x, inside, rfl⟩, member⟩
    exact ⟨x, ⟨inside, saturated member⟩, rfl⟩
  refine ⟨trace, fun U openU => ?_⟩
  obtain ⟨V, openV, rfl⟩ := (theorem_4_4_1 _ _).mp openU
  rw [restrictedImage, (trace V openV).1]
  exact (trace V openV).2
abbrev SaturationByFibersSufficesForOpenRestriction := @exercise_8_21

theorem exercise_8_20 (opened : IsOpenMap f) (injective : Injective f) (S : Set X) :
    IsOpenMap (S.restrict f) ↔ IsOpen (f '' S) := by
  constructor
  · intro restricted
    have result := restricted (Subtype.val ⁻¹' (univ : Set X)) isOpen_univ
    simpa only [restrictedImage, univ_inter] using result
  exact fun imageOpen => (exercise_8_21 opened S imageOpen
    (by rw [preimage_image_eq _ injective])).2
abbrev InjectiveOpenRestrictionExactlyWhenItsImageIsOpen := @exercise_8_20

theorem p153_l12 : range rationalMark = ({0, 1} : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases rational : x ∈ rationalLine
    · simp [p302_l20.1 rational]
    simp [p302_l20.2 rational]
  obtain ⟨t, irrational⟩ := (example_4_2_3 ℝ).2.2.nonempty
  rintro (rfl | one)
  · exact ⟨t, p302_l20.2 irrational⟩
  rw [mem_singleton_iff] at one
  exact ⟨_, (p302_l20.1 (mem_range_self (0:ℚ))).trans one.symm⟩
abbrev RationalMarkHasExactlyTwoValues := p153_l12

theorem question_8_4_2_real :
    ¬ IsOpenMap rationalMark ∧ IsClosedMap rationalMark ∧ ¬ Continuous rationalMark := by
  have finite : (range rationalMark).Finite := by rw [p153_l12]; exact (finite_singleton _).insert _
  refine ⟨?_, fun _ _ => (finite.subset (image_subset_range _ _)).isClosed,
    fun continuous => p302_l22 0 continuous.continuousAt⟩
  · intro openMap
    have opened : IsOpen (range rationalMark) := by simpa using openMap _ isOpen_univ
    exact (range_nonempty _).ne_empty
      (opened.interior_eq.symm.trans (exercise_3_12_interior finite.countable))
abbrev RealCodomainRationalMarkIsOnlyClosed := question_8_4_2_real

theorem question_8_4_2_discrete :
    IsOpenMap (rangeFactorization rationalMark) ∧ IsClosedMap (rangeFactorization rationalMark) ∧
      ¬ Continuous (rangeFactorization rationalMark) := by
  have finite : (range rationalMark).Finite := by rw [p153_l12]; exact (finite_singleton _).insert _
  letI := finite.fintype
  letI := example_4_3_8_finite (range rationalMark)
  exact ⟨fun _ _ => isOpen_discrete _, fun _ _ => isClosed_discrete _, fun continuous =>
    p302_l22 0 (continuous_subtype_val.comp continuous).continuousAt⟩
abbrev TwoValueCodomainMakesRationalMarkOpenAndClosedButDiscontinuous :=
  question_8_4_2_discrete

end OSearcoid.MetricSpaces.Chapter08
