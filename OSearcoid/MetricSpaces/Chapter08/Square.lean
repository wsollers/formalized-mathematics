import OSearcoid.MetricSpaces.Chapter08.Composition

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Chapter03 Chapter04
open scoped Topology

abbrev NonnegativeRay := Ici (0 : ℝ)
def squareOnto (x : ℝ) : NonnegativeRay := ⟨x^2, sq_nonneg x⟩
def splitRoots := (Ici (0 : ℝ) ∩ rationalLine) ∪ (Iio 0 \ rationalLine)

theorem p155_l04 : IsOpenMap squareOnto ∧ Function.Surjective squareOnto := by
  let root := fun y : NonnegativeRay => Real.sqrt y.val
  have right (y : NonnegativeRay) : squareOnto (root y) = y :=
    Subtype.ext (Real.sq_sqrt y.property)
  have reflected (x : ℝ) : squareOnto (-x) = squareOnto x := Subtype.ext (neg_sq _)
  refine ⟨fun U opened => ?_, fun y => ⟨root y, right y⟩⟩
  have equality : squareOnto '' U = root ⁻¹' U ∪ (fun y => -root y) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, inside, rfl⟩
      change Real.sqrt (x^2) ∈ U ∨ -Real.sqrt (x^2) ∈ U
      rw [Real.sqrt_sq_eq_abs]
      rcases le_total 0 x with pos | neg
      · exact Or.inl (by rwa [abs_of_nonneg pos])
      exact Or.inr (by rwa [abs_of_nonpos neg, neg_neg])
    rintro (positive | negative)
    · exact ⟨root y, positive, right y⟩
    exact ⟨-root y, negative, (reflected _).trans (right y)⟩
  rw [equality]
  have continuous : Continuous root := Real.continuous_sqrt.comp continuous_subtype_val
  exact (opened.preimage continuous).union (opened.preimage continuous.neg)
abbrev SquaringIsOpenOntoTheNonnegativeRay := p155_l04

theorem rationalNegation (x : ℝ) : -x ∈ rationalLine ↔ x ∈ rationalLine := by
  constructor
  · rintro ⟨q, equality⟩
    exact ⟨-q, by rw [Rat.cast_neg, equality, neg_neg]⟩
  rintro ⟨q, equality⟩
  exact ⟨-q, by rw [Rat.cast_neg, equality]⟩

theorem p155_l05 : Function.Surjective (splitRoots.restrict squareOnto) := by
  intro y
  obtain ⟨x, value⟩ := p155_l04.2 y
  have square : squareOnto |x| = y := (Subtype.ext (sq_abs x) : squareOnto |x| =
    squareOnto x).trans value
  by_cases rational : |x| ∈ rationalLine
  · exact ⟨⟨|x|, Or.inl ⟨abs_nonneg x, rational⟩⟩, square⟩
  have positive : 0 < |x| := (abs_nonneg x).lt_of_ne fun zero =>
    rational ⟨0, by rw [Rat.cast_zero, zero]⟩
  exact ⟨⟨-|x|, Or.inr ⟨neg_lt_zero.mpr positive, mt (rationalNegation _).mp rational⟩⟩,
    (Subtype.ext (neg_sq |x|) : squareOnto (-|x|) = squareOnto |x|).trans square⟩
abbrev ChoosingARepresentativeByRationalityStillHitsEverySquare := p155_l05

theorem p155_l06 : IsOpen (Subtype.val ⁻¹' Iio (0:ℝ) : Set splitRoots) ∧
    ¬ IsOpen (splitRoots.restrict squareOnto '' (Subtype.val ⁻¹' Iio (0:ℝ))) := by
  refine ⟨isOpen_Iio.preimage continuous_subtype_val, fun opened => ?_⟩
  have source := opened.preimage (show Continuous squareOnto from
    (continuous_id.pow 2).subtype_mk _)
  obtain ⟨x, belowZero, irrational⟩ := dense_iff_inter_open.mp (example_4_2_3 ℝ).2.2
    (Iio 0) isOpen_Iio nonempty_Iio
  obtain ⟨y, ⟨v, negative, value⟩, rational⟩ :=
    dense_iff_inter_open.mp (example_4_2_3 ℝ).2.1 _ source
      ⟨x, ⟨x, Or.inr ⟨belowZero, irrational⟩⟩, belowZero, rfl⟩
  change v.val < 0 at negative
  have notRational : v.val ∉ rationalLine := by
    rcases v.property with nonnegativeRational | negIrrational
    · exact (not_lt.mpr (mem_Ici.mp nonnegativeRational.1) negative).elim
    exact negIrrational.2
  have squares : v.val ^ 2 = y ^ 2 := congrArg Subtype.val value
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with equal | opposite
  · exact notRational (equal.symm ▸ rational)
  exact notRational (opposite.symm ▸ (rationalNegation y).mpr rational)
abbrev TheNegativeIrrationalBranchHasANonopenImage := p155_l06

theorem example_8_6_3 : IsOpenMap squareOnto ∧
    Function.Surjective (splitRoots.restrict squareOnto) ∧
    ¬ IsOpenMap (splitRoots.restrict squareOnto) :=
  ⟨p155_l04.1, p155_l05, fun restriction => p155_l06.2 (restriction _ p155_l06.1)⟩
abbrev EvenASurjectiveRestrictionCanDestroyOpenness := example_8_6_3

end OSearcoid.MetricSpaces.Chapter08
