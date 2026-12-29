import Zorich.MathematicalAnalysis2.Chapter10.CatenaryMeridian
import Zorich.MathematicalAnalysis2.Chapter10.RevolutionElement

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b A B T : ℝ} {g : differentiableCurves a b}

-- A minimizer for the scalar comparison gives a minimizing
-- meridian. Every profile satisfies the reverse estimate for
-- its own parameter length in place of T.
theorem meridianFromLeastEnergy (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (duration : 0 < T) (least : IsMinOn (meridianEnergy a b A B) (Ioi 0) T) :
    ∃ f ∈ regularMeridians ordered.le A B,
      (∀ x : Icc a b, f.val.1 x = radiusInterpolant A B T ((x.val - a) / ((b - a) / T))) ∧
      IsMinOn revolutionArea (regularMeridians ordered.le A B) f := by
  obtain ⟨f, regular, shape, upper⟩ := meridianAreaCompetitor ordered left right duration
  refine ⟨f, regular, shape, ?_⟩
  intro h admissible
  obtain ⟨S, positive, lower, _⟩ := meridianAreaLowerBound ordered admissible
  exact mul_le_mul_of_nonneg_left (upper.trans ((least (show S ∈ Ioi 0 from positive)).trans lower))
    (by positivity : 0 ≤ 2 * Real.pi)

-- Conversely the parameter given by the area lower bound of
-- a minimizing meridian must minimize the scalar energy.
private theorem minimizerParameter (ordered : a < b)
    (regular : g ∈ regularMeridians ordered.le A B)
    (minimum : IsMinOn revolutionArea (regularMeridians ordered.le A B) g)
    (lower : meridianEnergy a b A B T ≤ formula_10_71 a b meridianIntegrand g) :
    IsMinOn (meridianEnergy a b A B) (Ioi 0) T := by
  have left : 0 < A := (regular.2 _).trans_eq regular.1.1
  have right : 0 < B := (regular.2 _).trans_eq regular.1.2
  intro S positive
  obtain ⟨h, admissible, _, upper⟩ := meridianAreaCompetitor ordered left right
    (show 0 < S from positive)
  have compare : formula_10_71 a b meridianIntegrand g ≤ formula_10_71 a b meridianIntegrand h :=
    le_of_mul_le_mul_left (minimum admissible) (by positivity : 0 < 2 * Real.pi)
  exact lower.trans (compare.trans upper)

-- PDF 112:39–42. Supplied solution of §10.6.4 Problem 4.
-- The Euler equation gives the catenary. The additional scalar
-- minimum test selects the globally minimizing branch, if any.
theorem regularMeridianMinimum (ordered : a < b)
    (regular : g ∈ regularMeridians ordered.le A B) :
    IsMinOn revolutionArea (regularMeridians ordered.le A B) g ↔
      ∃ c center : ℝ, 0 < c ∧
        A = c * Real.cosh ((a - center) / c) ∧
        B = c * Real.cosh ((b - center) / c) ∧
        (∀ x ∈ Icc a b, curveIntegrand g.val.1 x = c * Real.cosh ((x - center) / c)) ∧
        IsMinOn (meridianEnergy a b A B) (Ioi 0) ((b - a) / c) := by
  constructor
  · intro minimum
    obtain ⟨c, center, scale, first, last, shape⟩ := minimizingMeridianShape ordered regular minimum
    refine ⟨c, center, scale, first, last, fun x hx => (shape x hx).1, ?_⟩
    obtain ⟨T, _, lower, t, start, finish, time⟩ := meridianAreaLowerBound ordered regular
    -- The first integral identifies t′ with 1/c.
    have rate (x : ℝ) (member : x ∈ Ioo a b) : HasDerivAt t (1 / c) x := by
      rw [← (shape x (Ioo_subset_Icc_self member)).2, one_div, inv_div]
      exact time x (Ioo_subset_Icc_self member)
    obtain ⟨_, _, value⟩ := exists_hasDerivAt_eq_slope t (fun _ => 1 / c) ordered
      (fun x hx => (time x hx).continuousAt.continuousWithinAt) rate
    rw [start, finish, sub_zero, eq_div_iff (sub_pos.mpr ordered).ne', one_div,
      inv_mul_eq_div] at value
    rw [value]
    exact minimizerParameter ordered regular minimum lower
  rintro ⟨c, center, scale, first, last, shape, least⟩
  have duration := div_pos (sub_pos.mpr ordered) scale
  have left : 0 < A := (regular.2 _).trans_eq regular.1.1
  have right : 0 < B := (regular.2 _).trans_eq regular.1.2
  obtain ⟨f, _, form, minimum⟩ := meridianFromLeastEnergy ordered left right duration least
  have same : g = f := by
    apply differentiableCurves_ext ordered
    apply ContinuousMap.ext
    intro x
    have speed : (b - a) / ((b - a) / c) = c := by
      field_simp [(sub_pos.mpr ordered).ne']
    have argument (y : ℝ) : (y - center) / c = (y - a) / c + (a - center) / c := by ring
    rw [argument b] at last
    rw [form x, speed, first, last, catenaryAsInterpolant duration,
      ← argument, ← shape x x.property, curveIntegrandAt _ x.property]
  rwa [same]

-- Enlarge the comparison class to include contact with the
-- axis. Each new competitor is strictly beaten by a regular one.
theorem regularMeridianComparison (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (admissible : g ∈ nonnegativeMeridians ordered.le A B) :
    IsMinOn revolutionArea (nonnegativeMeridians ordered.le A B) g ↔
      g ∈ regularMeridians ordered.le A B ∧
      IsMinOn revolutionArea (regularMeridians ordered.le A B) g := by
  have subset : regularMeridians ordered.le A B ⊆ nonnegativeMeridians ordered.le A B :=
    fun _ h => ⟨h.1, fun x => (h.2 x).le⟩
  have improve {f : differentiableCurves a b} (member : f ∈ nonnegativeMeridians ordered.le A B)
      (singular : f ∉ regularMeridians ordered.le A B) :
      ∃ h ∈ regularMeridians ordered.le A B, revolutionArea h < revolutionArea f := by
    have contact : ¬ ∀ z, 0 < f.val.1 z := fun pos => singular ⟨member.1, pos⟩
    obtain ⟨z, nonpos⟩ := not_forall.mp contact
    have greater := diskAreaLessOfAxisContact ordered left right member
      (le_antisymm (le_of_not_gt nonpos) (member.2 z))
    obtain ⟨h, regular, smaller⟩ := approachDiskArea ordered left right greater
    exact ⟨h, regular, mul_lt_mul_of_pos_left smaller (by positivity : 0 < 2 * Real.pi)⟩
  constructor
  · intro minimum
    refine ⟨?_, minimum.on_subset subset⟩
    by_contra singular
    obtain ⟨h, regular, smaller⟩ := improve admissible singular
    exact smaller.not_ge (minimum (subset regular))
  rintro ⟨_, minimum⟩ f member
  by_cases regular : f ∈ regularMeridians ordered.le A B
  · exact minimum regular
  obtain ⟨h, eligible, smaller⟩ := improve member regular
  exact (minimum eligible).trans smaller.le

-- PDF 112:39–42. Supplied solution of §10.6.4 Problem 4.
-- The boundary equations and the scalar test give a necessary
-- and sufficient condition for a least-area meridian.
theorem exercise_10_6_4 (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (admissible : g ∈ nonnegativeMeridians ordered.le A B) :
    IsMinOn revolutionArea (nonnegativeMeridians ordered.le A B) g ↔
      ∃ c center : ℝ, 0 < c ∧
        A = c * Real.cosh ((a - center) / c) ∧
        B = c * Real.cosh ((b - center) / c) ∧
        (∀ x ∈ Icc a b, curveIntegrand g.val.1 x = c * Real.cosh ((x - center) / c)) ∧
        IsMinOn (meridianEnergy a b A B) (Ioi 0) ((b - a) / c) := by
  rw [regularMeridianComparison ordered left right admissible]
  constructor
  · rintro ⟨regular, minimum⟩
    exact (regularMeridianMinimum ordered regular).mp minimum
  intro conditions
  have regular : g ∈ regularMeridians ordered.le A B := by
    obtain ⟨c, center, positive, _, _, shape, _⟩ := conditions
    refine ⟨admissible.1, fun x => ?_⟩
    have value := shape x x.property
    rw [curveIntegrandAt _ x.property] at value
    rw [value]
    exact mul_pos positive (Real.cosh_pos _)
  exact ⟨regular, (regularMeridianMinimum ordered regular).mpr conditions⟩

abbrev MinimumAreaMeridian := @exercise_10_6_4

-- This criterion is meaningful even for boundary data for
-- which no positive T attains the infimum of the scalar energy.
theorem minimumMeridianExists (ordered : a < b) (left : 0 < A) (right : 0 < B) :
    (∃ g ∈ nonnegativeMeridians ordered.le A B,
      IsMinOn revolutionArea (nonnegativeMeridians ordered.le A B) g) ↔
    ∃ T ∈ Ioi (0 : ℝ), IsMinOn (meridianEnergy a b A B) (Ioi 0) T := by
  constructor
  · rintro ⟨g, member, minimal⟩
    obtain ⟨c, _, scale, _, _, _, least⟩ := (exercise_10_6_4 ordered left right member).mp minimal
    exact ⟨_, div_pos (sub_pos.mpr ordered) scale, least⟩
  rintro ⟨T, positive, least⟩
  obtain ⟨g, regular, _, minimal⟩ :=
    meridianFromLeastEnergy ordered left right (show 0 < T from positive) least
  have member : g ∈ nonnegativeMeridians ordered.le A B :=
    ⟨regular.1, fun x => (regular.2 x).le⟩
  exact ⟨g, member, (regularMeridianComparison ordered left right member).mpr ⟨regular, minimal⟩⟩

-- A concrete obstruction for the original boundary data.
theorem minimumMeridianImpossible (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (gap : A + B ≤ b - a) :
    ¬ ∃ g ∈ nonnegativeMeridians ordered.le A B,
      IsMinOn revolutionArea (nonnegativeMeridians ordered.le A B) g := by
  rintro ⟨g, member, minimal⟩
  exact noMeridianMinimumForWideGap ordered gap
    ⟨g, (regularMeridianComparison ordered left right member).mp minimal⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
