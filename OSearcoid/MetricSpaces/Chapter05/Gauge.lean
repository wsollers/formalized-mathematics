import OSearcoid.MetricSpaces.Chapter01.Norms
import Mathlib.Analysis.Convex.Gauge

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Chapter01
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Set V} {length : V → ℝ}

def radialTimes (U : Set V) (x : V) := {t : ℝ | 0 < t ∧ t • x ∈ U}
def unitRegion (length : V → ℝ) := {x | length x < 1}

structure UnitShape (U : Set V) : Prop where
  convex : Convex ℝ U
  symmetric : ∀ x ∈ U, -x ∈ U
  radial : ∀ x : V, x ≠ 0 → (radialTimes U x).Nonempty ∧ BddAbove (radialTimes U x) ∧
    sSup (radialTimes U x) • x ∉ U

theorem question_5_4_7_convex (laws : IsNorm ℝ length) : Convex ℝ (unitRegion length) := by
  intro x left y right a b posA posB sum
  change length x < 1 at left
  change length y < 1 at right
  change length _ < 1
  have bound := laws.triangle (a • x) (b • y)
  rw [laws.homogeneous, laws.homogeneous, Real.norm_of_nonneg posA, Real.norm_of_nonneg posB] at bound
  rcases posA.eq_or_lt with zero | positive
  · have one : b = 1 := by linarith
    simpa [← zero, one] using right
  nlinarith [mul_lt_mul_of_pos_left left positive, mul_le_mul_of_nonneg_left right.le posB]
abbrev EveryNormUnitRegionIsConvex := @question_5_4_7_convex

theorem question_5_4_7_symmetric (laws : IsNorm ℝ length) :
    ∀ x ∈ unitRegion length, -x ∈ unitRegion length := by
  intro x inside
  have equal : length (-x) = length x := by simpa using laws.homogeneous (-1) x
  exact equal.trans_lt inside
abbrev EveryNormUnitRegionIsCentrallySymmetric := @question_5_4_7_symmetric

theorem p097_l39 (laws : IsNorm ℝ length) (x : V) (nonzero : x ≠ 0) :
    radialTimes (unitRegion length) x = Ioo 0 (length x)⁻¹ ∧
    sSup (radialTimes (unitRegion length) x) = (length x)⁻¹ := by
  have positive : 0 < length x :=
    lt_of_le_of_ne (laws.nonneg x) (Ne.symm (mt (laws.zero x).mp nonzero))
  have interval : radialTimes (unitRegion length) x = Ioo 0 (length x)⁻¹ := by
    ext t
    change 0 < t ∧ length (t • x) < 1 ↔ 0 < t ∧ t < (length x)⁻¹
    refine and_congr_right fun pos => ?_
    rw [laws.homogeneous, Real.norm_of_nonneg pos.le, ← one_div, lt_div_iff₀ positive]
  exact ⟨interval, by rw [interval, csSup_Ioo (inv_pos.mpr positive)]⟩
abbrev RadialEndpointRecoversReciprocalNorm := @p097_l39

theorem question_5_4_7_radial (laws : IsNorm ℝ length) (x : V) (nonzero : x ≠ 0) :
    (radialTimes (unitRegion length) x).Nonempty ∧ BddAbove (radialTimes (unitRegion length) x) ∧
    sSup (radialTimes (unitRegion length) x) • x ∉ unitRegion length := by
  obtain ⟨interval, endpoint⟩ := p097_l39 laws x nonzero
  have positive : 0 < length x :=
    lt_of_le_of_ne (laws.nonneg x) (Ne.symm (mt (laws.zero x).mp nonzero))
  rw [endpoint, interval]
  refine ⟨nonempty_Ioo.mpr (inv_pos.mpr positive), bddAbove_Ioo, fun inside => ?_⟩
  have member : (length x)⁻¹ ∈ radialTimes (unitRegion length) x :=
    ⟨inv_pos.mpr positive, inside⟩
  rw [interval] at member
  exact lt_irrefl _ member.2
abbrev NonzeroRaysMeetUnitRegionButMissFiniteSupremum := @question_5_4_7_radial

theorem question_5_4_7_unique {other : V → ℝ} (first : IsNorm ℝ length)
    (second : IsNorm ℝ other) (same : unitRegion length = unitRegion other) : length = other := by
  funext x
  by_cases zero : x = 0
  · exact ((first.zero x).mpr zero).trans ((second.zero x).mpr zero).symm
  apply inv_injective
  rw [← (p097_l39 first x zero).2, ← (p097_l39 second x zero).2, same]
abbrev AUnitRegionDeterminesAtMostOneNorm := @question_5_4_7_unique

theorem p097_l45_counterexample :
    UnitShape (∅ : Set (Fin 0 → ℝ)) ∧
    ¬ ∃ length : (Fin 0 → ℝ) → ℝ, IsNorm ℝ length ∧ unitRegion length = ∅ := by
  refine ⟨⟨convex_empty, fun _ member => member.elim,
    fun x nonzero => (nonzero (Subsingleton.elim _ _)).elim⟩, ?_⟩
  rintro ⟨length, laws, empty⟩
  have member : 0 ∈ unitRegion length := ((laws.zero 0).mpr rfl).trans_lt zero_lt_one
  rw [empty] at member
  exact member.elim
abbrev EmptySetPassesTheRayTestInDimensionZero := p097_l45_counterexample

private theorem shapeAbsorbs (shape : UnitShape U) (balanced : Balanced ℝ U) (origin : (0:V) ∈ U) :
    Absorbent ℝ U := by
  intro x
  have ray : (radialTimes U x).Nonempty := by
    by_cases zero : x = 0
    · exact ⟨1, zero_lt_one, by simpa [zero] using origin⟩
    exact (shape.radial x zero).1
  obtain ⟨t, positive, inside⟩ := ray
  have scaled : x ∈ t⁻¹ • U := ⟨_, inside, inv_smul_smul₀ positive.ne' x⟩
  exact Absorbs.of_norm ⟨‖t⁻¹‖, fun c large =>
    singleton_subset_iff.mpr (balanced.smul_mono large scaled)⟩

theorem p097_l46_gauge (shape : UnitShape U) (inhabited : U.Nonempty) :
    IsNorm ℝ (gauge U) ∧ unitRegion (gauge U) = U := by
  have balanced : Balanced ℝ U := by
    apply (balanced_iff_neg_mem shape.convex).mpr
    intro x inside
    exact shape.symmetric x inside
  obtain ⟨point, member⟩ := inhabited
  have origin : (0 : V) ∈ U := by
    simpa using balanced.smul_mem (a := (0 : ℝ)) (by simp) member
  have absorbs := shapeAbsorbs shape balanced origin
  have contained : unitRegion (gauge U) ⊆ U :=
    setOf_gauge_lt_one_subset_self shape.convex origin absorbs
  refine ⟨⟨gauge_nonneg, ?_, gauge_smul balanced, gauge_add_le shape.convex absorbs⟩,
    Subset.antisymm contained ?_⟩
  · intro x
    constructor
    · intro vanishes
      by_contra nonzero
      apply (shape.radial x nonzero).2.2
      apply contained
      change gauge U _ < 1
      rw [gauge_smul balanced, vanishes, mul_zero]
      exact zero_lt_one
    rintro rfl
    exact gauge_zero
  intro x inside
  change gauge U x < 1
  by_cases zero : x = 0
  · simp [zero]
  obtain ⟨meets, bounded, omitted⟩ := shape.radial x zero
  have unit : (1 : ℝ) ∈ radialTimes U x := ⟨zero_lt_one, by simpa using inside⟩
  have extendsBeyond : 1 < sSup (radialTimes U x) := by
    refine lt_of_le_of_ne (le_csSup bounded unit) ?_
    intro equal
    apply omitted
    rw [← equal, one_smul]
    exact inside
  obtain ⟨t, ⟨positive, larger⟩, past⟩ := exists_lt_of_lt_csSup meets extendsBeyond
  have bound := gauge_le_one_of_mem larger
  rw [gauge_smul balanced, Real.norm_of_nonneg positive.le] at bound
  by_contra! tooLarge
  nlinarith
abbrev GaugeConstructsTheNormForANonemptyUnitShape := @p097_l46_gauge

-- `U.Nonempty` added because of Errata OSearcoid-012.
theorem question_5_4_7_corrected (U : Set V) :
    (∃! length : V → ℝ, IsNorm ℝ length ∧ unitRegion length = U) ↔ U.Nonempty ∧ UnitShape U := by
  constructor
  · rintro ⟨length, ⟨laws, rfl⟩, _⟩
    exact ⟨⟨0, ((laws.zero 0).mpr rfl).trans_lt zero_lt_one⟩,
      question_5_4_7_convex laws, question_5_4_7_symmetric laws, question_5_4_7_radial laws⟩
  rintro ⟨inhabited, shape⟩
  have construction := p097_l46_gauge shape inhabited
  exact ⟨_, construction, fun _ given => question_5_4_7_unique given.1 construction.1
    (given.2.trans construction.2.symm)⟩
abbrev CharacterizationOfNormUnitRegionsIncludingDimensionZero := @question_5_4_7_corrected

theorem p097_l45_nontrivial [Nontrivial V] (shape : UnitShape U) :
    ∃! length : V → ℝ, IsNorm ℝ length ∧ unitRegion length = U := by
  obtain ⟨x, nonzero⟩ := exists_ne (0 : V)
  obtain ⟨t, _, member⟩ := (shape.radial x nonzero).1
  exact (question_5_4_7_corrected U).mpr ⟨⟨t • x, member⟩, shape⟩
abbrev RayConditionsSufficeOnNontrivialSpaces := @p097_l45_nontrivial

end OSearcoid.MetricSpaces.Chapter05
