import OSearcoid.MetricSpaces.Chapter07.Uniform
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Metric Bornology Chapter01 Chapter02 Chapter06
open scoped Topology
local instance : Nonempty Segment := nonempty_Icc_subtype zero_le_one

def powerMap (n : ℕ) (x : Segment) := x.val ^ n
def rightMark (x : Segment) : ℝ := if x.val = 1 then 1 else 0

theorem powerBounds (n : ℕ) (x : Segment) : powerMap n x ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg x.property.1 _, pow_le_one₀ x.property.1 x.property.2⟩

def powers (n : ℕ) : BMap Segment ℝ :=
  ⟨powerMap (n+1), (isBounded_Icc 0 1).subset (by rintro _ ⟨x, rfl⟩; exact powerBounds _ _)⟩

theorem example_7_7_3_bounded : IsBounded (range powers) := by
  refine Metric.isBounded_range_iff.mpr ⟨1, fun n m => ?_⟩
  rw [example_7_4_3]
  apply ciSup_le
  intro x
  change |powerMap (n+1) x - powerMap (m+1) x| ≤ 1
  rw [abs_le]
  obtain ⟨low, high⟩ := powerBounds (n+1) x
  obtain ⟨lower, upper⟩ := powerBounds (m+1) x
  constructor <;> linarith
abbrev UnitIntervalPowersFormABoundedFamily := example_7_7_3_bounded

theorem p128_l21 (x : Segment) :
    powerMap 8 x ≤ powerMap 4 x ∧ powerMap 4 x ≤ powerMap 3 x ∧
      powerMap 3 x ≤ powerMap 2 x := by
  unfold powerMap
  exact ⟨pow_le_pow_of_le_one x.property.1 x.property.2 (by decide),
    pow_le_pow_of_le_one x.property.1 x.property.2 (by decide),
    pow_le_pow_of_le_one x.property.1 x.property.2 (by decide)⟩
abbrev IllustratedPowersDecreaseWithTheirExponents := p128_l21

theorem powersPointwise : PointwiseLimit powerMap rightMark := by
  intro x
  by_cases endpoint : x.val = 1
  · simp [powerMap, rightMark, endpoint, tendsto_const_nhds]
  simpa [powerMap, rightMark, endpoint] using
    tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 (lt_of_le_of_ne x.property.2 endpoint)

theorem example_7_7_3_pointwise :
    PointwiseLimit (fun n => (powers n).val) rightMark ∧ BoundedFunction rightMark := by
  have pointwise : PointwiseLimit (fun n => (powers n).val) rightMark :=
    fun x => theorem_6_7_1 (powersPointwise x) (selection := fun n => n+1)
      (fun _ _ less => Nat.succ_lt_succ less)
  exact ⟨pointwise, theorem_7_7_4 example_7_7_3_bounded pointwise⟩
abbrev PositivePowersConvergePointwiseToEndpointIndicator := example_7_7_3_pointwise

theorem p128_l19 (n : ℕ) : discrepancy (powerMap n) rightMark = 1 := by
  have upper (x : Segment) : dist (powerMap n x) (rightMark x) ≤ 1 := by
    obtain ⟨lo, hi⟩ := powerBounds n x
    rw [Real.dist_eq, abs_le]
    unfold rightMark
    split <;> constructor <;> linarith
  have finite : controlled (powerMap n) rightMark := ⟨1, by rintro _ ⟨x, rfl⟩; exact upper x⟩
  let approach (k : ℕ) : Segment :=
    ⟨1 - reciprocal k, sub_nonneg.mpr (reciprocalBounds k).2,
      sub_le_self _ (reciprocalBounds k).1.le⟩
  have limit : Tendsto (fun k => powerMap n (approach k)) atTop (𝓝 1) := by
    simpa [powerMap, approach] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub example_6_1_7).pow n)
  refine le_antisymm (ciSup_le upper) (le_of_tendsto limit (Eventually.of_forall fun k => ?_))
  have below : (approach k).val < 1 := sub_lt_self _ (reciprocalBounds k).1
  have lower := le_ciSup finite (approach k)
  simpa [discrepancy, rightMark, below.ne, Real.dist_eq, abs_of_nonneg (powerBounds n (approach k)).1]
    using lower
abbrev EveryPowerHasUnitUniformError := p128_l19

theorem noPowerLimit {F : ℕ → Segment → ℝ} (pointwise : PointwiseLimit F rightMark)
    (powersOnly : ∀ n, ∃ k, F n = powerMap k) : ¬ ∃ g, UniformLimit F g := by
  rintro ⟨g, limit⟩
  obtain rfl := uniqueUniform pointwise limit
  obtain ⟨n, small⟩ := (limit.2.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨k, equality⟩ := powersOnly n
  exact (show discrepancy (F n) rightMark = 1 by rw [equality, p128_l19]).not_lt small

theorem example_7_7_3 : ¬ ∃ g, Tendsto powers atTop (𝓝 g) := by
  rintro ⟨g, limit⟩
  exact noPowerLimit example_7_7_3_pointwise.1 (fun n => ⟨n+1, rfl⟩)
    ⟨g.val, (note_7_7_7_bounded _ _).mpr limit⟩
abbrev NoSupremumMetricLimitForPositivePowers := example_7_7_3

def scaledPower (n : ℕ) (x : ℝ) := x^(n+1) / ((n : ℝ)+1)

theorem exercise_7_12_functions :
    UniformLimit (fun n (x : Segment) => scaledPower n x.val) (fun _ => (0 : ℝ)) := by
  apply uniformByBound example_6_1_7
  intro n x
  change dist (scaledPower n x.val) 0 ≤ reciprocal n
  have denominator : 0 ≤ (n : ℝ) + 1 := by positivity
  have nonnegative : 0 ≤ scaledPower n x.val := div_nonneg (powerBounds (n+1) x).1 denominator
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nonnegative, scaledPower]
  exact div_le_div_of_nonneg_right (powerBounds (n+1) x).2 denominator
abbrev DividingPositivePowersByTheirExponentGivesUniformDecay := exercise_7_12_functions

theorem exercise_7_12_formula (n : ℕ) (x : Segment) :
    HasDerivWithinAt (scaledPower n) (powerMap n x) Segment x.val := by
  have derivative := ((hasDerivAt_pow (n+1) x.val).div_const ((n : ℝ)+1)).hasDerivWithinAt
    (s := (Segment : Set ℝ))
  refine derivative.congr_deriv ?_
  simp only [powerMap, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp
abbrev DerivativesOfScaledPowersIncludingEndpoints := exercise_7_12_formula

theorem exercise_7_12_derivatives : ¬ ∃ g, UniformLimit powerMap g :=
  noPowerLimit powersPointwise fun n => ⟨n, rfl⟩
abbrev DerivativesOfScaledPowersDoNotConvergeUniformly := exercise_7_12_derivatives

def peaked (n : ℕ) (x : Segment) :=
  if x.val ≤ reciprocal n then 2 * ((n : ℝ)+1) * x.val
  else 2 * ((n : ℝ)+1) * (1-x.val) / (n : ℝ)

theorem p141_l15 (n : ℕ) : peaked n (⟨reciprocal n, (reciprocalBounds n).1.le,
    (reciprocalBounds n).2⟩ : Segment) = 2 ∧
    (∀ x : Segment, ¬ x.val ≤ reciprocal n → 0 < n) := by
  refine ⟨?_, fun x beyond => Nat.pos_of_ne_zero ?_⟩
  · simp only [peaked, le_refl, ↓reduceIte, reciprocal]
    field_simp
  rintro rfl
  exact beyond (by simpa [reciprocal] using x.property.2)
abbrev PeakHeightIsTwoAndSecondBranchAvoidsDivisionByZero := p141_l15

theorem exercise_7_13 : ¬ ∃ g, UniformLimit peaked g := by
  rintro ⟨g, limit⟩
  obtain ⟨k, close⟩ := eventually_atTop.mp
    (limit.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  let j := 2*k+1
  let x : Segment := ⟨reciprocal j, (reciprocalBounds j).1.le, (reciprocalBounds j).2⟩
  have atPeak : peaked j x = 2 := (p141_l15 j).1
  have halfway : peaked k x = 1 := by
    have left : x.val ≤ reciprocal k := one_div_le_one_div_of_le (by positivity)
      (by unfold j; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [peaked, if_pos left]
    simp only [x, reciprocal, j, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    <;> ring
  have near := (dist_triangle_right (peaked k x) (peaked j x) (g x)).trans_lt
    (add_lt_add ((errorAt limit k x).trans_lt (close k le_rfl))
      ((errorAt limit j x).trans_lt (close j (by unfold j; omega))))
  norm_num [atPeak, halfway, Real.dist_eq] at near
abbrev MovingPeaksPreventUniformConvergence := exercise_7_13

end OSearcoid.MetricSpaces.Chapter07
