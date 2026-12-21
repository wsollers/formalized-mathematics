import OSearcoid.MetricSpaces.Chapter05.Gauge
import OSearcoid.MetricSpaces.Chapter05.Exceptions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01

private theorem transportedNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (transform : Coordinates → E) (kernel : ∀ x, transform x = 0 ↔ x = 0)
    (scales : ∀ c : ℝ, ∀ x, transform (c • x) = c • transform x)
    (adds : ∀ x y, transform (x+y) = transform x + transform y) :
    IsNorm ℝ (fun x => ‖transform x‖) := by
  refine ⟨fun _ => norm_nonneg _, fun x => norm_eq_zero.trans (kernel x), ?_, ?_⟩
  · intro c x; rw [scales, norm_smul]
  intro x y; rw [adds]; exact norm_add_le _ _

def ellipseMap (a b c : ℝ) (x : Coordinates) : Euclidean 2 := !₂[a*x 0+b*x 1,c*x 1]

private theorem ellipseKernel {a c : ℝ} (b : ℝ) (width : 0 < a) (height : 0 < c)
    (x : Coordinates) : ellipseMap a b c x = 0 ↔ x = 0 := by
  constructor
  · intro zero
    have second : c*x 1 = 0 := congrArg (fun p : Euclidean 2 => p 1) zero
    have vertical := (mul_eq_zero.mp second).resolve_left height.ne'
    have first : a*x 0+b*x 1 = 0 := congrArg (fun p : Euclidean 2 => p 0) zero
    rw [vertical, mul_zero, add_zero] at first
    have horizontal := (mul_eq_zero.mp first).resolve_left width.ne'
    funext i; fin_cases i <;> simp [vertical, horizontal]
  rintro rfl
  ext i; fin_cases i <;> simp [ellipseMap]

private theorem ellipseScales (a b c t : ℝ) (x : Coordinates) :
    ellipseMap a b c (t • x) = t • ellipseMap a b c x := by
  ext i; fin_cases i <;> simp [ellipseMap] <;> ring

private theorem ellipseAdds (a b c : ℝ) (x y : Coordinates) :
    ellipseMap a b c (x+y) = ellipseMap a b c x + ellipseMap a b c y := by
  ext i; fin_cases i <;> simp [ellipseMap] <;> ring

theorem example_5_4_8_ellipses {a c : ℝ} (b : ℝ) (width : 0 < a) (height : 0 < c) :
    IsNorm ℝ (fun x => ‖ellipseMap a b c x‖) ∧
    unitRegion (fun x => ‖ellipseMap a b c x‖) =
      {x | (a*x 0+b*x 1)^2 + (c*x 1)^2 < 1} := by
  refine ⟨transportedNorm _ (ellipseKernel b width height) (ellipseScales a b c)
    (ellipseAdds a b c), ?_⟩
  ext x
  change ‖ellipseMap a b c x‖ < 1 ↔ _
  rw [(example_1_7_4 2).2.2.2, Real.sqrt_lt' zero_lt_one]
  simp [ellipseMap, Fin.sum_univ_two]
abbrev AxisAlignedAndShearedEllipticalUnitRegions := @example_5_4_8_ellipses

def octagonMap (a b c : ℝ) (x : Coordinates) : Fin 4 → ℝ :=
  ![a*x 0, b*x 1, c*(x 0+x 1), c*(x 0-x 1)]

theorem example_5_4_8_octagon {a b c : ℝ} (positiveA : 0 < a) (positiveB : 0 < b)
    (_positiveC : 0 < c) (_cutsCorners : c⁻¹ < a⁻¹ + b⁻¹)
    (_leavesEdges : max a⁻¹ b⁻¹ < c⁻¹) :
    IsNorm ℝ (fun x => ‖octagonMap a b c x‖) ∧
    unitRegion (fun x => ‖octagonMap a b c x‖) =
      {x | |a*x 0| < 1 ∧ |b*x 1| < 1 ∧ |c*(x 0+x 1)| < 1 ∧ |c*(x 0-x 1)| < 1} := by
  refine ⟨transportedNorm _ ?_ ?_ ?_, ?_⟩
  · intro x
    constructor
    · intro zero
      have horizontal : a*x 0 = 0 := congrFun zero 0
      have vertical : b*x 1 = 0 := congrFun zero 1
      funext i
      fin_cases i
      · exact (mul_eq_zero.mp horizontal).resolve_left positiveA.ne'
      exact (mul_eq_zero.mp vertical).resolve_left positiveB.ne'
    rintro rfl
    funext i; fin_cases i <;> simp [octagonMap]
  · intro t x; funext i; fin_cases i <;> simp [octagonMap] <;> ring
  · intro x y; funext i; fin_cases i <;> simp [octagonMap] <;> ring
  ext x
  change ‖octagonMap a b c x‖ < 1 ↔ _
  rw [pi_norm_lt_iff zero_lt_one]
  simp [Fin.forall_fin_succ, octagonMap, Real.norm_eq_abs]
abbrev OctagonalUnitRegionFromFourStrips := @example_5_4_8_octagon

def circleLength (factor : ℝ) (x : Euclidean 2) := factor * √(x 0 ^ 2 + x 1 ^ 2)

private theorem circleFormula (factor : ℝ) (x : Euclidean 2) :
    circleLength factor x = factor * ‖x‖ := by
  rw [(example_1_7_4 2).2.2.2, Fin.sum_univ_two]
  rfl

private theorem circleNorm {factor : ℝ} (positive : 0 < factor) :
    IsNorm ℝ (circleLength factor) ∧
    unitRegion (circleLength factor) = ball (0 : Euclidean 2) (1/factor) := by
  refine ⟨⟨fun x => by rw [circleFormula]; positivity, ?_, ?_, ?_⟩, ?_⟩
  · intro x; simp [circleFormula, positive.ne']
  · intro t x; rw [circleFormula, circleFormula, norm_smul]; ring
  · intro x y
    rw [circleFormula, circleFormula, circleFormula, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) positive.le
  ext x
  simp only [unitRegion, mem_setOf_eq, circleFormula, mem_ball, dist_zero_right,
    lt_div_iff₀ positive, mul_comm factor]

theorem example_5_4_8_small : IsNorm ℝ (circleLength 2) ∧
    unitRegion (circleLength 2) = ball (0 : Euclidean 2) (1/2) :=
  circleNorm (by norm_num)
abbrev DoubleEuclideanLengthHasHalfRadiusUnitDisc := example_5_4_8_small

theorem example_5_4_8_large : IsNorm ℝ (circleLength (3/4)) ∧
    unitRegion (circleLength (3/4)) = ball (0 : Euclidean 2) (4/3) := by
  simpa only [show (1 : ℝ)/(3/4) = 4/3 by norm_num] using
    circleNorm (by norm_num : (0:ℝ) < 3/4)
abbrev ThreeQuarterLengthHasFourThirdsRadiusUnitDisc := example_5_4_8_large

def clippedEllipse (x : Coordinates) : ℝ × Euclidean 2 :=
  (x 0-x 1, ellipseMap 1 (1/2) (√3/2) x)

theorem example_5_4_8_mixed : IsNorm ℝ (fun x => ‖clippedEllipse x‖) ∧
    unitRegion (fun x => ‖clippedEllipse x‖) =
      {x | |x 0-x 1| < 1 ∧ (x 0 + 1/2*x 1)^2 + (√3/2*x 1)^2 < 1} := by
  refine ⟨transportedNorm _ ?_ ?_ ?_, ?_⟩
  · intro x
    constructor
    · intro zero
      exact (ellipseKernel (1/2) zero_lt_one (by positivity : (0:ℝ) < √3/2) x).mp
        (congrArg Prod.snd zero)
    rintro rfl
    exact Prod.ext (sub_self _) ((ellipseKernel (1/2) zero_lt_one (by positivity) _).mpr rfl)
  · intro t x
    exact Prod.ext (by simp [clippedEllipse, mul_sub]) (ellipseScales _ _ _ _ _)
  · intro x y
    exact Prod.ext (by simp [clippedEllipse]; ring) (ellipseAdds _ _ _ _ _)
  ext x
  change max ‖x 0-x 1‖ ‖ellipseMap 1 (1/2) (√3/2) x‖ < 1 ↔ _
  rw [max_lt_iff, Real.norm_eq_abs, (example_1_7_4 2).2.2.2, Real.sqrt_lt' zero_lt_one]
  simp [ellipseMap, Fin.sum_univ_two]
abbrev UnitRegionWithTwoFlatSidesAndTwoCurvedArcs := example_5_4_8_mixed

def exercise_5_10_definition (x y : Fin 3 → ℝ) :=
  max |x 0-y 0| (√((x 1-y 1)^2+(x 2-y 2)^2))
abbrev CylindricalDistance := exercise_5_10_definition

private def splitTriple (x : Fin 3 → ℝ) : ℝ × Euclidean 2 := (x 0, !₂[x 1,x 2])

theorem exercise_5_10_metric : IsMetric CylindricalDistance := by
  have injective : Function.Injective splitTriple := by
    intro x y equal
    funext i
    fin_cases i
    · exact congrArg Prod.fst equal
    · exact congrArg (fun p : ℝ × Euclidean 2 => p.2 0) equal
    exact congrArg (fun p : ℝ × Euclidean 2 => p.2 1) equal
  have formula : CylindricalDistance = fun x y => dist (splitTriple x) (splitTriple y) := by
    funext x y
    rw [Prod.dist_eq, Real.dist_eq, dist_comm, example_1_1_8.1] <;> rfl
  rw [formula]
  exact pullMetric (metricDist _) splitTriple injective
abbrev CylindricalDistanceIsProductPullback := exercise_5_10_metric

theorem exercise_5_10_shape : {x | CylindricalDistance 0 x < 1} =
    {x | x 0 ∈ Ioo (-1:ℝ) 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 1} := by
  ext x
  simp only [mem_setOf_eq, CylindricalDistance, exercise_5_10_definition, Pi.zero_apply,
    zero_sub, abs_neg, neg_sq, max_lt_iff, Real.sqrt_lt' zero_lt_one, one_pow, abs_lt, mem_Ioo]
abbrev OpenCylinderOfLengthTwoAlongFirstAxis := exercise_5_10_shape

theorem p299_l53 (a b c d : ℝ) :
    2*a*b*c*d ≤ b^2*c^2 + a^2*d^2 ∧
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) ∧
    (a+c)^2+(b+d)^2 ≤ (√(a^2+b^2)+√(c^2+d^2))^2 :=
  ⟨by nlinarith [sq_nonneg (b*c-a*d)], p295_l08 a c b d⟩
abbrev DeterminantControlsTheRadialTriangleInequality := p299_l53

theorem p299_l59 (x y z : Fin 3 → ℝ) :
    √((x 1-y 1)^2+(x 2-y 2)^2) ≤
      √((x 1-z 1)^2+(x 2-z 2)^2) + √((z 1-y 1)^2+(z 2-y 2)^2) ∧
    |x 0-y 0| ≤ |x 0-z 0| + |z 0-y 0| := by
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, abs_sub_le _ _ _⟩
  simpa only [sub_add_sub_cancel] using
    (p299_l53 (x 1-z 1) (x 2-z 2) (z 1-y 1) (z 2-y 2)).2.2
abbrev AxialAndRadialPartsEachSatisfyTheTriangleBound := p299_l59

theorem exercise_5_15_sum : unitRegion (@sumNorm 3) =
    {x | |x 0| + |x 1| + |x 2| < 1} := by
  ext x
  simp [unitRegion, sumNorm, Fin.sum_univ_succ, add_assoc]
abbrev SumNormUnitOctahedron := exercise_5_15_sum

theorem exercise_5_15_euclidean : unitRegion (fun x : Euclidean 3 => ‖x‖) =
    {x | x 0^2 + x 1^2 + x 2^2 < 1} := by
  ext x
  change ‖x‖ < 1 ↔ _
  rw [(example_1_7_4 3).2.2.2, Real.sqrt_lt' zero_lt_one]
  simp [Fin.sum_univ_succ, add_assoc]
abbrev EuclideanRoundUnitBallInThreeSpace := exercise_5_15_euclidean

theorem exercise_5_15_max : unitRegion (fun x : Fin 3 → ℝ => ‖x‖) =
    {x | ∀ i, x i ∈ Ioo (-1 : ℝ) 1} := by
  ext x
  simp [unitRegion, pi_norm_lt_iff zero_lt_one, Real.norm_eq_abs, abs_lt]
abbrev MaximumNormOpenUnitCube := exercise_5_15_max

end OSearcoid.MetricSpaces.Chapter05
