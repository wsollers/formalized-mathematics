import Zorich.MathematicalAnalysis2.Chapter09.Contractions
import Zorich.MathematicalAnalysis2.Chapter09.OpenNeighborhood
import Zorich.MathematicalAnalysis2.Chapter09.UniformCompleteness
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral

variable {a b M x₀ y₀ : ℝ} {f : ℝ × ℝ → ℝ}

-- PDF 53:26–29. Only the dependent variable varies in this estimate.
def p053_l26 (f : ℝ × ℝ → ℝ) (M : ℝ) :=
  ∀ u v w, |f (u, v) - f (u, w)| ≤ M * |v - w|

def p053_l40 (f : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) (U : Set ℝ) (y : ℝ → ℝ) :=
  ∀ x ∈ U, y x = y₀ + ∫ t in x₀..x, f (t, y t)

-- PDF 53:37–42. On an open interval (9.24) combines (9.22) and
-- (9.23). Both directions use the fundamental theorem of calculus.
theorem p053_l37 {U : Set ℝ} {y : ℝ → ℝ} (continuous : Continuous f)
    (interval : U.OrdConnected) (around : definition_9_2_5 x₀ U) (curve : ContinuousOn y U) :
    (y x₀ = y₀ ∧ ∀ x ∈ U, HasDerivAt y (f (x, y x)) x) ↔ p053_l40 f x₀ y₀ U y := by
  have integrand : ContinuousOn (fun t => f (t, y t)) U :=
    continuous.comp_continuousOn (continuousOn_id.prodMk curve)
  have integrable (x : ℝ) (hx : x ∈ U) :
      IntervalIntegrable (fun t => f (t, y t)) volume x₀ x :=
    (integrand.mono (interval.uIcc_subset around.2 hx)).intervalIntegrable
  constructor
  · rintro ⟨initial, equation⟩ x hx
    rw [integral_eq_sub_of_hasDerivAt
      (fun t ht => equation t (interval.uIcc_subset around.2 hx ht)) (integrable x hx), initial]
    ring
  intro integral
  refine ⟨by simpa using integral x₀ around.2, fun x hx => ?_⟩
  have derivative := integral_hasDerivAt_right (integrable x hx)
    ⟨U, around.1.mem_nhds hx, integrand.aestronglyMeasurable around.1.measurableSet⟩
    (integrand.continuousAt (around.1.mem_nhds hx))
  apply (derivative.const_add y₀).congr_of_eventuallyEq
  filter_upwards [around.1.mem_nhds hx] with t ht using integral t ht

-- Projection extends the curve constantly past the endpoints.
-- Only its values between x₀ and x enter the operator.
def extendCurve (ordered : a ≤ b) (y : SegmentFunction a b) (t : ℝ) :=
  y (projIcc a b ordered t)

theorem extendCurveContinuous (ordered : a ≤ b) (y : SegmentFunction a b) :
    Continuous (extendCurve ordered y) := y.continuous.comp continuous_projIcc

private theorem continuousIntegrand (continuous : Continuous f) (ordered : a ≤ b)
    (y : SegmentFunction a b) : Continuous (fun t => f (t, extendCurve ordered y t)) :=
  continuous.comp (continuous_id.prodMk (extendCurveContinuous ordered y))

-- PDF 54:3–9. On a closed segment the operator takes continuous functions
-- to continuous functions and the uniform maximum exists.
def p054_l03 (continuous : Continuous f) (x₀ y₀ : ℝ) (ordered : a ≤ b)
    (y : SegmentFunction a b) : SegmentFunction a b where
  toFun x := y₀ + ∫ t in x₀..x.val, f (t, extendCurve ordered y t)
  continuous_toFun := by
    have integrand := continuousIntegrand continuous ordered y
    have primitive : Continuous (fun x : ℝ => ∫ t in x₀..x, f (t, extendCurve ordered y t)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (integral_hasDerivAt_right (integrand.intervalIntegrable x₀ x)
        ⟨univ, univ_mem, integrand.aestronglyMeasurable⟩ integrand.continuousAt).continuousAt
    exact continuous_const.add (primitive.comp continuous_subtype_val)

-- PDF 54:10–28. First take the pointwise estimate. The oriented
-- integral is bounded by the absolute length times a uniform bound.
theorem p054_l10 (continuous : Continuous f) (bound : p053_l26 f M)
    (nonnegative : 0 ≤ M) (x₀ y₀ : ℝ) (ordered : a ≤ b) (y z : SegmentFunction a b)
    (x : Icc a b) :
    |p054_l03 continuous x₀ y₀ ordered y x - p054_l03 continuous x₀ y₀ ordered z x| ≤
      M * |x.val - x₀| * dist y z := by
  have first := (continuousIntegrand continuous ordered y).intervalIntegrable (μ := volume) x₀ x.val
  have second := (continuousIntegrand continuous ordered z).intervalIntegrable (μ := volume) x₀ x.val
  simp only [p054_l03, ContinuousMap.coe_mk, add_sub_add_left_eq_sub,
    ← integral_sub first second, ← Real.norm_eq_abs]
  rw [Real.norm_eq_abs (x.val-x₀), mul_right_comm]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs]
  exact (bound _ _ _).trans (mul_le_mul_of_nonneg_left
    ((p020_l24 ordered y z).2 ⟨projIcc a b ordered t, rfl⟩) nonnegative)

-- The printed maximum cannot be bounded using an arbitrary remaining x.
-- On [0,1] the two images have distance at least one. At x₀ the right
-- side of the proposed inequality vanishes.
theorem p054_l24_obstruction :
    let A := p054_l03 (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)) 0 0
      (zero_le_one : (0 : ℝ) ≤ 1)
    p053_l26 Prod.snd 1 ∧ ∃ (y z : SegmentFunction 0 1) (x : Icc (0 : ℝ) 1),
      1 * |x.val - 0| * dist y z < dist (A y) (A z) := by
  intro A
  refine ⟨by intro u v w; simp, 1, 0, ⟨0, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
  let right : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have lower := (p020_l24 zero_le_one (A 1) (A 0)).2
    (show |A 1 right - A 0 right| ∈ range (fun x => |A 1 x - A 0 x|) from ⟨right, rfl⟩)
  have value : |A 1 right - A 0 right| = 1 := by simp [A, p054_l03, extendCurve, right]
  rw [value] at lower
  simpa using lt_of_lt_of_le zero_lt_one lower

-- PDF 54:19–28. The intermediate maximum is attained as well.
-- Use absolute values outside the integral to allow x < x₀.
theorem p054_l19 (continuous : Continuous f) (bound : p053_l26 f M)
    (nonnegative : 0 ≤ M) {r : ℝ} (size : ∀ x ∈ Icc a b, |x - x₀| ≤ r)
    (y₀ : ℝ) (ordered : a ≤ b) (y z : SegmentFunction a b) :
    ∃ B, IsGreatest (range fun x : Icc a b =>
      abs (∫ t in x₀..x.val, M * abs (extendCurve ordered y t - extendCurve ordered z t))) B ∧
      dist (p054_l03 continuous x₀ y₀ ordered y) (p054_l03 continuous x₀ y₀ ordered z) ≤ B ∧
      B ≤ M*r*dist y z := by
  let g := fun t => M * |extendCurve ordered y t - extendCurve ordered z t|
  have integrand : Continuous g := continuous_const.mul
    ((extendCurveContinuous ordered y).sub (extendCurveContinuous ordered z)).abs
  let majorant := p054_l03
    (show Continuous (fun p : ℝ × ℝ => M * |p.2|) from continuous_const.mul continuous_snd.abs)
    x₀ 0 ordered (y-z)
  have maximum : IsGreatest (range fun x : Icc a b => abs (∫ t in x₀..x.val, g t))
      (dist majorant 0) := by
    simpa [majorant, p054_l03, g, extendCurve] using (p020_l24 ordered majorant 0)
  refine ⟨_, maximum, ?_, ?_⟩
  · obtain ⟨x, attained⟩ := (p020_l24 ordered (p054_l03 continuous x₀ y₀ ordered y)
      (p054_l03 continuous x₀ y₀ ordered z)).1
    rw [← attained]
    apply le_trans _ (maximum.2 ⟨x, rfl⟩)
    have first := (continuousIntegrand continuous ordered y).intervalIntegrable (μ := volume) x₀ x.val
    have second := (continuousIntegrand continuous ordered z).intervalIntegrable (μ := volume) x₀ x.val
    simp only [p054_l03, ContinuousMap.coe_mk, add_sub_add_left_eq_sub,
      ← integral_sub first second, ← Real.norm_eq_abs]
    rw [Real.norm_eq_abs (∫ t in x₀..x.val, g t)]
    apply intervalIntegral.norm_integral_le_abs_of_norm_le _
      (integrand.intervalIntegrable _ _)
    exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact bound _ _ _
  obtain ⟨x, attained⟩ := maximum.1
  dsimp only at attained
  rw [← attained, ← Real.norm_eq_abs]
  have pointwise (t : ℝ) : ‖g t‖ ≤ M*dist y z := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g t from mul_nonneg nonnegative (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((p020_l24 ordered y z).2 ⟨projIcc a b ordered t, rfl⟩)
      nonnegative
  calc
    _ ≤ M*dist y z * |x.val-x₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => pointwise t)
    _ ≤ M*dist y z * r :=
      mul_le_mul_of_nonneg_left (size _ x.property) (mul_nonneg nonnegative dist_nonneg)
    _ = _ := mul_right_comm _ _ _

theorem p054_l24_corrected (continuous : Continuous f) (bound : p053_l26 f M)
    (nonnegative : 0 ≤ M) {r : ℝ} (size : ∀ x ∈ Icc a b, |x - x₀| ≤ r)
    (y₀ : ℝ) (ordered : a ≤ b) (y z : SegmentFunction a b) :
    dist (p054_l03 continuous x₀ y₀ ordered y) (p054_l03 continuous x₀ y₀ ordered z) ≤
      M*r*dist y z := by
  obtain ⟨_, _, first, last⟩ := p054_l19 continuous bound nonnegative size y₀ ordered y z
  exact first.trans last

-- PDF 54:29–38. For a positive bound the prescribed radius gives q = 1/2.
theorem p054_l29 (continuous : Continuous f) (bound : p053_l26 f M) (positive : 0 < M)
    (size : ∀ x ∈ Icc a b, |x - x₀| ≤ 1 / (2*M)) (y₀ : ℝ) (ordered : a ≤ b) :
    p051_l26 (p054_l03 continuous x₀ y₀ ordered) (1/2) := by
  refine ⟨by norm_num, by norm_num, fun y z => ?_⟩
  have estimate := p054_l24_corrected continuous bound positive.le size y₀ ordered y z
  rwa [show M*(1/(2*M)) = 1/2 by field_simp] at estimate

-- PDF 54:39–42. Use completeness in the maximum metric from §9.5.
theorem p054_l39 (continuous : Continuous f) (bound : p053_l26 f M) (positive : 0 < M)
    (size : ∀ x ∈ Icc a b, |x - x₀| ≤ 1 / (2*M)) (y₀ : ℝ) (ordered : a ≤ b) :
    ∃! y, definition_9_7_1 (p054_l03 continuous x₀ y₀ ordered) y := by
  letI := example_9_5_4 ordered
  obtain ⟨y, fixed, unique, _⟩ := theorem_9_7_corrected
    (p054_l29 continuous bound positive size y₀ ordered)
  exact ⟨y, fixed, unique⟩

-- Each fixed point gives the integral equation on the closed segment.
theorem p054_l41 (continuous : Continuous f) (ordered : a ≤ b) {y : SegmentFunction a b}
    (fixed : definition_9_7_1 (p054_l03 continuous x₀ y₀ ordered) y) :
    p053_l40 f x₀ y₀ (Icc a b) (extendCurve ordered y) := by
  intro x hx
  have value := DFunLike.congr_fun (show p054_l03 continuous x₀ y₀ ordered y = y from fixed)
    (⟨x, hx⟩ : Icc a b)
  rw [extendCurve, projIcc_of_mem _ hx]
  exact value.symm

-- Conversely, restrict any continuous solution to the closed segment.
theorem p054_l42 {U : Set ℝ} {y : ℝ → ℝ} (continuous : Continuous f) (ordered : a ≤ b)
    (center : x₀ ∈ Icc a b) (inside : Icc a b ⊆ U) (curve : ContinuousOn y U)
    (solution : p053_l40 f x₀ y₀ U y) :
    definition_9_7_1 (p054_l03 continuous x₀ y₀ ordered)
      (⟨(Icc a b).restrict y, continuousOn_iff_continuous_restrict.mp
        (curve.mono inside)⟩ : SegmentFunction a b) := by
  apply ContinuousMap.ext
  intro x
  change y₀ + (∫ t in x₀..x.val, f (t, y (projIcc a b ordered t).val)) = y x.val
  rw [solution _ (inside x.property)]
  congr 1
  apply integral_congr
  intro t ht
  dsimp only
  rw [projIcc_of_mem _ (uIcc_subset_Icc center x.property ht)]

-- PDF 53:22–36. Obtain an open neighborhood by taking the interior
-- of the closed interval. To compare with a solution defined only on
-- the open interval, restrict both solutions to the segment [x₀,x].
theorem example_9_7_1 (continuous : Continuous f) (bound : p053_l26 f M) (x₀ y₀ : ℝ) :
    ∃ U, definition_9_2_5 x₀ U ∧ ∃ y : ℝ → ℝ,
      (y x₀ = y₀ ∧ ∀ x ∈ U, HasDerivAt y (f (x, y x)) x) ∧
      ∀ z : ℝ → ℝ, z x₀ = y₀ → (∀ x ∈ U, HasDerivAt z (f (x, z x)) x) → EqOn z y U := by
  -- Enlarging the constant also covers the case M = 0.
  let L := max M 1
  have positive : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have estimate : p053_l26 f L := fun t v w =>
    (bound t v w).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))
  let r := 1 / (2*L)
  have pos : 0 < r := by unfold r; positivity
  let U := Ioo (x₀-r) (x₀+r)
  have around : definition_9_2_5 x₀ U := ⟨isOpen_Ioo, by constructor <;> linarith⟩
  have ordered : x₀-r ≤ x₀+r := by linarith
  have size (x : ℝ) (hx : x ∈ Icc (x₀-r) (x₀+r)) : |x-x₀| ≤ r :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨w, fixed, _⟩ := p054_l39 continuous estimate positive size y₀ ordered
  let y := extendCurve ordered w
  have curve : ContinuousOn y U := (extendCurveContinuous ordered w).continuousOn
  have solution : p053_l40 f x₀ y₀ U y :=
    fun x hx => p054_l41 continuous ordered fixed x (mem_Icc_of_Ioo hx)
  refine ⟨U, around, y, (p053_l37 continuous ordConnected_Ioo around curve).mpr solution, ?_⟩
  intro z initial derivative
  have otherCurve : ContinuousOn z U :=
    fun x hx => (derivative x hx).continuousAt.continuousWithinAt
  have other := (p053_l37 continuous ordConnected_Ioo around otherCurve).mp ⟨initial, derivative⟩
  intro x hx
  have order : min x₀ x ≤ max x₀ x := min_le_max
  have inside : Icc (min x₀ x) (max x₀ x) ⊆ U :=
    ordConnected_Ioo.uIcc_subset around.2 hx
  have short (t : ℝ) (ht : t ∈ Icc (min x₀ x) (max x₀ x)) : |t-x₀| ≤ r :=
    size t (mem_Icc_of_Ioo (inside ht))
  have contracts := p054_l29 continuous estimate positive short y₀ order
  have same := p052_l29 contracts
    (p054_l42 continuous order left_mem_uIcc inside otherCurve other)
    (p054_l42 continuous order left_mem_uIcc inside curve solution)
  exact DFunLike.congr_fun same ⟨x, right_mem_uIcc⟩

abbrev LipschitzInDependentVariable := p053_l26
abbrev PicardIntegralEquation := p053_l40
abbrev DifferentialAndIntegralEquations := @p053_l37
abbrev PicardOperator := @p054_l03
abbrev PicardPointwiseEstimate := @p054_l10
abbrev PicardIntegralMajorantMaximum := @p054_l19
abbrev FreeEndpointFailsForMaximum := p054_l24_obstruction
abbrev PicardMaximumEstimate := @p054_l24_corrected
abbrev PicardHalfContraction := @p054_l29
abbrev UniquePicardFixedPoint := @p054_l39
abbrev PicardFixedPointSolvesEquation := @p054_l41
abbrev PicardSolutionRestrictsToFixedPoint := @p054_l42
abbrev PicardInitialValueProblem := @example_9_7_1

end
end Zorich.MathematicalAnalysis2.Chapter09
