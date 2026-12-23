import OSearcoid.MetricSpaces.Chapter07.Powers
import OSearcoid.MetricSpaces.Chapter07.Ramps
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Instances.RealVectorSpace

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter06 Chapter07
open scoped Topology
local instance : Nonempty Segment := nonempty_Icc_subtype zero_le_one

def hasContinuousDerivative (f g : C(Segment, ℝ)) :=
  ∃ F : ℝ → ℝ, (∀ x : Segment, F x.val = f x) ∧
    ∀ x : Segment, HasDerivWithinAt F (g x) Segment x.val

def p163_l24 := {f : C(Segment, ℝ) | ∃ g, hasContinuousDerivative f g}
abbrev ContinuouslyDifferentiableUnitIntervalFunctions := p163_l24

def differentiate (f : p163_l24) : C(Segment, ℝ) := Classical.choose f.property

theorem derivativeValue (f : p163_l24) {g : C(Segment, ℝ)}
    (derivative : hasContinuousDerivative f.val g) : differentiate f = g := by
  obtain ⟨F, agrees, first⟩ := show hasContinuousDerivative f.val (differentiate f) from
    Classical.choose_spec f.property
  obtain ⟨G, secondAgrees, second⟩ := derivative
  ext x
  have same : HasDerivWithinAt G (differentiate f x) Segment x.val :=
    (first x).congr_of_mem (fun y inside =>
      (secondAgrees ⟨y, inside⟩).trans (agrees ⟨y, inside⟩).symm) x.property
  have unique := uniqueDiffOn_Icc_zero_one x.val x.property
  exact (same.derivWithin unique).symm.trans ((second x).derivWithin unique)

def scaledCurve (n : ℕ) : C(Segment, ℝ) :=
  ⟨fun x => scaledPower n x.val, by unfold scaledPower; fun_prop⟩

def powerCurve (n : ℕ) : C(Segment, ℝ) :=
  ⟨powerMap n, by unfold powerMap; fun_prop⟩

theorem curveDerivative (n : ℕ) : hasContinuousDerivative (scaledCurve n) (powerCurve n) :=
  ⟨scaledPower n, fun _ => rfl, exercise_7_12_formula n⟩

theorem zeroDerivative : hasContinuousDerivative 0 0 :=
  ⟨fun _ => 0, fun _ => rfl, fun x => (hasDerivAt_const x.val (0 : ℝ)).hasDerivWithinAt⟩

theorem exercise_8_23 : ¬ Continuous differentiate := by
  let curves : ℕ → p163_l24 := fun n => ⟨scaledCurve n, _, curveDerivative n⟩
  let origin : p163_l24 := ⟨0, _, zeroDerivative⟩
  have limit : Tendsto curves atTop (𝓝 origin) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => dist (scaledCurve n) (0 : C(Segment, ℝ))) atTop (𝓝 0)
    simp_rw [ContinuousMap.dist_eq_iSup]
    exact exercise_7_12_functions.2
  intro continuous
  have derivativeLimit := (continuous.tendsto origin).comp limit
  rw [derivativeValue origin zeroDerivative] at derivativeLimit
  have equality : differentiate ∘ curves = powerCurve :=
    funext fun n => derivativeValue (curves n) (curveDerivative n)
  rw [equality] at derivativeLimit
  exact exercise_7_12_derivatives ⟨fun _ => 0,
    (note_7_7_7_bounded (fun n => asBounded (powerCurve n)) (asBounded 0)).mpr
      ((p129_l12.continuous.tendsto _).comp derivativeLimit)⟩
abbrev DifferentiationIsNotContinuousForTheUniformMetric := exercise_8_23

theorem exercise_8_25 :
    ∃ (F : ℕ → ℝ → ℝ) (D : ℕ → C(Segment, ℝ)) (g : ℝ → ℝ) (p : Segment → ℝ),
      (∀ n (x : Segment), HasDerivWithinAt (F n) (D n x) Segment x.val) ∧
      UniformLimit (fun n (x : Segment) => F n x.val) (fun x => g x.val) ∧
      DifferentiableOn ℝ g Segment ∧ PointwiseLimit (fun n x => D n x) p ∧
      ∃ x : Segment, p x ≠ derivWithin g Segment x.val := by
  let right : Segment := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨scaledPower, powerCurve, fun _ => 0, rightMark, exercise_7_12_formula,
    exercise_7_12_functions, (differentiable_const _).differentiableOn, powersPointwise,
    right, ?_⟩
  rw [((hasDerivAt_const right.val (0 : ℝ)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc_zero_one _ right.property)]
  norm_num [rightMark, right]
abbrev PointwiseDerivativeLimitsCanDisagreeAtTheEndpoint := exercise_8_25

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W}

def asAdditive (additive : ∀ a b, f (a+b) = f a + f b) : V →+ W where
  toFun := f
  map_add' := additive
  map_zero' := by
    have atZero := additive 0 0
    rw [zero_add] at atZero
    exact (add_left_cancel ((add_zero (f 0)).trans atZero)).symm

theorem exercise_8_26_rational (additive : ∀ a b, f (a+b) = f a + f b) (q : ℚ) (x : V) :
    f ((q : ℝ) • x) = (q : ℝ) • f x :=
  map_ratCast_smul (asAdditive additive) ℝ ℝ q x
abbrev AdditiveMapsRespectRationalScalars := @exercise_8_26_rational

theorem exercise_8_26_real (additive : ∀ a b, f (a+b) = f a + f b)
    (continuous : Continuous f) : ∃ L : V →ₗ[ℝ] W, ⇑L = f :=
  ⟨{ toFun := f, map_add' := additive, map_smul' := map_real_smul (asAdditive additive) continuous },
    rfl⟩
abbrev ContinuousAdditiveMapsAreRealLinear := @exercise_8_26_real

end OSearcoid.MetricSpaces.Chapter08
