import Vasudeva.MetricSpaces.Chapter03.Continuity
import Vasudeva.MetricSpaces.Chapter01.Area
import Vasudeva.MetricSpaces.Chapter01.Sphere
import Vasudeva.MetricSpaces.Chapter02.Balls
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Irrational

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Metric Topology Chapter01
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

-- 114:28-115:3 Euclidean continuity is coordinatewise, with each coordinate nonexpanding.
theorem example_3_1_13_i {n : ℕ} (f : X → EuclideanSpace ℝ (Fin n)) :
    (Continuous f ↔ ∀ i, Continuous (fun x => f x i)) ∧
    (∀ x y i, |f x i - f y i| ≤ dist (f x) (f y)) := by
  refine ⟨⟨fun regular i => (PiLp.continuous_apply _ _ i).comp regular,
    fun coordinates => (PiLp.continuous_toLp _ _).comp (continuous_pi coordinates)⟩, ?_⟩
  intro x y i
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le _ _ _
abbrev EuclideanCoordinateTest := @example_3_1_13_i

lemma continuousPair {u v : X → ℝ} (first : Continuous u) (second : Continuous v) :
    Continuous (fun x => (⟨u x, v x⟩ : ℂ)) := by
  have identity : (fun x => (⟨u x, v x⟩ : ℂ)) =
      (fun x => (u x : ℂ) + v x * Complex.I) :=
    funext fun x => (Complex.re_add_im (⟨u x, v x⟩ : ℂ)).symm
  rw [identity]
  exact (Complex.continuous_ofReal.comp first).add
    ((Complex.continuous_ofReal.comp second).mul continuous_const)

-- 115:4-6 Circular coordinates give a continuous plane curve.
theorem example_3_1_13_ii : Continuous (fun x : ℝ => (⟨Real.cos x, Real.sin x⟩ : ℂ)) :=
  continuousPair Real.continuous_cos Real.continuous_sin
abbrev CircularCurve := example_3_1_13_ii

def trigMap (z : ℂ) : ℂ := ⟨1/2 * Real.cos z.im, 1/2 * Real.sin z.re + 1⟩

-- 115:7-20 Mixed trigonometric coordinates define a continuous complex map.
theorem example_3_1_13_iii : Continuous trigMap :=
  continuousPair (continuous_const.mul (Real.continuous_cos.comp Complex.continuous_im))
    ((continuous_const.mul (Real.continuous_sin.comp Complex.continuous_re)).add continuous_const)
abbrev MixedTrigContinuous := example_3_1_13_iii

-- 115:21-36 Stereographic coordinates vary continuously on the finite chart.
theorem example_3_1_13_iv : Continuous (fun z => stereo (some z)) ∧
    ∀ z, ‖stereo (some z)‖ ^ 2 = 1 := by
  refine ⟨?_, fun z => p041_l01.2 _⟩
  have denominator : Continuous scale := continuous_const.add (continuous_norm.pow 2)
  have nonzero := fun z => (scale_pos z).ne'
  exact (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    ((continuousPair ((continuous_const.mul Complex.continuous_re).div denominator nonzero)
      ((continuous_const.mul Complex.continuous_im).div denominator nonzero)).prodMk
      (((continuous_norm.pow 2).sub continuous_const).div denominator nonzero))
abbrev ContinuousSphereChart := example_3_1_13_iv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma continuousIndefinite (f : ℝ → E) (regular : Continuous f) (a : ℝ) :
    Continuous (fun t => ∫ s in a..t, f s) :=
  continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (regular.intervalIntegrable a t)
      (regular.stronglyMeasurableAtFilter _ _) regular.continuousAt).continuousAt

def integrateCurve (f : C(UnitSegment, E)) : C(UnitSegment, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), extension zero_le_one f s,
    (continuousIndefinite _ (f.continuous.comp continuous_projIcc) 0).comp continuous_subtype_val⟩

-- 115:37-60 The indefinite integral acts nonexpansively on the uniform curve space.
theorem example_3_1_13_v :
    LipschitzWith 1 (integrateCurve (E := E)) ∧ Continuous (integrateCurve (E := E)) := by
  suffices regular : LipschitzWith 1 (integrateCurve (E := E)) from ⟨regular, regular.continuous⟩
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul]
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  have regular (u : C(UnitSegment, E)) : Continuous (extension zero_le_one u) :=
    u.continuous.comp continuous_projIcc
  rw [dist_eq_norm]
  change ‖(∫ s in (0 : ℝ)..(t : ℝ), extension zero_le_one f s) -
    (∫ s in (0 : ℝ)..(t : ℝ), extension zero_le_one g s)‖ ≤ dist f g
  rw [← intervalIntegral.integral_sub ((regular f).intervalIntegrable _ _)
    ((regular g).intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist f g)
    (fun s _ => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)).trans
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right dist_nonneg t.property.2
abbrev IntegralOperatorContinuous := @example_3_1_13_v

-- 116:1-4 Arbitrary maps out of the discrete metric are continuous.
theorem example_3_1_13_vi (unit : Chapter02.UnitDiscrete X) (f : X → Y) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun a => (proposition_3_1_8 f a).mpr fun ε positive =>
    ⟨1, one_pos, fun x inside => ?_⟩
  have same : x = a := by
    by_contra different
    exact (Metric.mem_ball.mp inside).ne (unit x a different)
  subst x
  exact mem_ball_self positive
abbrev DiscreteSourceContinuous := @example_3_1_13_vi

-- 119:2-13 Pointwise complex arithmetic and modulus, with nonvanishing for reciprocals.
theorem definition_3_3_1 (f g : X → ℂ) (scalar : ℂ) (x : X) :
    (f + g) x = f x + g x ∧ (scalar • f) x = scalar * f x ∧
    (f * g) x = f x * g x ∧ (fun t => ‖f t‖) x = ‖f x‖ ∧
    ((∀ t, f t ≠ 0) → (1 / f) x = 1 / f x) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
abbrev ComplexPointwiseOperations := @definition_3_3_1

-- 119:16-18 Continuity of algebraic combinations and modulus.
theorem theorem_3_3_2 {f g : X → ℂ} (first : Continuous f) (second : Continuous g)
    (scalar : ℂ) : Continuous (f + g) ∧ Continuous (scalar • f) ∧ Continuous (f * g) ∧
    Continuous (fun x => ‖f x‖) ∧ ((∀ x, f x ≠ 0) → Continuous (1 / f)) :=
  ⟨first.add second, continuous_const.smul first, first.mul second, first.norm,
    fun nonzero => continuous_const.div first nonzero⟩
abbrev ComplexContinuousAlgebra := @theorem_3_3_2

-- 119:19-44 A quadratic complex path is continuous at two.
theorem example_3_3_3_i : ContinuousAt (fun x : ℝ => (x : ℂ) + Complex.I * x ^ 2) 2 := by
  fun_prop
abbrev ComplexQuadraticAtTwo := example_3_3_3_i

open scoped Classical in
def rationalIndicator (x : ℝ) : ℝ := if Irrational x then 0 else 1

-- 120:1-14 The rational indicator has neither a deleted limit nor continuity anywhere.
theorem example_3_3_3_ii (a : ℝ) :
    (¬∃ b, Tendsto rationalIndicator (𝓝[≠] a) (𝓝 b)) ∧ ¬ContinuousAt rationalIndicator a := by
  suffices fails : ¬∃ b, Tendsto rationalIndicator (𝓝[≠] a) (𝓝 b) from
    ⟨fails, fun regular => fails ⟨_, regular.continuousWithinAt⟩⟩
  rintro ⟨b, limit⟩
  obtain ⟨δ, positive, control⟩ := Metric.tendsto_nhdsWithin_nhds.mp limit (1/2) (by norm_num)
  have close (x : ℝ) (lower : a - δ < x) (upper : x < a) : |rationalIndicator x - b| < 1/2 :=
    by rw [← Real.dist_eq]; exact control upper.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨q, lower, upper⟩ := exists_rat_btwn (sub_lt_self a positive)
  obtain ⟨x, irrational, within⟩ := dense_irrational.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (sub_lt_self a positive))
  have first := abs_lt.mp (close q lower upper)
  have second := abs_lt.mp (close x within.1 within.2)
  simp only [rationalIndicator, if_neg (show ¬Irrational (q : ℝ) from fun impossible =>
    impossible ⟨q, rfl⟩)] at first
  simp only [rationalIndicator, if_pos (show Irrational x from irrational)] at second
  linarith
abbrev DirichletFunctionNoLimit := example_3_3_3_ii

-- 120:15-22 Evaluation at zero is continuous.
theorem example_3_3_3_iii : Continuous (fun f : C(UnitSegment, ℂ) => f ⟨0, by norm_num⟩) :=
  continuous_eval_const _
abbrev EvaluationAtZero := example_3_3_3_iii

-- 120:23-50 Integration over the unit interval is a continuous functional.
theorem example_3_3_3_iv : Continuous (fun f : C(UnitSegment, ℂ) =>
    ∫ t in (0 : ℝ)..1, extension zero_le_one f t) :=
  (continuous_eval_const (⟨1, by norm_num⟩ : UnitSegment)).comp
    (example_3_1_13_v (E := ℂ)).2
abbrev TotalIntegralContinuous := example_3_3_3_iv

-- 120:51-56 Distance from a fixed point is nonexpanding and continuous.
theorem example_3_3_3_v (a : X) :
    (∀ x y, |dist x a - dist y a| ≤ dist x y) ∧ Continuous (fun x => dist x a) :=
  ⟨fun x y => abs_dist_sub_le _ _ _, continuous_id.dist continuous_const⟩
abbrev FixedPointDistanceContinuous := @example_3_3_3_v

end Vasudeva.MetricSpaces.Chapter03
