import Copson.MetricSpaces.Chapter01.Limits
import Copson.MetricSpaces.Chapter02.Subsets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter02

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_2_6_i :
    IsMetric (fun x y : X × Y => dist x.1 y.1 + dist x.2 y.2) := by
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · change dist x.1 y.1 + dist x.2 y.2 = 0 ↔ x = y
    have first : 0 ≤ dist x.1 y.1 := dist_nonneg
    have second : 0 ≤ dist x.2 y.2 := dist_nonneg
    rw [add_eq_zero_iff_of_nonneg first second, dist_eq_zero, dist_eq_zero]
    exact Prod.ext_iff.symm
  · change dist y.1 z.1 + dist y.2 z.2 ≤
      (dist x.1 y.1 + dist x.2 y.2) + (dist x.1 z.1 + dist x.2 z.2)
    linarith [dist_triangle_left y.1 z.1 x.1, dist_triangle_left y.2 z.2 x.2]
abbrev ProductSumMetric := @exercise_2_6_i

theorem exercise_2_6_ii :
    IsMetric (fun x y : X × Y => max (dist x.1 y.1) (dist x.2 y.2)) :=
  p025_l13 (X := X × Y)
abbrev ProductMaximumMetric := @exercise_2_6_ii

theorem exercise_2_6_iii :
    IsMetric (fun x y : X × Y => Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2)) := by
  have formula : (fun x y : X × Y => dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)) =
      fun x y => Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) := by
    funext x y
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] <;> rfl
  rw [← formula]
  exact pullbackMetric _ (WithLp.toLp_injective 2)
abbrev ProductQuadraticMetric := @exercise_2_6_iii

theorem exercise_2_1 :
    IsMetric (fun x y : ℝ × ℝ => max |x.1 - y.1| |x.2 - y.2|) := by
  simpa only [Real.dist_eq] using (exercise_2_6_ii (X := ℝ) (Y := ℝ))
abbrev PlaneMaximumMetric := exercise_2_1

variable {a b : ℝ}

theorem exercise_2_2 (_ordered : a ≤ b) :
    IsMetric (fun f g : C(Icc a b, ℝ) => ⨆ t, |f t - g t|) := by
  have formula : (dist : C(Icc a b, ℝ) → C(Icc a b, ℝ) → ℝ) =
      fun f g => ⨆ t, |f t - g t| := funext fun f => funext fun g => Chapter01.p007_l14 f g
  rw [← formula]
  exact p025_l13
abbrev ContinuousIntervalSupMetric := @exercise_2_2

def extendInterval (ordered : a ≤ b) (f : Icc a b → ℝ) : ℝ → ℝ := f ∘ projIcc a b ordered

abbrev SmoothInterval (ordered : a ≤ b) :=
  {f : Icc a b → ℝ // DifferentiableOn ℝ (extendInterval ordered f) (Icc a b) ∧
    ContinuousOn (derivWithin (extendInterval ordered f) (Icc a b)) (Icc a b)}

def derivativeTrace (ordered : a ≤ b) (f : SmoothInterval ordered) : C(Icc a b, ℝ) :=
  ⟨(Icc a b).restrict (derivWithin (extendInterval ordered f.val) (Icc a b)),
    continuousOn_iff_continuous_restrict.mp f.property.2⟩

private def initialData (ordered : a ≤ b) (f : SmoothInterval ordered) :=
  (f.val ⟨a, left_mem_Icc.mpr ordered⟩, derivativeTrace ordered f)

private lemma initialDataInjective (ordered : a ≤ b) :
    Function.Injective (initialData ordered) := by
  intro f g same
  have initial : extendInterval ordered f.val a = extendInterval ordered g.val a := by
    simpa only [extendInterval, Function.comp_apply, projIcc_left, initialData] using
      congrArg Prod.fst same
  have slopes : derivativeTrace ordered f = derivativeTrace ordered g := congrArg Prod.snd same
  have agree := eq_of_derivWithin_eq f.property.1 g.property.1
    (fun t member => DFunLike.congr_fun slopes ⟨t, mem_Icc_of_Ico member⟩) initial
  apply Subtype.ext
  funext t
  simpa only [extendInterval, Function.comp_apply, projIcc_val] using agree t t.property

theorem exercise_2_3 (ordered : a ≤ b) :
    IsMetric (fun f g : SmoothInterval ordered =>
      |f.val ⟨a, left_mem_Icc.mpr ordered⟩ - g.val ⟨a, left_mem_Icc.mpr ordered⟩| +
        ⨆ t, |derivativeTrace ordered f t - derivativeTrace ordered g t|) := by
  have product := exercise_2_6_i (X := ℝ) (Y := C(Icc a b, ℝ))
  have induced : IsMetric (fun f g : SmoothInterval ordered =>
      dist (initialData ordered f).1 (initialData ordered g).1 +
      dist (initialData ordered f).2 (initialData ordered g).2) :=
    ⟨fun f g => (product.1 (initialData ordered f) (initialData ordered g)).trans
      (initialDataInjective ordered).eq_iff, fun f g h =>
        product.2 (initialData ordered f) (initialData ordered g) (initialData ordered h)⟩
  simpa only [initialData, Real.dist_eq, Chapter01.p007_l14] using induced
abbrev InitialValueDerivativeMetric := @exercise_2_3

theorem exercise_2_4_i :
    IsMetric (dist : ℝ → ℝ → ℝ) ∧ ¬ IsMetric (fun x y : ℝ => dist x y ^ 2) := by
  refine ⟨p025_l13, fun squared => ?_⟩
  have triangle := squared.2 1 0 2
  norm_num [Real.dist_eq] at triangle
abbrev SquaringCanBreakTriangle := exercise_2_4_i

theorem exercise_2_4_ii {X : Type*} {distance : X → X → ℝ} (laws : IsMetric distance) :
    IsMetric (fun x y => min (distance x y) 1) := by
  constructor
  · intro x y
    change min (distance x y) 1 = 0 ↔ x = y
    by_cases short : distance x y ≤ 1
    · rw [min_eq_left short, laws.1]
    · rw [min_eq_right (le_of_not_ge short)]
      exact iff_of_false one_ne_zero fun same => short (by rw [(laws.1 _ _).mpr same]; norm_num)
  · intro x y z
    have first := p025_l25 laws x y
    have second := p025_l25 laws x z
    have triangle := laws.2 x y z
    simp only [min_def]
    split_ifs <;> linarith
abbrev CappingAtOnePreservesMetrics := @exercise_2_4_ii

theorem exercise_2_7 {A B : Set X} (_first : A.Nonempty) (_second : B.Nonempty)
    (proper : A ⊂ B) : Diameter A ≤ Diameter B :=
  Metric.ediam_mono proper.1
abbrev DiameterMonotonicity := @exercise_2_7

theorem exercise_2_8 {A B : Set X} (_first : A.Nonempty) (_second : B.Nonempty)
    (overlap : (A ∩ B).Nonempty) : Diameter (A ∪ B) ≤ Diameter A + Diameter B :=
  Metric.ediam_union_le overlap
abbrev IntersectingUnionDiameter := @exercise_2_8

end Copson.MetricSpaces.Chapter02
