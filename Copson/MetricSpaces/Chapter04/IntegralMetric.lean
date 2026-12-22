import Copson.MetricSpaces.Chapter04.WeightedProducts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open Filter Set Topology MeasureTheory
namespace Copson.MetricSpaces.Chapter04

variable {a b : ℝ}

def intervalVolume (a b : ℝ) : Measure (Icc a b) :=
  (volume : Measure ℝ).comap Subtype.val

instance (a b : ℝ) : IsFiniteMeasure (intervalVolume a b) where
  measure_univ_lt_top := by
    rw [intervalVolume, comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe,
      Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

def intoSquareIntegral (a b : ℝ) : C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (intervalVolume a b) :=
  ContinuousMap.toLp 2 (intervalVolume a b) ℝ

def errorSquare (ordered : a ≤ b) (f g : C(Icc a b, ℝ)) (t : ℝ) :=
  (f (projIcc a b ordered t) - g (projIcc a b ordered t)) ^ 2

lemma continuousError (ordered : a ≤ b) (f g : C(Icc a b, ℝ)) :
    Continuous (errorSquare ordered f g) :=
  ((f.continuous.comp continuous_projIcc).sub (g.continuous.comp continuous_projIcc)).pow 2

lemma integratedSquare (ordered : a ≤ b) (f g : C(Icc a b, ℝ)) :
    Chapter01.RootIntegratedSquare ordered f g ^ 2 = ∫ t in a..b, errorSquare ordered f g t := by
  simp only [Chapter01.RootIntegratedSquare, Chapter01.p007_l23, sq_abs]
  exact Real.sq_sqrt (intervalIntegral.integral_nonneg ordered fun _ _ => sq_nonneg _)

lemma squareIntegralDistance (ordered : a ≤ b) (f g : C(Icc a b, ℝ)) :
    dist (intoSquareIntegral a b f) (intoSquareIntegral a b g) =
      Chapter01.RootIntegratedSquare ordered f g := by
  have nonnegative : 0 ≤ Chapter01.RootIntegratedSquare ordered f g := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ dist_nonneg nonnegative).mp
  rw [integratedSquare ordered, intervalIntegral.integral_of_le ordered,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc,
    dist_eq_norm, ← map_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have represents : (intoSquareIntegral a b (f - g) : Icc a b → ℝ) =ᵐ[intervalVolume a b] f - g :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (intervalVolume a b) (f - g)
  filter_upwards [represents] with t same
  simp only [real_inner_self_eq_norm_sq, same, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    errorSquare, projIcc_val]

theorem p064_l02 (ordered : a < b) : Chapter02.IsMetric (Chapter01.RootIntegratedSquare ordered.le) := by
  have injective : Function.Injective (intoSquareIntegral a b) := by
    intro f g same
    apply ContinuousMap.ext
    intro t
    by_contra different
    have positive : 0 < ∫ x in a..b, errorSquare ordered.le f g x := by
      apply intervalIntegral.integral_pos ordered (continuousError _ f g).continuousOn
        (fun _ _ => sq_nonneg _)
      refine ⟨t.val, t.property, ?_⟩
      simpa [errorSquare] using sq_pos_of_ne_zero (sub_ne_zero.mpr different)
    rw [← integratedSquare, ← squareIntegralDistance, same, dist_self] at positive
    norm_num at positive
  have metric := Chapter02.pullbackMetric _ injective
  simpa only [squareIntegralDistance ordered.le] using metric
abbrev IntegratedSquareMetric := @p064_l02

theorem p064_l18 (ordered : a ≤ b) (terms : ℕ → C(Icc a b, ℝ)) (limit : C(Icc a b, ℝ))
    (converges : Tendsto (fun n => Chapter01.RootIntegratedSquare ordered (terms n) limit)
      atTop (𝓝 0)) {c d : ℝ} (left : a ≤ c) (inside : c ≤ d) (right : d ≤ b) :
    Tendsto (fun n => ∫ t in c..d, errorSquare ordered (terms n) limit t) atTop (𝓝 0) := by
  have squares := converges.pow 2
  simp only [zero_pow (by decide : 2 ≠ 0), integratedSquare] at squares
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg inside (fun _ _ => sq_nonneg _))
    (fun n => ?_) squares
  exact intervalIntegral.integral_mono_interval left inside right
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((continuousError ordered (terms n) limit).intervalIntegrable _ _)
abbrev SquareErrorVanishesOnSubintervals := @p064_l18

theorem p065_l11 (ordered : a < b) :
    Function.Injective (intoSquareIntegral a b) ∧
    (∀ f g, dist (intoSquareIntegral a b f) (intoSquareIntegral a b g) =
      Chapter01.RootIntegratedSquare ordered.le f g) ∧
    DenseRange (intoSquareIntegral a b) ∧ CompleteSpace (Lp ℝ 2 (intervalVolume a b)) := by
  refine ⟨fun f g same => ((p064_l02 ordered).1 f g).mp ?_, squareIntegralDistance ordered.le,
    ContinuousMap.toLp_denseRange ℝ (intervalVolume a b) ℝ (by norm_num), inferInstance⟩
  rw [← squareIntegralDistance, same, dist_self]
abbrev SquareIntegralCompletion := @p065_l11

end Copson.MetricSpaces.Chapter04
