import Copson.MetricSpaces.Chapter09.InnerNorms
import Copson.MetricSpaces.Chapter04.IntegralMetric
import Copson.MetricSpaces.Chapter04.Spaces
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate ENNReal
namespace Copson.MetricSpaces.Chapter09
open Chapter04

abbrev p146_l07 := SquareSequences ℂ
abbrev SquareSummableVectors := p146_l07

theorem p146_l08 (terms : ℕ → ℂ) :
    Memℓp terms 2 ↔ Summable (fun i => ‖terms i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (f := terms) (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
abbrev ComplexSquareSummability := p146_l08

theorem p146_l09 (scalar : ℂ) (x y : SquareSummableVectors) (index : ℕ) :
    (scalar • x) index = scalar * x index ∧ (x + y) index = x index + y index := ⟨rfl, rfl⟩
abbrev SquareVectorOperations := p146_l09

theorem p146_l10 (x y : SquareSummableVectors) :
    HasSum (fun i => x i * conj (y i)) (inner ℂ y x) := by
  simpa only [RCLike.inner_apply] using lp.hasSum_inner (𝕜 := ℂ) y x
abbrev SquareVectorProductSeries := p146_l10

theorem p146_l11 : IsInnerForm (RingHom.id ℂ)
    (fun x y : SquareSummableVectors => ∑' i, x i * conj (y i)) := by
  have same : (fun x y : SquareSummableVectors => ∑' i, x i * conj (y i)) =
      (fun x y => inner ℂ y x) := by
    funext x y
    exact (p146_l10 x y).tsum_eq
  rw [same]
  exact standardComplexForm _
abbrev SquareVectorInnerForm := p146_l11

theorem p146_l12 (x : SquareSummableVectors) : ‖x‖ = Real.sqrt (∑' i, ‖x i‖ ^ 2) := by
  rw [(squareSum x).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
abbrev SquareVectorNorm := p146_l12

theorem p146_l14 : IsHilbert ℂ SquareSummableVectors ∧
    ∀ x y : SquareSummableVectors, dist x y = ‖x - y‖ :=
  ⟨Chapter04.p062_l06, dist_eq_norm⟩
abbrev SquareVectorsAreHilbert := p146_l14

abbrev p146_l18 (a b : ℝ) := Lp ℂ 2 (intervalVolume a b)
abbrev IntervalSquareClasses := p146_l18

variable {a b : ℝ}

theorem p146_l19 (f : Icc a b → ℂ) :
    MemLp f 2 (intervalVolume a b) ↔ AEStronglyMeasurable f (intervalVolume a b) ∧
      Integrable (fun t => ‖f t‖ ^ 2) (intervalVolume a b) :=
  ⟨fun member => ⟨member.1, (memLp_two_iff_integrable_sq_norm member.1).mp member⟩,
    fun data => (memLp_two_iff_integrable_sq_norm data.1).mpr data.2⟩
abbrev IntervalSquareMembership := @p146_l19

theorem p146_l20 {f g : Icc a b → ℂ} (first : MemLp f 2 (intervalVolume a b))
    (second : MemLp g 2 (intervalVolume a b)) :
    first.toLp f = second.toLp g ↔ f =ᵐ[intervalVolume a b] g :=
  MemLp.toLp_eq_toLp_iff first second
abbrev IntervalClassEquality := @p146_l20

theorem p146_l23 (point : IntervalSquareClasses a b) :
    ∃ (f : Icc a b → ℂ) (member : MemLp f 2 (intervalVolume a b)),
      Measurable f ∧ member.toLp f = point :=
  ⟨point, Lp.memLp point, (Lp.stronglyMeasurable point).measurable,
    Lp.toLp_coeFn point (Lp.memLp point)⟩
abbrev MeasurableRepresentativeOfClass := @p146_l23

theorem p146_l23_b (scalar : ℂ) (f g : IntervalSquareClasses a b) :
    ⇑(f + g) =ᵐ[intervalVolume a b] ⇑f + ⇑g ∧
    ⇑(scalar • f) =ᵐ[intervalVolume a b] scalar • ⇑f ∧
    ⇑(0 : IntervalSquareClasses a b) =ᵐ[intervalVolume a b] 0 :=
  ⟨Lp.coeFn_add f g, Lp.coeFn_smul scalar f, Lp.coeFn_zero ℂ 2 (intervalVolume a b)⟩
abbrev IntervalClassOperations := @p146_l23_b

theorem p146_l25 (f g : IntervalSquareClasses a b) :
    Integrable (fun t => f t * conj (g t)) (intervalVolume a b) ∧
      inner ℂ g f = ∫ t, f t * conj (g t) ∂(intervalVolume a b) := by
  constructor
  · simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) g f
  · simp only [L2.inner_def, RCLike.inner_apply]
abbrev IntervalClassProductIntegral := @p146_l25

theorem p146_l27 (a b : ℝ) : IsInnerForm (RingHom.id ℂ)
    (fun f g : IntervalSquareClasses a b => ∫ t, f t * conj (g t) ∂(intervalVolume a b)) := by
  have same (f g : IntervalSquareClasses a b) := (p146_l25 f g).2
  simpa only [same] using standardComplexForm (IntervalSquareClasses a b)
abbrev IntervalClassInnerForm := p146_l27

theorem p146_l28 (f : IntervalSquareClasses a b) :
    ‖f‖ = Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂(intervalVolume a b)) := by
  have square : ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f f := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  rw [(p146_l25 f f).2] at square
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
    Complex.ofReal_inj] at square
  rw [← square, Real.sqrt_sq (norm_nonneg _)]
abbrev IntervalSquareNorm := @p146_l28

theorem p146_l30 (a b : ℝ) : IsHilbert ℂ (IntervalSquareClasses a b) ∧
    ∀ f g : IntervalSquareClasses a b, dist f g = ‖f - g‖ :=
  ⟨inferInstance, dist_eq_norm⟩
abbrev IntervalSquareClassesAreHilbert := p146_l30

end Copson.MetricSpaces.Chapter09
