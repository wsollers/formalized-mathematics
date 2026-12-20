import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Matrices
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set
open scoped Topology ComplexConjugate Asymptotics ContDiff

variable {f : ℂ → ℂ} {U : Set ℂ} {z a : ℂ}

abbrev definition_2_1_1 (f : ℂ → ℂ) (U : Set ℂ) := ∀ z ∈ U, DifferentiableAt ℂ f z
abbrev Holomorphic := definition_2_1_1

theorem p027_l05 : HasDerivAt f a z ↔
    Tendsto (fun h => (f (z+h) - f z) / h) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
abbrev ComplexQuotientLimit := @p027_l05

theorem p027_l15 (hU : IsOpen U) : Holomorphic f U ↔ DifferentiableOn ℂ f U :=
  ⟨fun h z hz => (h z hz).differentiableWithinAt,
    fun h z hz => h.differentiableAt (hU.mem_nhds hz)⟩
abbrev OpenHolomorphy := @p027_l15

theorem p026_l11 (P : Polynomial ℂ)
    (h : ∀ z, deriv (fun w => P.eval w) z = P.eval z) : P = 0 := by
  have e : P.derivative = P := Polynomial.funext fun z => (P.hasDerivAt z).deriv.symm.trans (h z)
  by_contra hn
  exact (Polynomial.degree_derivative_lt hn).ne (congrArg Polynomial.degree e)
abbrev PolynomialExponentialObstruction := p026_l11

theorem p026_l13 (P : Polynomial ℂ) (p w : ℂ) :
    P.eval w = ∑ n ∈ Finset.range (P.natDegree + 1),
      (Polynomial.taylor p P).coeff n * (w-p)^n := by
  rw [← Polynomial.taylor_eval_sub p P w, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_taylor]
abbrev ShiftedPolynomial := p026_l13

theorem p026_l16 (P : Polynomial ℂ) (p : ℂ) :
    (Polynomial.taylor p P).coeff 0 = P.eval p ∧
    Tendsto (fun h => (P.eval (p+h) - P.eval p) / h) (𝓝[≠] 0)
      (𝓝 ((Polynomial.taylor p P).coeff 1)) := by
  rw [Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one]
  exact ⟨rfl, (p027_l05 (f := fun w => P.eval w) (z := p) (a := P.derivative.eval p)).mp (P.hasDerivAt p)⟩
abbrev FirstTaylorCoefficient := p026_l16

theorem p026_l29 : HasDerivAt f a z ↔
    (fun t => f (z+t) - f z - a*t) =o[𝓝 (0 : ℂ)] (fun t => ‖t‖) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_norm_right]
  simp only [smul_eq_mul,mul_comm a]
abbrev InfinitesimalError := @p026_l29

theorem p026_l36 (e : ℂ → ℂ) :
    (e =o[𝓝[≠] (0 : ℂ)] (fun t => ‖t‖)) ↔
      Tendsto (fun t => e t / (‖t‖ : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using (Asymptotics.isLittleO_iff_tendsto'
    (f := e) (g := fun t : ℂ => (‖t‖ : ℂ)) (l := 𝓝[≠] (0 : ℂ))
    (by filter_upwards [self_mem_nhdsWithin] with t ht using
          fun h => (ht (show t = 0 by simpa using h)).elim))
abbrev PuncturedError := p026_l36

theorem proposition_2_1_2 (P : Polynomial ℂ) : Holomorphic (fun z => P.eval z) univ :=
  fun z _ => (P.hasDerivAt z).differentiableAt
abbrev EntirePolynomial := proposition_2_1_2

theorem proposition_2_1_3 (h : Holomorphic f U) : ContinuousOn f U :=
  fun z hz => (h z hz).real_of_complex.continuousAt.continuousWithinAt
abbrev HolomorphicContinuous := @proposition_2_1_3

theorem exercise_2_1_1 (h : Holomorphic f U) : ContinuousOn f U := by
  intro z hz
  suffices ContinuousAt f z from this.continuousWithinAt
  have shift : 𝓝[≠] z = Filter.map (fun t => z+t) (𝓝[≠] (0 : ℂ)) := by simp
  rw [continuousAt_iff_punctured_nhds, shift, tendsto_map'_iff]
  have q := p027_l05.mp (h z hz).hasDerivAt
  have t : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l := (q.mul t).add (tendsto_const_nhds (x := f z))
  rw [mul_zero, zero_add] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp [div_mul_cancel₀ _ (show w ≠ 0 from hw)]
abbrev ContinuityFromQuotients := @exercise_2_1_1

theorem exercise_2_1_2 (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have e := (differentiableAt_complex_iff_differentiableAt_real.mp h).2
  have d : fderiv ℝ (conj : ℂ → ℂ) z = conjCLE.toContinuousLinearMap :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [d] at e
  change conj I = I * conj 1 at e
  have := congrArg im e
  norm_num at this
abbrev NowhereComplexConjugation := exercise_2_1_2

theorem exercise_2_1_3 (z : ℂ) :
    DifferentiableAt ℂ (fun w => w * conj w) z ↔ z = 0 := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) z).mul
    (conjCLE.toContinuousLinearMap.hasFDerivAt (x := z))
  change HasFDerivAt (fun w : ℂ => w * conj w) _ z at d
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right d.differentiableAt, d.fderiv]
  change z * conj I + conj z * I = I * (z * conj 1 + conj z * 1) ↔ _
  rw [conj_I, map_one]
  constructor
  · intro e
    have : (2:ℂ) * z * I = 0 := by linear_combination -e
    simpa [I_ne_zero] using this
  · rintro rfl; simp
abbrev SquaredModulusAtZeroOnly := exercise_2_1_3

theorem p027_l37 (L : ℂ →L[ℝ] ℂ) : HasFDerivAt f L z ↔
    Tendsto (fun h => ‖f (z+h) - f z - L h‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto, ← map_add_left_nhds_zero z, tendsto_map'_iff]
  simp [Function.comp_def, div_eq_mul_inv, mul_comm]
abbrev RealDifferentialLimit := @p027_l37

def p027_l46 (f : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := fderiv ℝ f z
  !![(D 1).re, (D I).re; (D 1).im, (D I).im]
abbrev Jacobian := p027_l46

theorem p027_l47 (h : DifferentiableAt ℝ f z) (w : ℂ) :
    HasLineDerivAt ℝ (fun t => (f t).re) (fderiv ℝ f z w).re z w ∧
    HasLineDerivAt ℝ (fun t => (f t).im) (fderiv ℝ f z w).im z w :=
  ⟨(reCLM.hasFDerivAt.comp z h.hasFDerivAt).hasLineDerivAt w,
   (imCLM.hasFDerivAt.comp z h.hasFDerivAt).hasLineDerivAt w⟩
abbrev JacobianEntries := @p027_l47

def p028_l16 (x y : ℂ) := x.re = y.im ∧ x.im = -y.re
abbrev CauchyRiemann := p028_l16

theorem p028_l03 (x y : ℂ) : CauchyRiemann x y ↔ y = I * x := by
  simp [CauchyRiemann, p028_l16, Complex.ext_iff]; constructor <;>
    rintro ⟨h,k⟩ <;> constructor <;> linarith
abbrev QuarterTurnCriterion := p028_l03

theorem proposition_2_1_4 :
    (DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧
      CauchyRiemann (fderiv ℝ f z 1) (fderiv ℝ f z I)) ∧
    (DifferentiableAt ℂ f z → deriv f z = fderiv ℝ f z 1 ∧
      deriv f z = -I * fderiv ℝ f z I) := by
  refine ⟨by rw [p028_l03]; exact differentiableAt_complex_iff_differentiableAt_real, ?_⟩
  intro h
  obtain ⟨hr,hi⟩ := differentiableAt_complex_iff_differentiableAt_real.mp h
  rw [complexOfReal_deriv hr hi, hi, smul_eq_mul, ← mul_assoc]
  simp
abbrev ComplexDifferentialTest := @proposition_2_1_4

theorem p029_l07 (o : IsOpen U) (h : Holomorphic f U) : ContDiffOn ℂ ∞ f U :=
  ((p027_l15 o).mp h).contDiffOn o
abbrev HolomorphicSmooth := @p029_l07

theorem exercise_2_1_4 : Holomorphic exp univ ∧ Holomorphic sin univ ∧
    Holomorphic cos univ ∧ deriv exp = exp :=
  ⟨fun z _ => (hasDerivAt_exp z).differentiableAt,
   fun z _ => (hasDerivAt_sin z).differentiableAt,
   fun z _ => (hasDerivAt_cos z).differentiableAt, funext fun z => (hasDerivAt_exp z).deriv⟩
abbrev EntireElementaryFunctions := exercise_2_1_4

theorem exercise_2_1_5 (o : IsOpen U) (c : IsPreconnected U) (h : Holomorphic f U)
    (hr : ∀ z ∈ U, (f z).im = 0) : ∃ a : ℝ, ∀ z ∈ U, f z = a := by
  have hz : U.EqOn (deriv f) 0 := by
    intro z hz
    have zero (v : ℂ) : (deriv f z * v).im = 0 := by
      have e : (fun t => (f t).im) =ᶠ[𝓝 z] fun _ => 0 :=
        (o.eventually_mem hz).mono fun t ht => hr t ht
      have d := (p027_l47 (h z hz).real_of_complex v).2.lineDeriv
      rw [e.lineDeriv_eq, (h z hz).hasDerivAt.complexToReal_fderiv.fderiv] at d
      simpa [lineDeriv] using d.symm
    exact Complex.ext (by simpa using zero I) (by simpa using zero 1)
  obtain ⟨a,ha⟩ := o.exists_is_const_of_deriv_eq_zero c ((p027_l15 o).mp h) hz
  exact ⟨a.re, fun z hzu => Complex.ext (by simp [ha z hzu]) (by simp [hr z hzu])⟩
abbrev RealImageConstant := @exercise_2_1_5

private theorem second (o : IsOpen U) (h : Holomorphic f U) (hz : z ∈ U)
    (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    lineDeriv ℝ (fun t => lineDeriv ℝ (L ∘ f) t w) z w =
      L (deriv (deriv f) z * w * w) := by
  have e : (fun t => lineDeriv ℝ (L ∘ f) t w) =ᶠ[𝓝 z] fun t => L (deriv f t * w) := by
    filter_upwards [o.mem_nhds hz] with t ht
    exact (L.hasFDerivAt.comp t (h t ht).hasDerivAt.complexToReal_fderiv |>.hasLineDerivAt w).lineDeriv
  rw [e.lineDeriv_eq]
  have d := (((p027_l15 o).mp h).deriv o).differentiableAt (o.mem_nhds hz)
  have k := (L.hasFDerivAt.comp z (d.hasDerivAt.mul_const w).complexToReal_fderiv).hasLineDerivAt w
  exact k.lineDeriv

def pureSecond (u : ℂ → ℝ) (z w : ℂ) :=
  lineDeriv ℝ (fun t => lineDeriv ℝ u t w) z w

theorem exercise_2_1_6 (o : IsOpen U) (h : Holomorphic f U) (hz : z ∈ U) :
    ∀ L : ℂ →L[ℝ] ℝ, pureSecond (L ∘ f) z 1 + pureSecond (L ∘ f) z I = 0 := by
  intro L
  simp only [pureSecond, second o h hz, mul_one, mul_assoc, I_mul_I, mul_neg_one, map_neg,
    add_neg_cancel]
abbrev HarmonicComponents := @exercise_2_1_6

theorem exercise_2_1_7 (o : IsOpen U) (h : Holomorphic f U) (hz : z ∈ U)
    (L : ℂ →L[ℝ] ℝ) : pureSecond (L ∘ f) z 1 * pureSecond (L ∘ f) z I -
      (lineDeriv ℝ (fun t => lineDeriv ℝ (L ∘ f) t I) z 1)^2 ≤ 0 := by
  have e := exercise_2_1_6 o h hz L
  rw [show pureSecond (L ∘ f) z I = -pureSecond (L ∘ f) z 1 by linarith]
  rw [mul_neg, ← sq]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans (sq_nonneg _))
abbrev NonpositiveHessians := @exercise_2_1_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
