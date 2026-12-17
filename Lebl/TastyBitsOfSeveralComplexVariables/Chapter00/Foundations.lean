import Lebl.BasicAnalysis2.Chapter08.Higher
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.PNat.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter Set
open scoped ComplexConjugate ContDiff Topology

abbrev p006_l05 := ℕ+
abbrev PositiveIndex := p006_l05

def p006_l08 {E : Type*} [TopologicalSpace E] (U : Set E) : Prop :=
  IsOpen U ∧ IsConnected U
abbrev Domain := @p006_l08

abbrev p006_l16 := Complex.equivRealProdCLM
abbrev RealPlaneCoordinates := p006_l16

theorem p006_l17 (z : ℂ) : z = (z.re : ℂ) + I * z.im := by
  rw [mul_comm, re_add_im]
abbrev ReconstructComplexNumber := p006_l17

theorem p006_l18 (z : ℂ) : (z ^ 2 = -1 ↔ z = I ∨ z = -I) ∧ I ≠ -I := by
  constructor
  · simpa only [I_sq] using (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := I))
  · intro h
    have e := congrArg Complex.im h
    norm_num at e
abbrev TwoImaginaryUnits := p006_l18

theorem p006_l21 : ∃ e : ℂ ≃A[ℝ] ℂ, e I = -I ∧ ∀ z, ‖e z‖ = ‖z‖ :=
  ⟨conjCAE, conj_I, norm_conj⟩
abbrev ExchangeImaginaryUnits := p006_l21

theorem p006_l23 (z : ℂ) : conj z = (z.re : ℂ) - I * z.im := by
  apply Complex.ext <;> simp
abbrev ConjugateCoordinates := p006_l23

theorem p006_l28 (z : ℂ) :
    z * conj z = (↑(‖z‖ ^ 2) : ℂ) ∧ ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [sq, norm_mul_self_eq_normSq, mul_conj, Complex.norm_def, normSq_apply, sq, sq]
  exact ⟨rfl, rfl⟩
abbrev EuclideanModulus := p006_l28

theorem p006_l36 (x y : ℝ) (z : ℂ) (hz : z = (x : ℂ) + I * y) :
    z.re = x ∧ z.im = y ∧
    (z.re : ℂ) = (z + conj z) / 2 ∧ (z.im : ℂ) = (z - conj z) / (2 * I) :=
  ⟨by simp [hz], by simp [hz], re_eq_add_conj z, im_eq_sub_conj z⟩
abbrev ExtractCoordinates := p006_l36

section Smooth
open Lebl.BasicAnalysis2.Chapter08
variable {n : ℕ} {U : Set (E n)} {f : E n → ℂ}

def p006_l44 (U : Set (E n)) (k : ℕ) (f : E n → ℂ) : Prop :=
  CoordinateSmooth U k (fun x => (f x).re) ∧ CoordinateSmooth U k (fun x => (f x).im)
abbrev ContinuousPartials := @p006_l44

theorem p006_l46 (hu : IsOpen U) (k : ℕ) :
    p006_l44 U k f ↔ ContDiffOn ℝ k f U := by
  rw [p006_l44, p060_l51 hu, p060_l51 hu]
  constructor
  · rintro ⟨hr, hi⟩
    have h := (ofRealCLM.contDiff.comp_contDiffOn hr).add
      ((ofRealCLM.contDiff.comp_contDiffOn hi).mul (contDiffOn_const (c := Complex.I)))
    exact h.congr fun x _ => (re_add_im (f x)).symm
  · intro h
    exact ⟨reCLM.contDiff.comp_contDiffOn h, imCLM.contDiff.comp_contDiffOn h⟩
abbrev PartialRegularityCriterion := @p006_l46

theorem p006_l49 (hu : IsOpen U) :
    ContDiffOn ℝ ∞ f U ↔ ∀ k : ℕ, 0 < k → p006_l44 U k f := by
  rw [contDiffOn_infty]
  constructor
  · exact fun h k _ => (p006_l46 hu k).mpr (h k)
  · intro h k
    cases k with
    | zero => exact ((p006_l46 hu 1).mp (h 1 one_pos)).of_le (by simp)
    | succ k => exact (p006_l46 hu _).mp (h _ (Nat.succ_pos k))
abbrev SmoothInAllPositiveOrders := @p006_l49
end Smooth

theorem p006_l51 (P : Polynomial ℂ) : Differentiable ℂ (fun z => P.eval z) :=
  fun z => (P.hasDerivAt z).differentiableAt
abbrev PolynomialsAreEntire := p006_l51

theorem p006_l54 (P : Polynomial ℂ)
    (h : ∀ z, HasDerivAt (fun w => P.eval w) (P.eval z) z) : P = 0 := by
  have e : P.derivative = P := Polynomial.funext fun z => (P.hasDerivAt z).unique (h z)
  by_contra hn
  have hlt := Polynomial.degree_derivative_lt hn
  rw [e] at hlt
  exact lt_irrefl _ hlt
abbrev PolynomialFixedByDerivative := p006_l54

theorem p006_l55 : Differentiable ℂ Complex.exp ∧ Complex.exp 0 ≠ 0 ∧
    ∀ z, HasDerivAt Complex.exp (Complex.exp z) z :=
  ⟨fun z => (Complex.hasDerivAt_exp z).differentiableAt, Complex.exp_ne_zero _,
    Complex.hasDerivAt_exp⟩
abbrev NonzeroExponentialSolution := p006_l55

theorem p007_l03 (P : Polynomial ℂ) (h : P ≠ 0) :
    P.coeff P.natDegree ≠ 0 ∧
    ∀ z, P.eval z = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k :=
  ⟨Polynomial.leadingCoeff_ne_zero.mpr h, fun z => Polynomial.eval_eq_sum_range z⟩
abbrev PolynomialDegreeAndEvaluation := p007_l03

def p007_l11 (c : ℕ → ℂ) (z value : ℂ) : Prop :=
  Tendsto (fun d : ℕ => ∑ k ∈ Finset.range (d + 1), c k * z ^ k) atTop (𝓝 value)
abbrev OrderedPowerSum := p007_l11

theorem p007_l28 {c : ℕ → ℂ} {z w : ℂ} (h : p007_l11 c z w) :
    ∃! v, p007_l11 c z v :=
  ⟨w, h, fun _ hv => tendsto_nhds_unique hv h⟩
abbrev PowerSumSingleValued := @p007_l28

abbrev p007_l31 (U : Set ℂ) (f : ℂ → ℂ) := DifferentiableOn ℂ f U
abbrev HolomorphicOn := p007_l31

theorem p007_l33 {U : Set ℂ} {f : ℂ → ℂ} (hu : IsOpen U) :
    p007_l31 U f ↔ ∀ z ∈ U, ∃ d : ℂ,
      Tendsto (fun ξ : ℂ => (f (z + ξ) - f z) / ξ) (𝓝[≠] 0) (𝓝 d) := by
  constructor
  · intro h z hz
    exact ⟨deriv f z, by simpa only [smul_eq_mul, div_eq_inv_mul] using
      (DifferentiableOn.differentiableAt h (hu.mem_nhds hz)).hasDerivAt.tendsto_slope_zero⟩
  · intro h z hz
    obtain ⟨d, hd⟩ := h z hz
    have e : HasDerivAt f d z := hasDerivAt_iff_tendsto_slope_zero.mpr
      (by simpa only [smul_eq_mul, div_eq_inv_mul] using hd)
    exact e.differentiableAt.differentiableWithinAt
abbrev ComplexIncrementCriterion := @p007_l33

theorem p007_l82 {U : Set ℂ} {f : ℂ → ℂ} (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U :=
  (hf.contDiffOn (n := ∞) hu).restrict_scalars ℝ
abbrev HolomorphicImpliesSmooth := @p007_l82

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
