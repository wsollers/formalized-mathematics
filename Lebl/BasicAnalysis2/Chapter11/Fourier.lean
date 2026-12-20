import Lebl.BasicAnalysis2.Chapter11.Exponential
import Lebl.BasicAnalysis2.Chapter11.Stone
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Order.Filter.AtTopBot.Interval

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory AddCircle
open scoped Topology Real ComplexConjugate InnerProductSpace

abbrev Turn := 2 * Real.pi
local instance turnPos : Fact (0 < Turn) := ⟨by unfold Turn; positivity⟩
abbrev Torus := AddCircle Turn
def p192_l17 (n : ℤ) (x : ℝ) := phase (n*x)
abbrev Mode := p192_l17 -- 192:11-22 The signed-frequency exponential form of a trigonometric monomial.
theorem p192_l23 (n : ℤ) (x : ℝ) : Mode n x = (phase x)^n ∧
    fourier n (x : Torus) = Mode n x := by
  constructor
  · simp [Mode,p192_l17,phase,← Complex.exp_int_mul,mul_assoc]
  · rw [fourier_coe_apply]
    unfold Mode p192_l17 phase Turn
    push_cast; congr 1; field_simp <;> ring
abbrev LaurentOnCircle := p192_l23 -- 192:23-35 The angular, periodic quotient and Laurent descriptions coincide.
theorem modeNorm (n : ℤ) (x : ℝ) : ‖Mode n x‖ = 1 := by
  exact phaseNorm _
theorem p192_l36 (n : ℤ) (x : ℝ) :
    HasDerivAt (Mode n) (Complex.I*n*Mode n x) x ∧
    HasDerivAt (deriv (Mode n)) (-(n:ℂ)^2*Mode n x) x := by
  have d (y : ℝ) : HasDerivAt (Mode n) (Complex.I*n*Mode n y) y := by
    have e : Mode n = fun s : ℝ => fourier n (s : Torus) := funext fun s => (p192_l23 n s).2.symm
    rw [e]
    convert hasDerivAt_fourier Turn n y using 1
    unfold Turn; push_cast; field_simp
  refine ⟨d x,?_⟩
  rw [show deriv (Mode n) = fun y => Complex.I*n*Mode n y from funext fun y => (d y).deriv]
  convert! (d x).const_mul (Complex.I*n) using 1
  linear_combination -((n:ℂ)^2*Mode n x)*Complex.I_sq
abbrev ModeEigenvalues := p192_l36 -- 192:36-51 First and second derivatives diagonalize in the exponential modes.
theorem p192_l52 (n : ℤ) : Function.Periodic (Mode n) Turn := by
  intro x; rw [← (p192_l23 n _).2,← (p192_l23 n _).2,AddCircle.coe_add_period]
abbrev ModePeriod := p192_l52 -- 192:52-54 All integer modes have period two pi.

def frequencies (N : ℕ) := Finset.Icc (-(N:ℤ)) N
def p193_l03 (c : ℤ → ℂ) (N : ℕ) (z : Torus) :=
  ∑ n ∈ frequencies N, c n*fourier n z
abbrev TrigPolynomial := p193_l03 -- 193:3-8 Include both endpoint modes and the constant coefficient.
theorem p193_l09 (c : ℤ → ℂ) (N : ℕ) (m : ℤ) :
    fourierCoeff (TrigPolynomial c N) m = if m ∈ frequencies N then c m else 0 := by
  let u := fun n : ℤ => fun z : Torus => c n*fourier n z
  have i (n) (_ : n ∈ frequencies N) : Integrable (u n) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by unfold u; fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [show TrigPolynomial c N = ∑ n ∈ frequencies N, u n by ext; simp [TrigPolynomial,p193_l03,u],
    fourierCoeff.sum _ _ i,Finset.sum_apply]
  simp only [u,fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  simp [eq_comm]
abbrev ExtractMode := p193_l09 -- 193:9-38 Integrating against the opposite frequency extracts exactly one coefficient, or zero outside the band.

private theorem negateBand (N : ℕ) (u : ℤ → ℂ) :
    ∑ i ∈ frequencies N, u (-i) = ∑ i ∈ frequencies N, u i := by
  apply Finset.sum_bij' (fun i _ => -i) (fun i _ => -i)
  all_goals simp [frequencies] <;> intros <;> omega

theorem proposition_11_8_1 (c : ℤ → ℂ) (N : ℕ) :
    (∀ z, conj (TrigPolynomial c N z) = TrigPolynomial c N z) ↔
      ∀ i ∈ frequencies N, c (-i) = conj (c i) := by
  let d := fun i => conj (c (-i))
  have e (z : Torus) : conj (TrigPolynomial c N z) = TrigPolynomial d N z := by
    unfold TrigPolynomial p193_l03
    rw [map_sum,← negateBand N (fun i => d i * fourier i z)]
    simp only [d,neg_neg,map_mul,fourier_neg]
  simp_rw [e]
  constructor
  · intro h i hi
    have k := congrArg (fun f : Torus → ℂ => fourierCoeff f i) (funext h)
    simp [p193_l09,hi,d] at k
    simpa using congrArg conj k
  intro h z
  exact Finset.sum_congr rfl fun i hi => by simp [d,h i hi]
abbrev RealityCriterion := proposition_11_8_1 -- 193:39-65 Conjugation reflects the frequency spectrum, including frequency zero.
theorem proposition_11_8_2 (c : ℤ → ℂ) (N : ℕ) (h : ∀ z, TrigPolynomial c N z = 0) :
    ∀ i ∈ frequencies N, c i = 0 := by
  intro i hi
  have t := (p193_l09 c N i).symm
  rw [if_pos hi,show TrigPolynomial c N = fun _ => 0 from funext h] at t
  simpa [fourierCoeff] using t
abbrev IndependentModes := proposition_11_8_2 -- 193:66-74 A zero trigonometric polynomial has zero coefficients throughout its band.
def p193_l77 (c : ℤ → ℂ) (n : ℤ) (x : ℝ) := c n*Mode n x
abbrev FormalFourierTerm := p193_l77 -- 193:77-194:6 A formal expansion makes no convergence assertion.
def p194_l15 (c : ℤ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ frequencies N, FormalFourierTerm c n x
abbrev SymmetricSum := p194_l15 -- 194:7-21 Symmetric truncation is an ordered limit, not unconditional summation.
def p194_l22 (f : ℝ → ℂ) := fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) f
abbrev Spectrum := p194_l22 -- 194:22-39 Coefficients of the periodic extension of data on the principal interval.
theorem p194_l25 (f : ℝ → ℂ) (n : ℤ) :
    Spectrum f n = (1/Turn : ℝ) • ∫ x in -π..π, Mode (-n) x * f x := by
  unfold Spectrum p194_l22
  rw [fourierCoeffOn_eq_integral]
  rw [show π - -π = Turn by unfold Turn; ring]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (fun w : ℂ => w * f x) (p192_l23 (-n) x).2
abbrev SpectrumIntegral := p194_l25 -- 194:22-29 Average over the period after multiplying by the negative frequency.

theorem exercise_11_7_8 (f : ℝ → ℂ) (h : ContinuousOn f (Icc (-π) π)) (e : f (-π) = f π)
    (ε : ℝ) (p : 0 < ε) : ∃ s : Finset ℤ, ∃ c : ℤ → ℂ,
    ∀ x ∈ Icc (-π) π, ‖f x-∑ n ∈ s, c n * Mode n x‖ < ε := by
  classical
  have b : -π+Turn = π := by unfold Turn; ring
  let g : C(Torus,ℂ) := ⟨AddCircle.liftIco Turn (-π) f, AddCircle.liftIco_continuous
    (by rwa [b]) (by rwa [b])⟩
  have k : g ∈ closure (↑(Submodule.span ℂ (range (@fourier Turn))) : Set C(Torus,ℂ)) := by
    change g ∈ (Submodule.span ℂ (range (@fourier Turn))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨v,hv,r⟩ := Metric.mem_closure_iff.mp k ε p
  obtain ⟨c,w⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨c.support,c,fun x hx => ?_⟩
  have q : g (x : Torus) = f x := by
    rcases hx.2.eq_or_lt with rfl|l
    · have t : (π : Torus) = ((-π:ℝ) : Torus) := by
        simpa [b] using AddCircle.coe_add_period Turn (-π)
      rw [t,← e]; exact AddCircle.liftIco_coe_apply (by rw [b]; exact ⟨le_rfl,by linarith [Real.pi_pos]⟩)
    exact AddCircle.liftIco_coe_apply (by rw [b]; exact ⟨hx.1,l⟩)
  have l := ((g-v).norm_coe_le_norm (x : Torus)).trans_lt (by rwa [dist_eq_norm] at r)
  simpa [← w,Finsupp.sum,ContinuousMap.sum_apply,q,(p192_l23 _ _).2] using l
abbrev PeriodicApproximation := exercise_11_7_8 -- 190:23-29 Glue the endpoints and approximate in the dense span of the circle characters.

theorem p197_l61 : Orthonormal ℂ (fun n => fourierLp (T := Turn) 2 n) :=
  orthonormal_fourier
abbrev NormalizedCharacters := p197_l61 -- 197:61-69 Use probability Haar measure, equivalently divide the modes by the square root of the period for length measure.

abbrev PeriodL2 := Lp ℂ 2 (haarAddCircle (T := Turn))
theorem p200_l05 (f : Torus → ℂ) (n : ℤ) : fourierCoeff f n =
    (1/Turn:ℝ) • ∫ x in -π..π, Mode (-n) x*f x := by
  rw [fourierCoeff_eq_intervalIntegral f n (-π),show -π+Turn = π by unfold Turn; ring]
  simp_rw [(p192_l23 _ _).2,smul_eq_mul]
abbrev HaarNormalization := p200_l05 -- 200:5-42 Probability measure gives the usual angular coefficient without an extra normalization of modes.
theorem p200_l43 (f : PeriodL2) (N : ℕ) :
    ∑ i ∈ frequencies N, ‖fourierCoeff f i‖^2 ≤ ‖f‖^2 := by
  simp_rw [← fourierBasis_repr,HilbertBasis.repr_apply_apply]
  exact fourierBasis.orthonormal.sum_inner_products_le f
abbrev FourierContraction := p200_l43 -- 200:43-70 Truncation cannot increase the normalized squared norm.

theorem theorem_11_8_13 (f g : PeriodL2) :
    Tendsto (fun N => ‖f - ∑ n ∈ frequencies N, fourierCoeff f n • fourierLp 2 n‖^2) atTop (𝓝 0) ∧
    HasSum (fun n => fourierCoeff f n*conj (fourierCoeff g n)) (⟪g,f⟫_ℂ) ∧
    HasSum (fun i => ‖fourierCoeff f i‖^2) (∫ x, ‖f x‖^2 ∂haarAddCircle) := by
  refine ⟨?_,?_,hasSum_sq_fourierCoeff f⟩
  · have t : Tendsto frequencies atTop atTop :=
      Finset.tendsto_Icc_neg
    have l := (hasSum_fourier_series_L2 f).comp t
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := f)).sub l).norm.pow 2
  · simp_rw [← fourierBasis_repr,HilbertBasis.repr_apply_apply,inner_conj_symm]
    simpa only [mul_comm] using fourierBasis.hasSum_inner_mul_inner g f
abbrev ParsevalSeries := theorem_11_8_13 -- 204:3-205:87 Symmetric mean-square convergence, polarized coefficients and total energy, for all periodic square-integrable classes.
theorem p204_l44 {f : ℝ → ℂ} (h : MemLp f 2 (volume.restrict (Ioc (-π) π))) :
    HasSum (fun n => ‖Spectrum f n‖^2) ((1/Turn:ℝ)*(∫ x in -π..π, ‖f x‖^2)) := by
  simpa [Spectrum,p194_l22,Turn,one_div,sub_neg_eq_add,two_mul] using
    hasSum_sq_fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) h
abbrev IntervalParseval := @p204_l44 -- 204:38-60 Energy identity in the original angular coordinate.

end Lebl.BasicAnalysis2.Chapter11
