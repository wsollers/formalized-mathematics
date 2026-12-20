import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Hemisphere
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Integration
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Real
open scoped Real ContDiff MeasureTheory

def p221_l70 (θ : ℝ) : R 2 := ![cos θ,sin θ]
abbrev CirclePoint := p221_l70

private def azimuth (x y : ℝ) := Complex.arg ⟨x,y⟩

private lemma azimuth_eq {θ r : ℝ} (h : θ ∈ Ioc (-π) π) (p : 0 < r) :
    azimuth (cos θ * r) (sin θ * r) = θ := by
  have e : (⟨cos θ * r,sin θ * r⟩ : ℂ) =
      (r:ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,mul_comm]
  rw [azimuth,e,Complex.arg_mul_cos_add_sin_mul_I p h]

private lemma polar_exists (x y r : ℝ) (hr : 0 ≤ r) (h : x^2 + y^2 = r^2) :
    ∃ θ ∈ Ioc (-π) π, cos θ * r = x ∧ sin θ * r = y := by
  let z : ℂ := ⟨x,y⟩
  have e : ‖z‖ = r := by
    have eq : ‖z‖^2 = r^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa [z,sq] using h
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,Complex.arg_mem_Ioc z,?_,?_⟩
  · rw [mul_comm,← e,Complex.norm_mul_cos_arg]
  rw [mul_comm,← e,Complex.norm_mul_sin_arg]

theorem p221_l71 : BijOn CirclePoint (Ioo (-π) π)
    ({x : R 2 | x 0 ^ 2 + x 1 ^ 2 = 1} \ {![-1,0]}) := by
  have ang (θ : ℝ) (h : θ ∈ Ioc (-π) π) :
      azimuth (CirclePoint θ 0) (CirclePoint θ 1) = θ := by
    simpa [CirclePoint,p221_l70] using azimuth_eq h zero_lt_one
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine ⟨by simpa [CirclePoint,p221_l70] using cos_sq_add_sin_sq t,?_⟩
    intro e
    have e' : CirclePoint t = CirclePoint π := by
      simpa [CirclePoint,p221_l70] using (show CirclePoint t = ![-1,0] from e)
    have s := ang t ⟨ht.1,ht.2.le⟩
    rw [e',ang π ⟨by linarith [pi_pos],le_rfl⟩] at s
    exact ht.2.ne s.symm
  · intro t ht s hs e
    rw [← ang t ⟨ht.1,ht.2.le⟩,← ang s ⟨hs.1,hs.2.le⟩,e]
  intro x hx
  obtain ⟨t,ht,a,b⟩ := polar_exists (x 0) (x 1) 1 zero_le_one (by simpa using hx.1)
  have e : CirclePoint t = x := by
    funext i; fin_cases i
    · simpa [CirclePoint,p221_l70] using a
    · simpa [CirclePoint,p221_l70] using b
  refine ⟨t,⟨ht.1,ht.2.lt_of_ne ?_⟩,e⟩
  rintro rfl
  exact hx.2 (by rw [← e]; simp [CirclePoint,p221_l70])
abbrev SlitCircleBijection := p221_l71

theorem p221_l72 (t : ℝ) :
    cos t * deriv (fun u => CirclePoint u 1) t -
      sin t * deriv (fun u => CirclePoint u 0) t = 1 := by
  change cos t * deriv sin t - sin t * deriv cos t = 1
  rw [(hasDerivAt_sin t).deriv,(hasDerivAt_cos t).deriv]
  nlinarith [sin_sq_add_cos_sq t]
abbrev CounterclockwiseCircle := p221_l72

theorem p221_l88 : μH[1] ({![-1,0]} : Set (R 2)) = 0 := by
  exact hausdorffMeasure_of_dimH_lt (s := ({![-1,0]} : Set (R 2))) (d := 1)
    (by rw [dimH_singleton]; simp)
abbrev OmittedCirclePointNull := p221_l88

theorem example_C_3 (P Q : R 2 → ℂ)
    (p : ContinuousOn P {x | x 0 ^ 2 + x 1 ^ 2 = 1})
    (q : ContinuousOn Q {x | x 0 ^ 2 + x 1 ^ 2 = 1}) :
    CurveIntegral ![P,Q] CirclePoint (Ioo (-π) π) =
      ∫ t in -π..π, P (CirclePoint t) * ((-sin t : ℝ) : ℂ) + Q (CirclePoint t) * (cos t : ℂ) := by
  have c : Continuous CirclePoint := by
    apply continuous_pi; intro i; fin_cases i <;> simp [CirclePoint,p221_l70] <;> fun_prop
  have h : MapsTo CirclePoint (uIcc (-π) π) {x | x 0 ^ 2 + x 1 ^ 2 = 1} :=
    fun t _ => by simpa [CirclePoint,p221_l70] using cos_sq_add_sin_sq t
  have ip : IntervalIntegrable (fun t => P (CirclePoint t) * ((-sin t : ℝ) : ℂ)) volume (-π) π :=
    ((p.comp c.continuousOn h).mul (by fun_prop)).intervalIntegrable
  have iq : IntervalIntegrable (fun t => Q (CirclePoint t) * (cos t : ℂ)) volume (-π) π :=
    ((q.comp c.continuousOn h).mul (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_add ip iq,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos]),CurveIntegral,p219_l39,Fin.sum_univ_two]
  have e₀ (t : ℝ) : deriv (fun s => (CirclePoint s 0 : ℂ)) t = ((-sin t : ℝ) : ℂ) :=
    (hasDerivAt_cos t).ofReal_comp.deriv
  have e₁ (t : ℝ) : deriv (fun s => (CirclePoint s 1 : ℂ)) t = (cos t : ℂ) :=
    (hasDerivAt_sin t).ofReal_comp.deriv
  simp only [e₀,e₁,Matrix.cons_val_zero,Matrix.cons_val_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
abbrev CircleLineIntegral := example_C_3

def p222_l33 (ψ θ : ℝ) : R 3 := ![cos θ * sin ψ,sin θ * sin ψ,cos ψ]
abbrev SpherePoint := p222_l33
def p222_l36 := Ioc (0:ℝ) (π/2) ×ˢ Ioo (-π) π
abbrev Angles := p222_l36

theorem p222_l36_model (ψ θ : ℝ) :
    (ψ,θ) ∈ Angles ↔ (θ,π/2-ψ) ∈ Ioo (-π) π ×ˢ Ico 0 (π/2) := by
  simp only [Angles,p222_l36,mem_prod,mem_Ioc,mem_Ioo,mem_Ico]; constructor <;>
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
abbrev RotateTranslateAngles := p222_l36_model

theorem p222_l37 (ψ θ : ℝ) (h : ψ ∈ Icc (0:ℝ) (π/2)) :
    SpherePoint ψ θ ∈ Cap ∧ (SpherePoint ψ θ ∈ Equator ↔ ψ = π/2) := by
  have e : (cos θ * sin ψ)^2 + (sin θ * sin ψ)^2 + cos ψ ^ 2 = 1 := by
    rw [mul_pow,mul_pow,← add_mul,cos_sq_add_sin_sq,one_mul,sin_sq_add_cos_sq]
  refine ⟨⟨e,cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos],h.2⟩⟩,?_⟩
  constructor
  · intro he
    have z : cos ψ = 0 := he.2
    rw [← arccos_cos h.1 (by linarith [h.2,pi_pos]),z,arccos_zero]
  rintro rfl
  simp [SpherePoint,p222_l33,Equator,p222_l25,cos_sq_add_sin_sq]
abbrev SphericalBoundaryTest := p222_l37

theorem p222_l36_injective : InjOn (fun p => SpherePoint p.1 p.2) Angles := by
  have inv (p : ℝ × ℝ) (h : p ∈ Angles) :
      let x := SpherePoint p.1 p.2
      (arccos (x 2),azimuth (x 0) (x 1)) = p := by
    have lt : p.1 < π := by linarith [h.1.2,pi_pos]
    exact Prod.ext (arccos_cos h.1.1.le lt.le)
      (azimuth_eq ⟨h.2.1,h.2.2.le⟩ (sin_pos_of_pos_of_lt_pi h.1.1 lt))
  intro p hp q hq eq
  exact (inv p hp).symm.trans ((congrArg (fun x : R 3 =>
    (arccos (x 2),azimuth (x 0) (x 1))) eq).trans (inv q hq))
abbrev SphericalInjectivity := p222_l36_injective

theorem p222_l39 :
    Cap \ ((fun p => SpherePoint p.1 p.2) '' Angles) ⊆ range (fun t => SpherePoint t π) := by
  intro x hx
  have e := hx.1.1
  have z := hx.1.2
  have up : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  let t := arccos (x 2)
  have ct : cos t = x 2 := cos_arccos (by linarith) up
  have ht : t ≤ π/2 := arccos_le_pi_div_two.mpr z
  have st : 0 ≤ sin t :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  obtain ⟨u,hu,a,b⟩ := polar_exists (x 0) (x 1) (sin t) st
    (by nlinarith [sin_sq_add_cos_sq t])
  have eq : SpherePoint t u = x := by
    funext i; fin_cases i
    · exact a
    · exact b
    · exact ct
  rcases (arccos_nonneg (x 2)).eq_or_lt with h | h
  · refine ⟨t,?_⟩
    have ht0 : t = 0 := h.symm
    rw [← eq]; simp [ht0,SpherePoint,p222_l33]
  rcases hu.2.eq_or_lt with h' | h'
  · exact ⟨t,h' ▸ eq⟩
  exact (hx.2 ⟨(t,u),⟨⟨h,ht⟩,hu.1,h'⟩,eq⟩).elim
abbrev OmittedMeridian := p222_l39

theorem p222_l40 :
    μH[2] (Cap \ ((fun p => SpherePoint p.1 p.2) '' Angles)) = 0 := by
  have h : ContDiff ℝ 1 (fun t => SpherePoint t π) := by
    apply contDiff_pi.mpr; intro i
    fin_cases i <;> simp [SpherePoint,p222_l33] <;> fun_prop
  exact hausdorffMeasure_of_dimH_lt (d := 2)
    (((dimH_mono p222_l39).trans h.dimH_range_le).trans_lt (by norm_num))
abbrev MeridianAreaZero := p222_l40

def jac (i j : Fin 3) (ψ θ : ℝ) :=
  deriv (fun t => SpherePoint t θ i) ψ * deriv (fun t => SpherePoint ψ t j) θ -
  deriv (fun t => SpherePoint t θ j) ψ * deriv (fun t => SpherePoint ψ t i) θ

theorem p222_l53 (ψ θ : ℝ) :
    jac 0 1 ψ θ = cos ψ * sin ψ ∧ jac 0 2 ψ θ = -sin θ * sin ψ ^ 2 ∧
      jac 1 2 ψ θ = cos θ * sin ψ ^ 2 := by
  have a := ((hasDerivAt_sin ψ).const_mul (cos θ)).deriv
  have b := ((hasDerivAt_sin ψ).const_mul (sin θ)).deriv
  have c := ((hasDerivAt_cos θ).mul_const (sin ψ)).deriv
  have d := ((hasDerivAt_sin θ).mul_const (sin ψ)).deriv
  have x (s t) : SpherePoint s t 0 = cos t * sin s := rfl
  have y (s t) : SpherePoint s t 1 = sin t * sin s := rfl
  have z (s t) : SpherePoint s t 2 = cos s := rfl
  simp only [jac,x,y,z,a,b,c,d,(hasDerivAt_cos ψ).deriv,deriv_const]
  refine ⟨?_,by ring,by ring⟩
  linear_combination (cos ψ * sin ψ) * cos_sq_add_sin_sq θ
abbrev SphericalMinors := p222_l53

theorem p222_l38 (ψ θ : ℝ) (hp : (ψ,θ) ∈ Angles) :
    0 < sin ψ ∧ ![jac 1 2 ψ θ,-jac 0 2 ψ θ,jac 0 1 ψ θ] = sin ψ • SpherePoint ψ θ := by
  refine ⟨sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2,pi_pos]),?_⟩
  obtain ⟨a,b,c⟩ := p222_l53 ψ θ
  funext i; fin_cases i <;> simp [a,b,c,SpherePoint,p222_l33] <;> ring
abbrev OutwardSphericalOrientation := p222_l38

def p222_l42 (P Q T : R 3 → ℂ) (x : R 3) : A 3 :=
  P x • (dx 0 * dx 1) + Q x • (dx 0 * dx 2) + T x • (dx 1 * dx 2)
abbrev IncreasingSurfaceForm := p222_l42

def areaTerm (F : R 3 → ℂ) (J : ℝ → ℝ → ℝ) :=
  ∫ θ in -π..π, ∫ ψ in (0:ℝ)..π/2, F (SpherePoint ψ θ) * (J ψ θ : ℂ)

def p222_l44 (P Q T : R 3 → ℂ) :=
  areaTerm P (jac 0 1) + areaTerm Q (jac 0 2) + areaTerm T (jac 1 2)
abbrev HemisphereIntegral := p222_l44

theorem example_C_5 (P Q T : R 3 → ℂ) :
    HemisphereIntegral P Q T =
      areaTerm P (fun ψ _ => cos ψ * sin ψ) +
      areaTerm Q (fun ψ θ => -sin θ * sin ψ ^ 2) +
      areaTerm T (fun ψ θ => cos θ * sin ψ ^ 2) := by
  have a := funext fun ψ => funext fun θ => (p222_l53 ψ θ).1
  have b := funext fun ψ => funext fun θ => (p222_l53 ψ θ).2.1
  have c := funext fun ψ => funext fun θ => (p222_l53 ψ θ).2.2
  rw [HemisphereIntegral,p222_l44,a,b,c]
abbrev CorrectedHemisphereFormula := example_C_5

theorem p222_l62_counterexample :
    (∫ θ in -π..π, ∫ ψ in (0:ℝ)..π/2, sin ψ * cos ψ) = π ∧
    (∫ ψ in -π..π, ∫ _θ in (0:ℝ)..π/2, sin ψ * cos ψ) = 0 ∧ π ≠ 0 := by
  refine ⟨?_,?_,pi_pos.ne'⟩
  · simp [integral_sin_mul_cos₁,intervalIntegral.integral_const]; ring
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [intervalIntegral.integral_const_mul,integral_sin_mul_cos₁,sin_neg,sin_pi]
  ring
abbrev ReversedLimitsFail := p222_l62_counterexample

theorem p222_l128 (θ : ℝ) :
    SpherePoint (π/2) θ = ![CirclePoint θ 0,CirclePoint θ 1,0] ∧
    deriv (fun t => SpherePoint t θ 2) (π/2) = -1 := by
  simp [SpherePoint,p222_l33,CirclePoint,p221_l70,deriv_cos']
abbrev InducedEquatorialDirection := p222_l128

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
