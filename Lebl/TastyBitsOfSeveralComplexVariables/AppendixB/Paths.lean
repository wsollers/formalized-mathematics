import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Estimates
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Complex Metric MeasureTheory
open scoped Topology Real ComplexConjugate Interval

abbrev p204_l07 := @Chapter00.p007_l33
abbrev ComplexDifferenceQuotient := @p204_l07

theorem p204_l14 (P Q : Polynomial ℂ) {U : Set ℂ} (h : ∀ z ∈ U, Q.eval z ≠ 0) :
    Differentiable ℂ P.eval ∧ DifferentiableOn ℂ (fun z => P.eval z / Q.eval z) U :=
  ⟨Chapter00.p006_l51 P, (Chapter00.p006_l51 P).differentiableOn.div
    (Chapter00.p006_l51 Q).differentiableOn h⟩
abbrev PolynomialAndRationalExamples := @p204_l14

theorem p204_l16 :
    (∀ z, HasDerivAt exp (exp z) z) ∧ exp 0 = 1 ∧
    (∀ z : ℂ, exp z = (Real.exp z.re : ℂ) * (Real.cos z.im + I * Real.sin z.im)) ∧
    ∀ f : ℂ → ℂ, (∀ z, HasDerivAt f (f z) z) → f 0 = 1 → f = exp := by
  refine ⟨hasDerivAt_exp, exp_zero, fun z => ?_, fun f h e => ?_⟩
  · rw [exp_eq_exp_re_mul_sin_add_cos, ofReal_exp, ofReal_cos, ofReal_sin, mul_comm I]
  have d (z : ℂ) : HasDerivAt (fun w => f w / exp w) 0 z := by
    simpa using! (h z).div (hasDerivAt_exp z) (exp_ne_zero z)
  have c := isOpen_univ.eqOn_of_deriv_eq (𝕜 := ℂ) isPreconnected_univ
    (show DifferentiableOn ℂ (fun w => f w / exp w) univ from
      fun z _ => (d z).differentiableAt.differentiableWithinAt)
    (g := fun _ => (1 : ℂ)) (differentiableOn_const _)
    (fun z _ => by simp [(d z).deriv]) (mem_univ 0) (by simp [e])
  exact funext fun z => (div_eq_one_iff_eq (exp_ne_zero z)).mp (c (mem_univ z))
abbrev NormalizedExponential := p204_l16

-- The velocity on a closed piece records the two endpoint traces. Different
-- pieces need not assign the same velocity to their common endpoint.
inductive Pieces (γ : ℝ → ℂ) : ℝ → ℝ → Prop
  | arc {a b} (ab : a < b) (v : ℝ → ℂ) (cv : ContinuousOn v (Icc a b))
      (nz : ∀ t ∈ Icc a b, v t ≠ 0) (d : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
      Pieces γ a b
  | cut {a c b} (ac : a < c) (cb : c < b) (l : Pieces γ a c) (r : Pieces γ c b) :
      Pieces γ a b

structure p204_l20 where
  a : ℝ
  b : ℝ
  ab : a < b
  γ : ℝ → ℂ
  cont : ContinuousOn γ (Icc a b)
  pieces : Pieces γ a b
abbrev RegularPath := p204_l20

variable (P : RegularPath)

def p204_l23 := P.γ '' Icc P.a P.b
abbrev Trace := p204_l23

def p204_l26 (f : ℂ → ℂ) := ∫ t in P.a..P.b, f (P.γ t) * deriv P.γ t
abbrev LineIntegral := p204_l26

lemma Pieces.velocity {γ : ℝ → ℂ} {a b} (h : Pieces γ a b) :
    IntervalIntegrable (deriv γ) volume a b := by
  induction h with
  | arc ab v cv _ d =>
    apply (cv.intervalIntegrable_of_Icc ab.le).congr_uIoo
    rw [uIoo_of_le ab.le]
    exact fun t ht => (d t ht).deriv.symm
  | cut _ _ _ _ l r => exact l.trans r

theorem p204_l37 {f : ℂ → ℂ} (hf : ContinuousOn f (Trace P)) :
    IntervalIntegrable (fun t => f (P.γ t) * deriv P.γ t) volume P.a P.b := by
  apply P.pieces.velocity.continuousOn_mul
  rw [uIcc_of_le P.ab.le]
  exact hf.comp P.cont (mapsTo_image _ _)
abbrev IntegrablePathPullback := @p204_l37

def p204_l38 (f g : ℂ → ℂ) :=
  ∫ t in P.a..P.b, f (P.γ t) * deriv P.γ t + g (P.γ t) * conj (deriv P.γ t)
abbrev IntegrateComplexForm := p204_l38

theorem p204_l42 (f g : ℂ → ℂ) :
    p204_l38 P f g = ∫ t in P.a..P.b,
      (f (P.γ t) + g (P.γ t)) * (deriv P.γ t).re +
      I * (f (P.γ t) - g (P.γ t)) * (deriv P.γ t).im := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only; rw [Chapter00.p006_l23, Chapter00.p006_l17 (deriv P.γ t)]
  simp only [add_re, add_im, ofReal_re, ofReal_im, I_mul_re, I_mul_im, neg_zero, add_zero, zero_add]
  ring
abbrev RealCoordinatePullback := p204_l42

def p205_l02 := P.γ P.a = P.γ P.b
abbrev ClosedPath := p205_l02

def p205_l03 := InjOn P.γ (Ioc P.a P.b)
abbrev SimplePath := p205_l03

def p205_l04 (U : Set ℂ) :=
  IsOpen U ∧ ∀ z ∈ frontier U, z ∈ closure (closure U)ᶜ ∧
    ∃ (W : Set ℂ) (Q : RegularPath), IsOpen W ∧ z ∈ W ∧ InjOn Q.γ (Icc Q.a Q.b) ∧
      frontier U ∩ W = Q.γ '' Ioo Q.a Q.b
abbrev PiecewiseRegularBoundary := p205_l04

def p205_l10 (U : Set ℂ) :=
  ∀ t ∈ Ioo P.a P.b, DifferentiableAt ℝ P.γ t →
    ∀ᶠ s : ℝ in 𝓝[>] 0, P.γ t + s • (I * deriv P.γ t) ∈ U
abbrev InwardLeftNormal := p205_l10

abbrev period : ℂ := 2 * π * I
lemma period_ne : period ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

def p205_l28 (z : ℂ) := period⁻¹ * LineIntegral P (fun w => (w-z)⁻¹)
abbrev Winding := p205_l28

private lemma transport {γ : ℝ → ℂ} {a b} (h : Pieces γ a b)
    (c : ContinuousOn γ (Icc a b)) (z : ℂ) (nz : ∀ t ∈ Icc a b, γ t ≠ z) :
    exp (∫ t in a..b, (γ t - z)⁻¹ * deriv γ t) * (γ a-z) = γ b-z := by
  induction h with
  | @arc a b ab v cv _ d =>
    let F (t) := (γ t-z)⁻¹ * v t
    have cf : ContinuousOn F (Icc a b) :=
      ((c.sub continuousOn_const).inv₀ (fun t ht => sub_ne_zero.mpr (nz t ht))).mul cv
    have hi : IntervalIntegrable F volume a b := cf.intervalIntegrable_of_Icc ab.le
    let A (t) := ∫ s in a..t, F s
    have ca : ContinuousOn A (Icc a b) := by
      simpa only [uIcc_of_le ab.le] using
        intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    let H (t) := exp (-A t) * (γ t-z)
    have ch : ContinuousOn H (Icc a b) := ca.neg.cexp.mul (c.sub continuousOn_const)
    have dh (t) (ht : t ∈ Ioo a b) : HasDerivAt H 0 t := by
      have da : HasDerivAt A (F t) t := intervalIntegral.integral_hasDerivAt_right
        (cf.mono (Icc_subset_Icc_right ht.2.le) |>.intervalIntegrable_of_Icc ht.1.le)
        ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
        (cf.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have n := sub_ne_zero.mpr (nz t (Ioo_subset_Icc_self ht))
      apply (da.neg.cexp.mul ((d t ht).sub_const z)).congr_deriv
      simp only [F]; field_simp; ring
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab.le ch dh
      (intervalIntegrable_const (c := (0 : ℂ)))
    have e' : exp (-(A b)) * (γ b-z) = γ a-z := by
      simpa [H,A,sub_eq_zero] using e.symm
    rw [intervalIntegral.integral_congr_Ioo_of_le ab.le (g := F)
      (fun t ht => by simp only [F, (d t ht).deriv]), ← e', ← mul_assoc,
      ← exp_add]
    simp [A]
  | @cut a t b at' tb l r il ir =>
    have aux {x y : ℝ} (xy : x < y) (h : Pieces γ x y) (s : Icc x y ⊆ Icc a b) :
        IntervalIntegrable (fun t => (γ t-z)⁻¹ * deriv γ t) volume x y := by
      apply h.velocity.continuousOn_mul
      rw [uIcc_of_le xy.le]
      exact (((c.mono s).sub continuousOn_const).inv₀ fun t ht => sub_ne_zero.mpr (nz t (s ht)))
    have L : Icc a t ⊆ Icc a b := Icc_subset_Icc_right tb.le
    have R : Icc t b ⊆ Icc a b := Icc_subset_Icc_left at'.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (aux at' l L) (aux tb r R),
      exp_add, mul_comm (exp _), mul_assoc, il (c.mono L) (fun x hx => nz x (L hx))]
    exact ir (c.mono R) (fun x hx => nz x (R hx))

theorem p205_l37_integer (h : ClosedPath P) {z : ℂ} (hz : z ∉ Trace P) :
    ∃ k : ℤ, Winding P z = (k : ℂ) := by
  have n (t) (ht : t ∈ Icc P.a P.b) : P.γ t ≠ z := fun e => hz ⟨t,ht,e⟩
  have e := transport P.pieces P.cont z n
  rw [show P.γ P.b = P.γ P.a from h.symm] at e
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp
    (mul_right_cancel₀ (sub_ne_zero.mpr (n P.a (left_mem_Icc.mpr P.ab.le)))
      (e.trans (one_mul _).symm))
  refine ⟨k, ?_⟩
  change period⁻¹ * (∫ t in P.a..P.b, (P.γ t-z)⁻¹ * deriv P.γ t) = _
  rw [hk, show (k : ℂ) * (2 * π * I) = period * k from mul_comm _ _, inv_mul_cancel_left₀ period_ne]
abbrev IntegerIndex := @p205_l37_integer

structure p205_l38 where
  n : ℕ
  path : Fin n → RegularPath
  closed : ∀ j, ClosedPath (path j)
abbrev Cycle := p205_l38

def p205_l39 (Γ : Cycle) (z : ℂ) := ∑ j, Winding (Γ.path j) z
abbrev CycleIndex := p205_l39

def p205_l51 (z : ℂ) :=
  z ∉ Trace P ∧ Bornology.IsBounded (connectedComponentIn (Trace P)ᶜ z)
abbrev InBoundedComponent := p205_l51

def p205_l52 (z : ℂ) :=
  z ∉ Trace P ∧ ¬ Bornology.IsBounded (connectedComponentIn (Trace P)ᶜ z)
abbrev InUnboundedComponent := p205_l52

def p205_l54 := ClosedPath P ∧ SimplePath P ∧ ∀ z, InBoundedComponent P z → Winding P z = 1
abbrev PositiveJordanPath := p205_l54

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
