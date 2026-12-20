import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis2.Chapter08 Function

abbrev remark_B_3_18 := p054_l45
abbrev RealPolynomialInverseQuestion := remark_B_3_18

variable {n : ℕ}

def polynomialCoordinates (F : (Fin n → ℂ) → Fin n → ℂ) :=
  ∀ i, ∃ (m : ℕ) (a : Fin m → ℂ) (k : Fin m → Fin n → ℕ),
    ∀ z, F z i = ∑ r, a r * ∏ j, (z j)^(k r j)

def p292_l14 (n : ℕ) : Prop :=
  ∀ F : (Fin n → ℂ) → Fin n → ℂ, polynomialCoordinates F →
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z, (fderiv ℂ F z).det = c) →
    ∃ G, polynomialCoordinates G ∧ LeftInverse G F ∧ RightInverse G F
abbrev ComplexPolynomialInverseQuestion := p292_l14

abbrev p292_l16 := @p054_l48
abbrev RealPolynomialInverseGerm := @p292_l16

theorem p292_l17 (F : (Fin n → ℂ) → Fin n → ℂ) (h : polynomialCoordinates F)
    (p : Fin n → ℂ) (d : (fderiv ℂ F p).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      (e : (Fin n → ℂ) → Fin n → ℂ) = F ∧ p ∈ e.source ∧
      ContDiffAt ℂ 1 e.symm (F p) := by
  have c : ContDiff ℂ 1 F := by
    apply contDiff_pi.mpr
    intro i
    obtain ⟨m,a,k,r⟩ := h i
    simp_rw [r]
    exact ContDiff.sum fun u _ => contDiff_const.mul (contDiff_prod fun j _ =>
      (contDiff_apply ℂ ℂ j).pow _)
  have u : IsUnit (fderiv ℂ F p).toLinearMap.det := isUnit_iff_ne_zero.mpr d
  let A := (LinearMap.equivOfIsUnitDet u).toContinuousLinearEquiv
  have a : A.toContinuousLinearMap = fderiv ℂ F p := by
    ext x : 1
    exact LinearMap.equivOfIsUnitDet_apply u x
  have k : HasFDerivAt F A.toContinuousLinearMap p := by
    rw [a]; exact (c.differentiable one_ne_zero p).hasFDerivAt
  have t := c.contDiffAt (x := p)
  exact ⟨t.toOpenPartialHomeomorph F k one_ne_zero,rfl,
    t.mem_toOpenPartialHomeomorph_source k one_ne_zero,t.to_localInverse k one_ne_zero⟩
abbrev ComplexPolynomialInverseGerm := @p292_l17

open Polynomial in
theorem p292_l18 {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (P : K[X]) {c : K} (hc : c ≠ 0) (d : ∀ x, HasDerivAt (fun t => P.eval t) c x) :
    ∃ Q : K[X], LeftInverse (fun y => Q.eval y) (fun x => P.eval x) ∧
      RightInverse (fun y => Q.eval y) (fun x => P.eval x) := by
  have D : P.derivative = C c := by
    apply Polynomial.funext
    intro x
    rw [eval_C]
    exact (P.hasDerivAt x).unique (d x)
  let b := (P-C c*X).coeff 0
  have e : P-C c*X = C b := eq_C_of_derivative_eq_zero (by simp [D])
  have affine (x : K) : P.eval x = b+c*x := by
    have u := congrArg (fun R : K[X] => R.eval x) e
    simp only [eval_sub,eval_mul,eval_X,eval_C] at u
    exact sub_eq_iff_eq_add.mp u
  refine ⟨C c⁻¹ * (X-C b),fun x => ?_,fun x => ?_⟩
  · simp only [eval_mul,eval_C,eval_sub,eval_X,affine,add_sub_cancel_left]
    field_simp
  · dsimp only; rw [affine]
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    field_simp
    <;> ring
abbrev ConstantNonzeroSlopeGivesAffineInverse := @p292_l18

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
