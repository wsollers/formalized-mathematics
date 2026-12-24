import Tao.Analysis2.Chapter03.UniformMetric
import Tao.Analysis2.Chapter02.Polynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! §3.8. Finite power expansions on intervals and their degree (PDF 72). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Polynomial

variable {I : Set ℝ} {f : ℝ → ℝ} {n m : ℕ} {a b : ℝ}

def expansion (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (n+1), c j * x^j

def definition_3_8_1 (I : Set ℝ) (f : ℝ → ℝ) := ∃ n c, EqOn f (expansion n c) I
abbrev PolynomialOn := definition_3_8_1

def definition_3_8_1_degree (I : Set ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∃ c, c n ≠ 0 ∧ EqOn f (expansion n c) I
abbrev HasDegreeOn := definition_3_8_1_degree

def polynomialOf (n : ℕ) (c : ℕ → ℝ) := ∑ j ∈ Finset.range (n+1), C (c j) * X^j

theorem polynomialOfEval (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (polynomialOf n c).eval x = expansion n c x := by
  simp [polynomialOf,eval_finsetSum,expansion]

theorem polynomialBridge : PolynomialOn I f ↔ ∃ p : ℝ[X], EqOn f (fun x => p.eval x) I := by
  constructor
  · rintro ⟨k,c,h⟩
    exact ⟨polynomialOf k c,fun x hx => (h hx).trans (polynomialOfEval k c x).symm⟩
  · rintro ⟨p,h⟩
    exact ⟨p.natDegree,p.coeff,fun x hx => (h hx).trans (eval_eq_sum_range x)⟩

theorem polynomialOfDegree {c : ℕ → ℝ} (h : c n ≠ 0) : (polynomialOf n c).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (natDegree_mul_le).trans (by simpa)
  · simpa [polynomialOf,finsetSum_coeff,coeff_C_mul_X_pow] using h

theorem p072_l16 (hab : a < b) (hn : HasDegreeOn (Icc a b) f n) (hm : HasDegreeOn (Icc a b) f m) :
    n = m := by
  obtain ⟨c,hc,hn⟩ := hn
  obtain ⟨d,hd,hm⟩ := hm
  have he : polynomialOf n c = polynomialOf m d := by
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite hab).mono
    intro x hx
    exact (polynomialOfEval n c x).trans
      ((hn hx).symm.trans ((hm hx).trans (polynomialOfEval m d x).symm))
  exact (polynomialOfDegree hc).symm.trans ((congrArg natDegree he).trans (polynomialOfDegree hd))

abbrev UniqueDegreeOnProperInterval := @p072_l16

theorem p072_l16_singleton :
    HasDegreeOn (Icc 0 0) (fun _ => 1) 0 ∧ HasDegreeOn (Icc 0 0) (fun _ => 1) 1 := by
  constructor
  · exact ⟨fun _ => 1,one_ne_zero,fun x _ => by simp [expansion]⟩
  · refine ⟨fun _ => 1,one_ne_zero,fun x hx => ?_⟩
    have he : x = 0 := le_antisymm hx.2 hx.1
    simp [expansion,Finset.sum_range_succ,he]

abbrev DegreeAmbiguousOnSingleton := p072_l16_singleton

theorem example_3_8_2 :
    HasDegreeOn (Icc 1 2) (fun x => 3*x^4 + 2*x^3 - 4*x + 5) 4 := by
  let c (j : ℕ) : ℝ := if j = 0 then 5 else if j = 1 then -4 else if j = 3 then 2 else if j = 4 then 3 else 0
  refine ⟨c,by norm_num [c],fun x _ => ?_⟩
  norm_num [expansion,Finset.sum_range_succ,c]
  ring

abbrev QuarticDegreeFour := example_3_8_2

theorem p072_l08 (h : PolynomialOn I f) : DifferentiableOn ℝ f I := by
  obtain ⟨p,hp⟩ := polynomialBridge.mp h
  exact p.differentiableOn.congr hp

abbrev DifferentiableIntervalPolynomial := @p072_l08

open Chapter01 Chapter02 in
theorem p072_l24 (h : PolynomialOn I f) : ContinuousOn f I := by
  obtain ⟨n,c,hc⟩ := h
  have monomial (j : ℕ) : ContinuousIn RealDistance RealDistance (fun x => c j * x^j) := by
    have power : ContinuousIn RealDistance RealDistance (fun x => x^j) :=
      continuousBridge.mpr (continuous_id.pow j)
    exact (corollary_2_2_3_b example_1_1_4 power power (c j)).2.2.2.2.2.1
  have polynomial : Continuous (expansion n c) := continuousBridge.mp
    (sumContinuous example_1_1_4 (Finset.range (n+1)) (fun j x => c j * x^j) monomial)
  exact polynomial.continuousOn.congr hc

abbrev ContinuousIntervalPolynomial := @p072_l24

end

end Tao.Analysis2.Chapter03
