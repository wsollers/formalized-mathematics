import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Complex
open scoped Topology

-- Sequence entry 0 represents the book's first entry. Ordinary convergence
-- uses initial segments, not the filter over all finite subsets.
def p214_l41 (a : ℕ → ℂ) :=
  ∃ w : ℂ, Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + a k)) atTop (𝓝 w)
abbrev ProductConverges := p214_l41

def p214_l44 (a : ℕ → ℂ) :=
  ∃ r : ℝ, Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + ‖a k‖)) atTop (𝓝 r)
abbrev AbsoluteProduct := p214_l44

theorem p214_l46 (a : ℕ → ℂ) : AbsoluteProduct a ↔ Summable (fun k => ‖a k‖) := by
  constructor
  · rintro ⟨r,t⟩
    have le (n : ℕ) : 1 + ∑ k ∈ Finset.range n, ‖a k‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a k‖) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.prod_range_succ]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
        have m : 0 ≤ (∑ k ∈ Finset.range n, ‖a k‖) * ‖a n‖ := by positivity
        linarith
    obtain ⟨M,b⟩ := t.bddAbove_range
    exact summable_of_sum_range_le (fun _ => norm_nonneg _) fun n =>
      (le_add_of_nonneg_left zero_le_one).trans ((le n).trans (b (mem_range_self n)))
  intro t
  exact ⟨_,(Real.multipliable_one_add_of_summable t).hasProd.tendsto_prod_nat⟩
abbrev AbsoluteProductCriterion := p214_l46

theorem p214_l46_converges {a : ℕ → ℂ} (h : AbsoluteProduct a) : ProductConverges a :=
  ⟨_,(multipliable_one_add_of_summable ((p214_l46 _).mp h)).hasProd.tendsto_prod_nat⟩
abbrev AbsoluteImpliesProductConvergence := @p214_l46_converges

def p215_l02 (m : ℕ) (z : ℂ) :=
  (1-z) * exp (∑ j ∈ Finset.range m, z^(j+1) / ((j+1:ℕ):ℂ))
abbrev PrimaryFactor := p215_l02

theorem p215_l03 (z : ℂ) : PrimaryFactor 0 z = 1-z := by simp [PrimaryFactor,p215_l02]
abbrev PrimaryFactorZero := p215_l03

theorem p215_l11 (m : ℕ) {a : ℂ} (h : a ≠ 0) :
    Differentiable ℂ (fun z => PrimaryFactor m (z/a)) ∧
    analyticOrderAt (fun z => PrimaryFactor m (z/a)) a = 1 := by
  let g (z : ℂ) := exp (∑ j ∈ Finset.range m, (z/a)^(j+1) / ((j+1:ℕ):ℂ))
  have d : Differentiable ℂ g := by unfold g; fun_prop
  have l : Differentiable ℂ (fun z => PrimaryFactor m (z/a)) :=
    (differentiable_const _ |>.sub (differentiable_id.div_const a)).mul d
  refine ⟨l,(l.analyticAt a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [PrimaryFactor,p215_l02,div_self h]) ?_⟩
  have t := ((((hasDerivAt_id' a).div_const a).const_sub 1).mul (d a).hasDerivAt).deriv
  change deriv (fun z => (1-z/a)*g z) a ≠ 0
  erw [t]
  simp [div_self h,h,g,exp_ne_zero]
abbrev SimplePrimaryZero := @p215_l11

theorem p215_l30 (a : ℕ → ℂ) (t : Tendsto (fun k => ‖a k‖) atTop atTop) :
    ∃ p : ℕ → ℕ, ∀ r : ℝ, 0 < r → Summable (fun k => ‖(r:ℂ) / a k‖^(1 + p k)) := by
  refine ⟨id,fun r h => ?_⟩
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [t.eventually (eventually_gt_atTop (2*r))] with k hk
  have b : ‖(r:ℂ)/a k‖ ≤ 1/2 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_iff₀ (by linarith : 0 < ‖a k‖)]
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp))
abbrev ChooseConvergenceExponents := p215_l30

structure PoleData where
  order : ℕ
  positive : 0 < order
  coeff : ℕ → ℂ
  leading : coeff order ≠ 0

def p215_l52 (a : ℂ) (p : PoleData) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 p.order, p.coeff n / (z-a)^n
abbrev PrescribedPrincipalPart := p215_l52

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
