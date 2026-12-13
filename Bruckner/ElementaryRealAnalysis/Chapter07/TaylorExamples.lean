import Bruckner.ElementaryRealAnalysis.Chapter07.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.NormNum

/-! §7.12, Example 7.44 and Exercises 1–5 (PDF 491–493). -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter TaylorAux
open scoped Topology
variable {x a : ℝ}

theorem p491_l16 :
    iteratedDeriv 1 Real.sin = Real.cos ∧ iteratedDeriv 2 Real.sin = -Real.sin ∧
    iteratedDeriv 3 Real.sin = -Real.cos ∧ iteratedDeriv 4 Real.sin = Real.sin := by
  have h₁ : iteratedDeriv 1 Real.sin = Real.cos := by simp
  have h₂ : iteratedDeriv 2 Real.sin = -Real.sin := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, h₁]
    funext t
    rw [Real.deriv_cos, Pi.neg_apply]
  have h₃ : iteratedDeriv 3 Real.sin = -Real.cos := by
    rw [show 3 = 2 + 1 from rfl, iteratedDeriv_succ, h₂]
    funext t
    rw [deriv.neg, Real.deriv_sin, Pi.neg_apply]
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [show 4 = 3 + 1 from rfl, iteratedDeriv_succ, h₃]
  funext t
  rw [deriv.neg, Real.deriv_cos, neg_neg]

abbrev FourSineDerivatives := p491_l16

theorem p492_l04 (n : ℕ) (x : ℝ) :
    |TaylorRemainder Real.sin n 0 x| ≤ |x ^ (n + 1)| / ((n + 1).factorial : ℝ) := by
  simpa only [sub_zero, one_mul, abs_pow] using
    p491_l10 (n := n) (f := Real.sin) isOpen_univ ordConnected_univ
      (ofSmooth Real.contDiff_sin) (mem_univ 0) (mem_univ x)
      (fun z _ => Real.abs_iteratedDeriv_sin_le_one (n + 1) z)

abbrev SineTaylorErrorAllOrders := p492_l04

theorem example_7_44 (hx : x ∈ Icc (-a) a) :
    TaylorPolynomial Real.sin 3 0 x = x - x ^ 3 / 6 ∧
    (∃ z ∈ Icc (-a) a, TaylorRemainder Real.sin 3 0 x = Real.sin z / 24 * x ^ 4) ∧
    |TaylorRemainder Real.sin 3 0 x| ≤ a ^ 4 / 24 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := p491_l16
  have ha := (abs_nonneg x).trans (abs_le.mpr hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [p489_l19, Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2,
      Finset.sum_range_succ _ 1, Finset.sum_range_one, h₃, h₂, h₁]
    norm_num [Nat.factorial] <;> ring
  · obtain ⟨z, hz, he⟩ := theorem_7_43 (n := 3) (f := Real.sin) isOpen_univ
      ordConnected_univ (ofSmooth Real.contDiff_sin) (mem_univ 0) (mem_univ x)
    refine ⟨z, uIcc_subset_Icc ⟨neg_nonpos.mpr ha, ha⟩ hx (location hz), ?_⟩
    rw [show 3 + 1 = 4 from rfl, h₄] at he
    norm_num [Nat.factorial] at he
    exact he
  · have hb := p492_l04 3 x
    rw [abs_pow] at hb
    norm_num [Nat.factorial] at hb
    exact hb.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x)
      (abs_le.mpr hx) 4) (by norm_num))

abbrev CubicSineApproximation := @example_7_44

theorem p491_l31 (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (-a) a, |TaylorRemainder Real.sin n 0 x| < ε := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop a).eventually
    (gt_mem_nhds hε)
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨m, fun n hn t ht => ?_⟩
  have hb := p492_l04 n t
  rw [abs_pow] at hb
  exact lt_of_le_of_lt (hb.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) _) (by positivity)))
    (hm (n + 1) (by omega))

abbrev UniformSineTaylorAccuracy := @p491_l31

theorem exercise_7_12_1 (n : ℕ) (x : ℝ) :
    TaylorPolynomial Real.exp n 0 x =
      ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
  rw [p489_l19]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, sub_zero]
  ring

abbrev ExponentialMaclaurinPolynomial := exercise_7_12_1

theorem exercise_7_12_1_estimate (hx : x ∈ Icc (0 : ℝ) 2) :
    |TaylorRemainder Real.exp 11 0 x| ≤ 1 / 10000 := by
  have h₂ : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le).trans
      (by norm_num)
  have hb (z : ℝ) (hz : z ∈ uIcc 0 x) : |iteratedDeriv (11 + 1) Real.exp z| ≤ 9 := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos _)]
    rw [uIcc_of_le hx.1] at hz
    exact (Real.exp_le_exp.mpr (hz.2.trans hx.2)).trans h₂
  have h := p491_l10 (n := 11) (f := Real.exp) isOpen_univ ordConnected_univ
    (ofSmooth Real.contDiff_exp) (mem_univ 0) (mem_univ x) hb
  rw [sub_zero, abs_of_nonneg hx.1] at h
  refine h.trans (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (by norm_num))
    (by positivity)) ?_)
  norm_num [Nat.factorial]

abbrev DegreeElevenExponentialAccuracy := @exercise_7_12_1_estimate

private theorem iteratedEval (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) =
      fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

theorem exercise_7_12_2 (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree ≤ n) (x : ℝ) :
    TaylorPolynomial (fun y => p.eval y) n 0 x = p.eval x := by
  have hj : Jet (fun y => p.eval y) n univ := by
    intro k _ t _
    rw [iteratedDeriv_succ, iteratedEval]
    exact (Polynomial.differentiableAt _).hasDerivAt
  obtain ⟨z, _, he⟩ := theorem_7_43 isOpen_univ ordConnected_univ hj (mem_univ 0) (mem_univ x)
  unfold TaylorRemainder p490_l29 at he
  rw [iteratedEval, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hn)] at he
  dsimp only at he
  rw [Polynomial.eval_zero, zero_div, zero_mul] at he
  exact (sub_eq_zero.mp he).symm

abbrev PolynomialIsItsOwnMaclaurinPolynomial := @exercise_7_12_2

theorem exercise_7_12_3_power (x : ℝ) :
    TaylorPolynomial (fun y => y ^ 5) 5 1 x =
      1 + 5 * (x - 1) + 10 * (x - 1) ^ 2 + 10 * (x - 1) ^ 3 +
        5 * (x - 1) ^ 4 + (x - 1) ^ 5 ∧
    TaylorPolynomial (fun y => y ^ 5) 5 1 x = x ^ 5 := by
  rw [p489_l19]
  simp_rw [iteratedDeriv_pow]
  constructor <;>
    norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.factorial] <;> ring

abbrev FifthPowerCenteredAtOne := exercise_7_12_3_power

private theorem invJetFormula (k : ℕ) (y : ℝ) :
    iteratedDeriv k Inv.inv y =
      (-1 : ℝ) ^ k * k.factorial / y ^ (k + 1) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv, show (-1 - (k : ℤ)) = -↑(k + 1 : ℕ) by omega,
    zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem logJetFormula (k : ℕ) (y : ℝ) :
    iteratedDeriv (k + 1) Real.log y =
      (-1 : ℝ) ^ k * k.factorial / y ^ (k + 1) := by
  rw [iteratedDeriv_succ', Real.deriv_log', invJetFormula]

private theorem logAtOne (n : ℕ) (x : ℝ) :
    TaylorPolynomial Real.log n 1 x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (x - 1) ^ (k + 1) / (k + 1 : ℝ) := by
  rw [p489_l19, Finset.sum_range_succ', iteratedDeriv_zero, Real.log_one, zero_div,
    zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [logJetFormula, one_pow, div_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp <;> ring

theorem exercise_7_12_3_log (x : ℝ) :
    TaylorPolynomial Real.log 5 1 x = (x - 1) - (x - 1) ^ 2 / 2 +
      (x - 1) ^ 3 / 3 - (x - 1) ^ 4 / 4 + (x - 1) ^ 5 / 5 := by
  rw [logAtOne]
  norm_num [Finset.sum_range_succ] <;> ring

abbrev FifthLogPolynomialCenteredAtOne := exercise_7_12_3_log

private theorem shiftedInv (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => 1 / (t + 2)) =
      fun t => (-1 : ℝ) ^ k * k.factorial / (t + 2) ^ (k + 1) := by
  simp only [one_div]
  rw [iteratedDeriv_comp_add_const k Inv.inv (2 : ℝ)]
  exact funext fun t => invJetFormula k (t + 2)

/-- The expansion is on the component containing the center. The label `R₃`
in the question denotes the cubic error after truncating at order two. -/
theorem exercise_7_12_4_corrected (hx : -2 < x) :
    TaylorPolynomial (fun t => 1 / (t + 2)) 2 (-1) x = 1 - (x + 1) + (x + 1) ^ 2 ∧
    ∃ z, (z ∈ uIoo (-1) x ∨ (-1 = x ∧ z = -1)) ∧
      1 / (x + 2) = 1 - (x + 1) + (x + 1) ^ 2 + (-(x + 1) ^ 3 / (2 + z) ^ 4) := by
  have hp : TaylorPolynomial (fun t => 1 / (t + 2)) 2 (-1) x =
      1 - (x + 1) + (x + 1) ^ 2 := by
    rw [p489_l19]
    simp_rw [shiftedInv]
    norm_num [Finset.sum_range_succ, Nat.factorial] <;> ring
  have hj : Jet (fun t => 1 / (t + 2)) 2 (Ioi (-2)) := by
    intro k _ t ht
    have h : t + 2 ≠ 0 := ne_of_gt (by linarith [show -2 < t from ht])
    rw [iteratedDeriv_succ, shiftedInv]
    exact (DifferentiableAt.div (differentiableAt_const _)
      (((differentiableAt_fun_id (𝕜 := ℝ)).add_const (2 : ℝ)).pow _)
      (pow_ne_zero (k + 1) h)).hasDerivAt
  obtain ⟨z, hz, he⟩ := theorem_7_43 isOpen_Ioi ordConnected_Ioi hj
    (show (-1 : ℝ) ∈ Ioi (-2) by norm_num) hx
  refine ⟨hp, z, hz, ?_⟩
  unfold TaylorRemainder p490_l29 at he
  rw [hp, shiftedInv] at he
  rw [add_comm 2 z, ← sub_eq_iff_eq_add', he]
  norm_num [Nat.factorial] <;> ring

abbrev QuadraticReciprocalWithCubicRemainder := @exercise_7_12_4_corrected

theorem exercise_7_12_4_obstruction :
    ¬ ∃ z ∈ uIoo (-1 : ℝ) (-3), 1 / (-3 + 2 : ℝ) =
      1 - (-3 + 1) + (-3 + 1) ^ 2 + (-(-3 + 1) ^ 3 / (2 + z) ^ 4) := by
  rintro ⟨z, _, he⟩
  have h : 0 ≤ (8 : ℝ) / (2 + z) ^ 4 := by positivity
  norm_num at he
  linarith

abbrev ReciprocalExpansionCannotCrossPole := exercise_7_12_4_obstruction

theorem exercise_7_12_5_polynomial (n : ℕ) (x : ℝ) :
    TaylorPolynomial (fun t => Real.log (1 + t)) n 0 x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℝ) := by
  have he : TaylorPolynomial (fun t => Real.log (1 + t)) n 0 x =
      TaylorPolynomial Real.log n 1 (1 + x) := by
    rw [p489_l19, p489_l19]
    simp only [iteratedDeriv_comp_const_add, add_zero, sub_zero, add_sub_cancel_left]
  rw [he, logAtOne, add_sub_cancel_left]

abbrev LogOnePlusMaclaurinPolynomial := exercise_7_12_5_polynomial

theorem exercise_7_12_5 (n : ℕ) (hx : -1 < x) :
    ∃ z, (z ∈ uIoo 0 x ∨ (0 = x ∧ z = 0)) ∧
      Real.log (1 + x) =
        (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℝ)) +
          (-1 : ℝ) ^ n / (n + 1 : ℝ) * (x / (1 + z)) ^ (n + 1) := by
  have hj : Jet (fun t => Real.log (1 + t)) n (Ioi (-1)) := by
    intro k _ t ht
    have h : 1 + t ≠ 0 := ne_of_gt (by linarith [show -1 < t from ht])
    rw [iteratedDeriv_succ, iteratedDeriv_comp_const_add]
    apply DifferentiableAt.hasDerivAt
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact (differentiableAt_fun_id.const_add (1 : ℝ)).log h
    | succ k =>
      simp_rw [logJetFormula]
      exact DifferentiableAt.div (differentiableAt_const _)
        ((differentiableAt_fun_id.const_add (1 : ℝ)).pow _) (pow_ne_zero (k + 1) h)
  obtain ⟨z, hz, he⟩ := theorem_7_43 isOpen_Ioi ordConnected_Ioi hj
    (show (0 : ℝ) ∈ Ioi (-1) by norm_num) hx
  refine ⟨z, hz, ?_⟩
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz' : 1 + z ≠ 0 := by
    have h : z ∈ Ioi (-1 : ℝ) := ordConnected_Ioi.uIcc_subset
      (show (0 : ℝ) ∈ Ioi (-1) by norm_num) (show x ∈ Ioi (-1) from hx) (location hz)
    exact ne_of_gt (by linarith [show -1 < z from h])
  unfold TaylorRemainder p490_l29 at he
  rw [exercise_7_12_5_polynomial, iteratedDeriv_comp_const_add] at he
  dsimp only at he
  rw [logJetFormula, sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at he
  rw [← sub_eq_iff_eq_add', he, div_pow]
  field_simp <;> ring

abbrev LogOnePlusWithLagrangeRemainder := @exercise_7_12_5

theorem exercise_7_12_5_estimate (n : ℕ) (hx : x ∈ Icc (0 : ℝ) (1 / 10)) :
    |TaylorRemainder (fun t => Real.log (1 + t)) n 0 x| ≤
      (1 / 10 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
  obtain ⟨z, hz, he⟩ := exercise_7_12_5 n (by linarith [hx.1] : -1 < x)
  have h := location hz
  rw [uIcc_of_le hx.1] at h
  have hz₀ := h.1
  have hq : x / (1 + z) ≤ 1 / 10 := (div_le_self hx.1 (by linarith)).trans hx.2
  have hq₀ : 0 ≤ x / (1 + z) := div_nonneg hx.1 (by linarith)
  unfold TaylorRemainder p490_l29
  rw [exercise_7_12_5_polynomial]
  dsimp only
  rw [he, add_sub_cancel_left, abs_mul, abs_div, abs_pow,
    abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
    abs_pow, abs_of_nonneg hq₀, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hq₀ hq _) (by positivity)

abbrev UniformLogOnePlusErrorOnTenth := @exercise_7_12_5_estimate

end Bruckner.ElementaryRealAnalysis.Chapter07
