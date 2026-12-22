import Vasudeva.MetricSpaces.Chapter03.Picard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Filter Topology Real Set

def expPartial (n : ℕ) (x : ℝ) := (∑ k ∈ Finset.range (n+2), x^k/k.factorial) - x - 1

lemma expPartialStep (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, t + expPartial n t) = expPartial (n+1) x := by
  have regular (k : ℕ) : Continuous (fun t : ℝ => t^k/(k.factorial:ℝ)) := by fun_prop
  have term (k : ℕ) : (∫ t in (0:ℝ)..x, t^k/(k.factorial:ℝ)) =
      x^(k+1)/((k+1).factorial:ℝ) := by
    rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [div_div]
  have rewriteStep : (fun t : ℝ => t + expPartial n t) =
      (fun t : ℝ => (∑ k ∈ Finset.range (n+2), t^k/k.factorial) - 1) := by
    funext t; unfold expPartial; ring
  have splitConstant : (∑ k ∈ Finset.range (n+2+1), x^k/(k.factorial:ℝ)) =
      (∑ k ∈ Finset.range (n+2), x^(k+1)/((k+1).factorial:ℝ)) + 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [rewriteStep]
  rw [intervalIntegral.integral_sub
    ((continuous_finsetSum _ (fun k _ => regular k)).intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℝ)) MeasureTheory.volume 0 x),
    intervalIntegral.integral_finsetSum (fun k _ => (regular k).intervalIntegrable _ _),
    intervalIntegral.integral_const, expPartial, show n+1+2 = n+2+1 by omega, splitConstant]
  simp only [term, sub_zero, smul_eq_mul, mul_one]
  ring

-- 148:35-149:43 Successive integrations produce the exponential tail after degree one.
theorem example_3_7_14_iteration (x : ℝ) :
    let T := ODE.picard (fun t y : ℝ => t+y) 0 0
    (∀ n, T^[n] (fun _ => 0) x = expPartial n x) ∧
    Tendsto (fun n => T^[n] (fun _ => 0) x) atTop (𝓝 (exp x - x - 1)) := by
  intro T
  have identity (n : ℕ) : T^[n] (fun _ => 0) = expPartial n := by
    induction n with
    | zero =>
      funext t
      simp [expPartial, Finset.sum_range_succ]
    | succ n previous =>
      rw [Function.iterate_succ_apply', previous]
      funext t
      simp only [T, ODE.picard_apply, zero_add, expPartialStep]
  refine ⟨fun n => congrFun (identity n) x, ?_⟩
  simp only [identity, expPartial, Real.exp_eq_exp_ℝ]
  exact (((NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).sub_const x).sub_const 1
abbrev PicardExponentialPolynomials := example_3_7_14_iteration

-- 149:43-51 The limiting expression is the unique solution on the entire real line.
theorem example_3_7_14 :
    let answer := fun t => exp t - t - 1
    answer 0 = 0 ∧ (∀ t, HasDerivAt answer (t+answer t) t) ∧
      ∀ u : ℝ → ℝ, u 0 = 0 → (∀ t, HasDerivAt u (t+u t) t) → u = answer := by
  intro answer
  refine ⟨by simp [answer], fun t => ?_, ?_⟩
  · apply (((hasDerivAt_exp t).sub (hasDerivAt_id' t)).sub_const 1).congr_deriv
    unfold answer; ring
  intro u initial derivative
  let invariant := fun t : ℝ => (u t+t+1)*exp (-t)
  have zero (t : ℝ) : HasDerivAt invariant 0 t := by
    have product := (((derivative t).add (hasDerivAt_id' t)).add_const 1).mul
      ((hasDerivAt_id' t).neg.exp)
    apply product.congr_deriv
    change (t + u t + 1) * exp (-t) + (u t + t + 1) * (exp (-t) * -1) = 0
    ring
  funext t
  have same := is_const_of_deriv_eq_zero (fun x => (zero x).differentiableAt)
    (fun x => (zero x).deriv) t 0
  simp [invariant, initial, Real.exp_neg] at same
  have identity := (div_eq_iff (Real.exp_pos t).ne').mp
    (show (u t+t+1) / exp t = 1 by simpa [div_eq_mul_inv] using same)
  unfold answer
  linarith
abbrev GlobalExponentialIVP := example_3_7_14

-- 149:45-47 The vertical Lipschitz constant is one on any strip.
theorem p149_l45 (I : Set ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => p.1+p.2) (I ×ˢ Set.univ) ∧
    verticalBound I Set.univ (fun t y => t+y) 1 :=
  ⟨(continuous_fst.add continuous_snd).continuousOn, fun _ _ _ _ _ _ => by simp⟩
abbrev LinearFieldBound := p149_l45

end Vasudeva.MetricSpaces.Chapter03
