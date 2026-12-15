import Bartle.RealAnalysis.Chapter09.PowerCalculus
import Bartle.RealAnalysis.Chapter06.HigherProducts
import Bartle.RealAnalysis.Chapter08.ParitySections
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter06 Chapter08 Real Set Filter Topology
variable {a x r B : ℝ} {f : ℝ → ℝ}

-- 283:37-40 DerivativeCoefficients
def p283_l37 (f : ℝ → ℝ) (a : ℝ) (n : ℕ) := iteratedDeriv n f a/n.factorial
abbrev tCoeff := p283_l37
-- 283:46-53 TaylorExpansionOn
def p283_l46 (f : ℝ → ℝ) (a r : ℝ) := ∀ x : ℝ, |x-a| < r →
  seriesLimit (fun n => definition_9_4_7 (tCoeff f a) a n x) (f x)
-- 283:50-53 TaylorRemainderCriterion
theorem p283_l50 (f : ℝ → ℝ) (a r : ℝ) :
    (∀ n x, p196_l21 (fun i => iteratedDeriv i f) n a x =
      ∑ i ∈ Finset.range (n+1), definition_9_4_7 (tCoeff f a) a i x) ∧
    (p283_l46 f a r ↔ ∀ x, |x-a| < r → Lim (fun n => p196_l30 (fun i => iteratedDeriv i f) n a x) 0) := by
  refine ⟨fun _ _ => rfl,forall_congr' fun x => imp_congr_right fun _ => ?_⟩
  unfold seriesLimit Lim
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [p196_l30,iteratedDeriv_zero]
  constructor
  · intro h; simpa [p196_l21,definition_9_4_7,tCoeff,p283_l37] using h.const_sub (f x)
  · intro h; simpa [p196_l21,definition_9_4_7,tCoeff,p283_l37] using h.const_sub (f x)

-- 283:55-65 SineTaylorSeries
theorem example_9_4_14_a (x : ℝ) (n : ℕ) :
    iteratedDeriv (2*n) sin x = (-1:ℝ)^n*sin x ∧
    iteratedDeriv (2*n+1) sin x = (-1:ℝ)^n*cos x ∧
    tCoeff sin 0 (2*n) = 0 ∧ tCoeff sin 0 (2*n+1) = (-1:ℝ)^n/(2*n+1).factorial ∧
    |p196_l30 sinJet n 0 x| ≤ |x|^(n+1)/(n+1).factorial ∧
    Lim (fun k => p196_l30 sinJet k 0 x) 0 ∧
    HasSum (fun i : ℕ => (-1:ℝ)^i/(2*i+1).factorial*x^(2*i+1)) (sin x) := by
  refine ⟨by simp [iteratedDeriv_even_sin,Pi.pow_apply],by simp [iteratedDeriv_odd_sin,Pi.pow_apply],
    by simp [tCoeff,p283_l37,iteratedDeriv_even_sin],by simp [tCoeff,p283_l37,iteratedDeriv_odd_sin],
    ?_,exercise_6_4_9 0 x,by simpa [div_mul_eq_mul_div] using hasSum_sin x⟩
  simpa using errorBound sinOrders n (a := 0) (x := x) zero_le_one
    (fun t _ => abs_iteratedDeriv_sin_le_one _ t)

-- 284:3-10 CosineTaylorSeries
theorem p284_l03 (x : ℝ) : HasSum (fun i : ℕ => (-1:ℝ)^i/(2*i).factorial*x^(2*i)) (cos x) := by
  simpa [div_mul_eq_mul_div] using hasSum_cos x
-- 284:12-18 ExponentialTaylorSeries
theorem example_9_4_14_b (x : ℝ) (n : ℕ) :
    iteratedDeriv n exp = exp ∧ tCoeff exp 0 n = 1/n.factorial ∧
    |p196_l30 expJet n 0 x| ≤ exp |x| * (|x|^(n+1)/(n+1).factorial) ∧
    Lim (fun k => p196_l30 expJet k 0 x) 0 ∧ HasSum (fun i : ℕ => 1/(i.factorial:ℝ)*x^i) (exp x) := by
  have e : iteratedDeriv n exp = exp := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (hasDerivAt_exp x).deriv
  refine ⟨e,by simp [tCoeff,p283_l37,e],?_,exercise_6_4_8 0 x,?_⟩
  · simpa using errorBound expOrders n (a := 0) (x := x) (exp_pos |x|).le (fun t ht => by
      rw [expJet,abs_of_pos (exp_pos _),exp_le_exp]
      exact ht.2.le.trans (max_le (abs_nonneg _) (le_abs_self _)))
  · rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv,mul_comm] using NormedSpace.expSeries_div_hasSum_exp x
-- 284:19-24 ExponentialAtAnyCenter
theorem p284_l19 (x c : ℝ) : HasSum (fun i : ℕ => exp c/i.factorial*(x-c)^i) (exp x) := by
  have t := (example_9_4_14_b (x-c) 0).2.2.2.2.mul_left (exp c)
  rw [← exp_add,show c+(x-c)=x by ring] at t
  simpa [div_eq_mul_inv,mul_assoc] using t

-- 284:70-82 BoundedDerivativesExpansion
theorem exercise_9_4_11 (d : ∀ n x, |x| < r → DifferentiableAt ℝ (iteratedDeriv n f) x)
    (b : ∀ n ≥ 1, ∀ x, |x| < r → |iteratedDeriv n f x| ≤ B) : p283_l46 f 0 r := by
  apply (p283_l50 _ _ _).2.mpr
  intro x u
  rw [sub_zero] at u
  have p := (abs_nonneg x).trans_lt u
  have v := ((FloorSemiring.tendsto_pow_div_factorial_atTop |x|).comp (tendsto_add_atTop_nat 1)).const_mul B
  rw [mul_zero] at v
  apply squeeze_zero_norm _ v
  intro n
  rw [Real.norm_eq_abs]
  by_cases z : 0=x
  · subst x; rw [(p196_l35 _ n 0).1,abs_zero]
    change 0 ≤ B * ((0:ℝ)^(n+1)/(n+1).factorial)
    exact mul_nonneg ((abs_nonneg _).trans (b 1 le_rfl 0 (by simpa using p))) (by positivity)
  have H (k) (_ : k ≤ n) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t := by
    rw [iteratedDeriv_succ]; exact (d k t (abs_lt.mpr ht)).hasDerivAt
  obtain ⟨c,h,e⟩ := localTaylor (D := fun i => iteratedDeriv i f) ordConnected_Ioo
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,p⟩) (abs_lt.mp u) H z
  have l : |c| < r := abs_lt.mpr ⟨lt_trans (lt_min (by linarith) (abs_lt.mp u).1) h.1,
    lt_trans h.2 (max_lt p (abs_lt.mp u).2)⟩
  rw [e,sub_zero,abs_mul,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial),
    div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (b _ (by omega) _ l) (by positivity)

open Polynomial in
-- 387:36-36 FlatDerivativePolynomial
theorem hint_9_4_12 (n) : ∃ P : Polynomial ℝ, ∀ x : ℝ, x ≠ 0 →
    iteratedDeriv n flatExp x = exp (-(1/x^2))*P.eval (1/x) := by
  have w (i k) : ∃ P : Polynomial ℝ, ∀ x : ℝ, x ≠ 0 →
      flatJet i k x = exp (-(1/x^2))*P.eval (1/x) := by
    induction i generalizing k with
    | zero => exact ⟨X^k,fun x hx => by simp [flatJet,weighted,flatExp,hx,div_eq_mul_inv]⟩
    | succ i ih =>
      obtain ⟨A,u⟩ := ih (k+3)
      obtain ⟨B,v⟩ := ih (k+1)
      exact ⟨C 2*A-C (k:ℝ)*B,fun x hx => by
        simp [flatJet,u x hx,v x hx]; ring⟩
  rw [(p203_l58 n).1]; exact w _ _
-- 285:20-25 SmoothFlatTaylorFailure
theorem exercise_9_4_12 : (∀ n x, DifferentiableAt ℝ (iteratedDeriv n flatExp) x) ∧
    (∀ n, iteratedDeriv n flatExp 0 = 0) ∧ ∀ r > 0, ¬ p283_l46 flatExp 0 r := by
  refine ⟨fun n x => by rw [(p203_l58 n).1]; exact (flatStep n 0 x).1.differentiableAt,
    exercise_6_4_10.1,fun r p h => ?_⟩
  exact exercise_6_4_10.2 (r/2) (by positivity) ((p283_l50 _ _ _).2.mp h _
    (by rw [sub_zero,abs_of_pos (by positivity)]; linarith))

def leftJet (n : ℕ) (x : ℝ) := if x < 0 then flatJet n 0 x else 0
-- 387:40-45 OneSidedFlatJet
theorem hint_9_4_13 (n) : iteratedDeriv n (leftJet 0) = leftJet n ∧
    ∀ x, HasDerivAt (leftJet n) (leftJet (n+1) x) x := by
  have w (i x) : HasDerivAt (leftJet i) (leftJet (i+1) x) x := by
    rcases lt_trichotomy x 0 with l|rfl|l
    · rw [show leftJet (i+1) x = flatJet (i+1) 0 x from if_pos l]
      exact (flatStep i 0 x).1.congr_of_eventuallyEq
        ((gt_mem_nhds l).mono fun t ht => if_pos ht)
    · have t := (flatStep i 0 0).1
      rw [hasDerivAt_iff_tendsto_slope,(flatStep (i+1) 0 0).2] at t
      rw [hasDerivAt_iff_tendsto_slope,show leftJet (i+1) 0 = 0 by simp [leftJet]]
      apply squeeze_zero_norm _ (by simpa using t.norm : Tendsto (fun x => ‖slope (flatJet i 0) 0 x‖) _ _)
      intro x; by_cases l : x < 0 <;> simp [slope_def_field,leftJet,l,(flatStep i 0 0).2] <;> positivity
    · rw [show leftJet (i+1) x = 0 from if_neg l.not_gt]
      exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds l).mono fun t ht => if_neg (not_lt.mpr ht.le))
  refine ⟨?_,w _⟩
  induction n with
  | zero => simp
  | succ i ih => rw [iteratedDeriv_succ,ih]; exact funext fun t => (w i t).deriv

-- 285:29-30 OneSidedTaylorEquality
theorem exercise_9_4_13 (x : ℝ) : seriesLimit
    (fun n => definition_9_4_7 (tCoeff (leftJet 0) 0) 0 n x) (leftJet 0 x) ↔ 0 ≤ x := by
  have e (n) : tCoeff (leftJet 0) 0 n = 0 := by simp [tCoeff,p283_l37,(hint_9_4_13 n).1,leftJet]
  have t : seriesLimit (fun n => definition_9_4_7 (tCoeff (leftJet 0) 0) 0 n x) 0 := by
    simp [seriesLimit,Lim,definition_9_4_7,e]
  constructor
  · intro h; by_contra! l
    have u := tendsto_nhds_unique h t
    simp [leftJet,l,flatJet,weighted,flatExp,l.ne,exp_ne_zero] at u
  · intro p; rw [show leftJet 0 x = 0 from if_neg p.not_gt]; exact t

abbrev DerivativeCoefficients := @p283_l37
abbrev TaylorExpansionOn := @p283_l46
abbrev TaylorRemainderCriterion := @p283_l50
abbrev SineTaylorSeries := @example_9_4_14_a
abbrev CosineTaylorSeries := @p284_l03
abbrev ExponentialTaylorSeries := @example_9_4_14_b
abbrev ExponentialAtAnyCenter := @p284_l19
abbrev BoundedDerivativesExpansion := @exercise_9_4_11
abbrev FlatDerivativePolynomial := @hint_9_4_12
abbrev SmoothFlatTaylorFailure := @exercise_9_4_12
abbrev OneSidedFlatJet := @hint_9_4_13
abbrev OneSidedTaylorEquality := @exercise_9_4_13

end
end Bartle.RealAnalysis.Chapter09
