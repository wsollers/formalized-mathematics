import Lebl.BasicAnalysis1.Chapter04.Peano
import Lebl.BasicAnalysis1.Chapter04.Endpoints
import Lebl.BasicAnalysis1.Chapter04.Oscillation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

theorem exercise_4_3_1 (n : ℕ) (x : ℝ) :
    taylorWithinEval exp n univ 0 x = ∑ i ∈ Finset.range (n+1), x^i / i.factorial := by
  have d (i : ℕ) : iteratedDeriv i exp = exp := by
    simpa using iteratedDeriv_exp_const_mul i 1
  rw [definition_4_3_1]
  apply Finset.sum_congr rfl
  intro i _
  simp [iteratedDerivWithin_univ,d,div_eq_mul_inv,mul_comm]
abbrev ExponentialMaclaurinPolynomial := exercise_4_3_1

open Polynomial in
theorem exercise_4_3_2 (p : Polynomial ℝ) (c : ℝ) :
    taylorWithinEval (fun x => p.eval x) p.natDegree univ c = fun x => p.eval x := by
  let f := fun x => p.eval x
  have e (k : ℕ) : iteratedDerivWithin k f univ =
      fun x => (derivative^[k] p).eval x := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [iteratedDerivWithin_succ,ih,derivWithin_univ,Function.iterate_succ_apply']
      exact funext fun x => (exercise_4_1_4 _ x).deriv
  have d (k) : DifferentiableOn ℝ (iteratedDerivWithin k f univ) univ := by
    rw [e]
    exact fun x _ => (exercise_4_1_4 _ x).differentiableAt.differentiableWithinAt
  funext x
  by_cases h : x = c
  · simp [h]
  obtain ⟨z,_,u⟩ := lagrange (n := p.natDegree) (f := f) ordConnected_univ
    (fun k _ => d k) (d _).continuousOn ((d _).mono interior_subset)
    (mem_univ c) (show x ∈ univ \ {c} from ⟨mem_univ _,h⟩)
  rw [e,iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)] at u
  dsimp only at u
  rw [eval_zero,zero_div,
    div_eq_zero_iff] at u
  exact (sub_eq_zero.mp (u.resolve_right (pow_ne_zero _ (sub_ne_zero.mpr h)))).symm
abbrev PolynomialExactAtItsDegree := exercise_4_3_2

def absCube (x : ℝ) := |x|^3
def absCubePrime (x : ℝ) := 3*x*|x|

private theorem zeroByFactor {g : ℝ → ℝ} (h : ContinuousAt g 0) (z : g 0 = 0) :
    HasDerivAt (fun x => x*g x) 0 0 := by
  apply hasDerivWithinAt_univ.mp
  rw [definition_4_1_1]
  refine (show Limit univ g 0 0 from by simpa only [z] using (punctContinuous.mp (h.continuousWithinAt (s := univ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x m
  simp [mul_div_cancel_left₀ _ (show x ≠ 0 from m.2)]

theorem exercise_4_3_3 :
    (∀ x, HasDerivAt absCube (absCubePrime x) x) ∧
    (∀ x, HasDerivAt absCubePrime (6*|x|) x) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv absCube)) 0 := by
  have first (x : ℝ) : HasDerivAt absCube (absCubePrime x) x := by
    rcases lt_trichotomy x 0 with l|rfl|r
    · apply ((hasDerivAt_abs_neg l).fun_pow 3).congr_deriv
      simp [absCubePrime,abs_of_neg l] <;> ring
    · have e : absCube = fun x => x*(x*|x|) := by
        funext y; unfold absCube; rw [pow_succ,sq_abs]; ring
      rw [e,show absCubePrime 0 = 0 by simp [absCubePrime]]
      exact zeroByFactor (by fun_prop) (by simp)
    · apply ((hasDerivAt_abs_pos r).fun_pow 3).congr_deriv
      simp [absCubePrime,abs_of_pos r] <;> ring
  have second (x : ℝ) : HasDerivAt absCubePrime (6*|x|) x := by
    by_cases z : x = 0
    · subst x
      have e : absCubePrime = fun x => x*(3*|x|) := by funext y; unfold absCubePrime; ring
      rw [e,abs_zero,mul_zero]
      exact zeroByFactor (by fun_prop) (by simp)
    rcases lt_or_gt_of_ne z with l|r
    · apply (((hasDerivAt_id' x).const_mul 3).fun_mul (hasDerivAt_abs_neg l)).congr_deriv
      simp [abs_of_neg l] <;> ring
    · apply (((hasDerivAt_id' x).const_mul 3).fun_mul (hasDerivAt_abs_pos r)).congr_deriv
      simp [abs_of_pos r] <;> ring
  refine ⟨first,second,fun t => ?_⟩
  rw [show deriv absCube = absCubePrime from funext (fun x => (first x).deriv),
    show deriv absCubePrime = fun x => 6*|x| from funext (fun x => (second x).deriv)] at t
  have u := t.const_mul (6:ℝ)⁻¹
  exact example_4_1_5.2.2 (by simpa [Function.comp_def,← mul_assoc] using u)
abbrev AbsoluteCubeHasExactlyTwoDerivatives := exercise_4_3_3

theorem exercise_4_3_7 (a b c : ℝ) (f : ℝ → ℝ) :
    (Differentiable ℝ f ∧ (∀ x, HasDerivAt (deriv f) a x) ∧ deriv f 0 = b ∧ f 0 = c) ↔
    f = fun x => a/2*x^2+b*x+c := by
  let g := fun x => a/2*x^2+b*x+c
  have d (x) : HasDerivAt g (a*x+b) x := by
    apply ((((example_4_1_2 x).2.const_mul (a/2)).add
      ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv
    ring
  constructor
  · rintro ⟨df,h,u,v⟩
    have e := (exercise_4_2_12 a b (deriv f)).mp ⟨h,u⟩
    funext x
    have s := equalDerivativeDifference (F := fun y => a*y+b) ordConnected_univ
      (fun y _ => by simpa only [e] using (df y).hasDerivAt.hasDerivWithinAt (s := univ))
      (fun y _ => (d y).hasDerivWithinAt) (mem_univ x) (mem_univ 0)
    simpa [v,g,sub_eq_zero] using s
  · intro e
    change f = g at e
    rw [e,show deriv g = fun x => a*x+b from funext fun x => (d x).deriv]
    exact ⟨fun x => (d x).differentiableAt,fun x => (example_4_1_3 a b x).2,by simp,by simp [g]⟩
abbrev UniqueConstantAccelerationSolution := exercise_4_3_7

theorem exercise_4_3_8 :
    ∃ f : ℝ → ℝ, (∀ x, |f x| ≤ |x^3|) ∧ Limit univ (fun x => f x/x^2) 0 0 ∧
      Differentiable ℝ f ∧ HasDerivAt f 0 0 ∧ ¬ DifferentiableAt ℝ (deriv f) 0 := by
  let f := fun x => x*ripple x
  have d (x) : HasDerivAt f (ripple x + x*deriv ripple x) x := by
    simpa using (hasDerivAt_id' x).fun_mul (example_4_2_12.1 x).hasDerivAt
  have e : deriv f = fun x => ripple x + x*deriv ripple x := funext fun x => (d x).deriv
  have t := definition_4_1_1.mp (p168_l38.1.hasDerivWithinAt (s := univ))
  have r : ripple 0 = 0 := by simp [ripple]
  simp only [r,sub_zero] at t
  refine ⟨f,fun x => ?_,t.congr' ?_,fun x => (d x).differentiableAt,
    by simpa [r] using d 0,fun h => ?_⟩
  · rw [show f x = x*ripple x from rfl,abs_mul,abs_of_nonneg (p168_l26 x).1,abs_pow,
      pow_succ',sq_abs]
    exact mul_le_mul_of_nonneg_left (p168_l26 x).2 (abs_nonneg x)
  · filter_upwards [self_mem_nhdsWithin] with x m
    have ne : x ≠ 0 := m.2
    unfold f; field_simp
  · let L := deriv (deriv f) 0
    have q := (definition_4_1_1.mp (h.hasDerivAt.hasDerivWithinAt (s := univ))).sub t
    have q' : Limit univ (deriv ripple) 0 L := by
      rw [sub_zero] at q
      refine q.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x m
      have ne : x ≠ 0 := m.2
      rw [e]; dsimp only; rw [r]; field_simp <;> ring
    apply p168_l37 (g := fun x => if x = 0 then L else deriv ripple x)
      (fun _ hx => if_neg hx)
    apply (continuousWithinAt_univ _ _).mp
    apply punctContinuous.mpr
    rw [if_pos rfl]
    exact q'.congr' (by filter_upwards [self_mem_nhdsWithin] with x m using
      (if_neg (show x ≠ 0 from m.2)).symm)
abbrev CubicEnvelopeWithoutSecondDerivative := exercise_4_3_8

theorem p175_l19 {F H : ℝ → ℝ} (h : InteriorD F H 0 1) (b : BoundedOn H (Ioo 0 1)) :
    ∃ L, Limit (Ioo 0 1) F 0 L := by
  obtain ⟨u,e,t⟩ := exercise_4_2_14_a h b
  refine ⟨u 0,(punctContinuous.mp ((t 0 ⟨le_rfl,zero_lt_one⟩).mono Ioo_subset_Ico_self)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x m using e m.1
abbrev ExtendFirstDerivativeBeforeFunction := @p175_l19

theorem exercise_4_3_9_a {f F H : ℝ → ℝ} (d : InteriorD f F 0 1) (h : InteriorD F H 0 1)
    (b : BoundedOn H (Ioo 0 1)) :
    ∃ g, EqOn g f (Ioo 0 1) ∧ DifferentiableOn ℝ g (Ico 0 1) := by
  obtain ⟨L,t⟩ := p175_l19 h b
  obtain ⟨g,e,_,u⟩ := exercise_4_2_14_c d t
  refine ⟨g,e,fun x m => ?_⟩
  rcases m.1.eq_or_lt with rfl|k
  · exact u.differentiableWithinAt
  have r : x ∈ Ioo (0:ℝ) 1 := ⟨k,m.2⟩
  exact ((d x r).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem r).mono fun _ h => e h)).differentiableAt.differentiableWithinAt
abbrev BoundedSecondDerivativeExtension := @exercise_4_3_9_a

theorem exercise_4_3_9_b :
    ∃ g G : ℝ → ℝ, DerivativesOn g G (Ico 0 1) ∧ DifferentiableOn ℝ G (Ioo 0 1) ∧
      BoundedOn (deriv G) (Ioo 0 1) ∧ ¬ DifferentiableWithinAt ℝ G (Ico 0 1) 0 := by
  let f := fun x => x^2*((2*sin (log x)-cos (log x))/5)
  have d : InteriorD f logRipple 0 1 := by
    intro x m
    have k := m.1.ne'
    have l := hasDerivAt_log k
    have u := (example_4_1_2 x).2.fun_mul ((((exercise_4_1_7 _).comp x l).const_mul 2
      |>.sub ((hasDerivAt_cos _).comp x l)).div_const 5)
    apply u.congr_deriv
    simp only [Pi.sub_apply,Function.comp_apply,logRipple]
    field_simp; ring
  obtain ⟨c,h,b,s⟩ := exercise_4_2_14_b
  have t := punctContinuous.mp ((c 0 ⟨le_rfl,zero_lt_one⟩).mono Ioo_subset_Ico_self)
  obtain ⟨g,e,_,w⟩ := exercise_4_2_14_c d t
  refine ⟨g,logRipple,fun x m => ?_,h,b,s⟩
  rcases m.1.eq_or_lt with rfl|k
  · exact w
  have r : x ∈ Ioo (0:ℝ) 1 := ⟨k,m.2⟩
  exact ((d x r).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem r).mono fun _ s => e s)).hasDerivWithinAt
abbrev LogPhasePrimitiveLosesSecondDerivative := exercise_4_3_9_b

end Lebl.BasicAnalysis1.Chapter04
