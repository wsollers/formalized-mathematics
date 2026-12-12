import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.ExercisesLimit
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_5_11 (h : ∀ᶠ t in 𝓝 x, HasDerivAt f (F t) t) (k : HasDerivAt F m x) :
    Tendsto (fun t => (f (x+t)+f (x-t)-2*f x)/t^2) (𝓝[≠] 0) (𝓝 m) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t => x+t) (𝓝[≠] 0) (𝓝 x) := by simpa using ht.const_add x
  have hn : Tendsto (fun t => x-t) (𝓝[≠] 0) (𝓝 x) := by simpa using ht.const_sub x
  have hc := h.self_of_nhds.continuousAt
  have hd : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt (fun u => f (x+u)+f (x-u)-2*f x)
      (F (x+t)-F (x-t)) t := by
    filter_upwards [hp.eventually h,hn.eventually h] with t h1 h2
    simpa [Function.comp_def,sub_eq_add_neg] using!
      (((h1.comp t ((hasDerivAt_id' t).const_add x)).add
        (h2.comp t ((hasDerivAt_id' t).const_sub x))).sub_const (2*f x))
  have hh : Tendsto (fun t => f (x+t)+f (x-t)-2*f x) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def,two_mul] using ((hc.tendsto.comp hp).add (hc.tendsto.comp hn)).sub_const (2*f x)
  have h2 : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by simpa using ht.pow 2
  have d2 : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt (fun u => u^2) (2*t) t :=
    Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => F (x+t)-F (x-t))
    (g' := fun t => 2*t) hd d2 (eventually_mem_nhdsWithin.mono fun _ ht' => mul_ne_zero two_ne_zero ht') hh h2
  have K := hasDerivAt_iff_tendsto_slope_zero.mp k
  have n : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.neg,
      eventually_mem_nhdsWithin.mono fun _ ht' => neg_ne_zero.mpr ht'⟩
  have L := (K.add (K.comp n)).div_const 2
  rw [show (m+m)/2 = m by ring] at L
  apply L.congr'
  filter_upwards with t
  simp only [Function.comp_apply,smul_eq_mul,inv_neg,sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev]
  ring
noncomputable abbrev SymmetricSecondDifference := @exercise_5_11

theorem helper_x_abs (t : ℝ) : HasDerivAt (fun x : ℝ => x*|x|) (2*|t|) t := by
  rcases lt_trichotomy t 0 with h|h|h
  · convert! (hasDerivAt_id' t).mul (hasDerivAt_abs_neg h) using 1
    rw [abs_of_neg h]
    ring
  · subst t
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,zero_mul,sub_zero,abs_zero,mul_zero]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have H := ht.abs
    rw [abs_zero] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [smul_eq_mul,inv_mul_cancel_left₀ (show y ≠ 0 from hy)]
  convert! (hasDerivAt_id' t).mul (hasDerivAt_abs_pos h) using 1
  rw [abs_of_pos h]
  ring
noncomputable abbrev DerivativeOfSignedSquare := @helper_x_abs

theorem helper_multiple_abs (c : ℝ) (hc : c ≠ 0) :
    ¬DifferentiableAt ℝ (fun t : ℝ => c*|t|) 0 := by
  intro h
  have H := h.const_mul c⁻¹
  exact not_differentiableAt_abs_zero (by simpa [hc] using! H)
noncomputable abbrev NonzeroMultipleOfAbsoluteValueHasCorner := @helper_multiple_abs

theorem exercise_5_11_converse :
    let u := fun x : ℝ => x*|x|
    Tendsto (fun t => (u (0+t)+u (0-t)-2*u 0)/t^2) (𝓝[≠] 0) (𝓝 0) ∧
      ¬DifferentiableAt ℝ (deriv u) 0 := by
  intro u
  have e : deriv u = fun t => 2*|t| := funext fun t => (helper_x_abs t).deriv
  rw [e]
  exact ⟨by simpa [u] using (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[≠] (0:ℝ))),
    helper_multiple_abs _ two_ne_zero⟩
noncomputable abbrev SymmetricLimitWithoutSecondDerivative := @exercise_5_11_converse

theorem exercise_5_12 :
    let u := fun t : ℝ => |t|^3
    (∀ t, HasDerivAt u (3*t*|t|) t) ∧
    (∀ t, HasDerivAt (deriv u) (6*|t|) t) ∧ ¬DifferentiableAt ℝ (deriv (deriv u)) 0 := by
  intro u
  have hu : u = fun t => t*(t*|t|) := by
    funext t
    unfold u
    rw [pow_succ,sq_abs]
    ring
  have H (t : ℝ) : HasDerivAt u (3*t*|t|) t := by
    rw [hu]
    convert! (hasDerivAt_id' t).mul (helper_x_abs t) using 1
    ring
  have K (t : ℝ) : HasDerivAt (deriv u) (6*|t|) t := by
    rw [show deriv u = fun x => 3*(x*|x|) by funext x; rw [(H x).deriv]; ring]
    convert! (helper_x_abs t).const_mul 3 using 1
    ring
  refine ⟨H,K,?_⟩
  rw [show deriv (deriv u) = fun t => 6*|t| from funext fun t => (K t).deriv]
  exact helper_multiple_abs _ (by norm_num)
noncomputable abbrev AbsoluteCubeTwiceButNotThreeTimesDifferentiable := @exercise_5_12

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
