import Bridger.RealAnalysisConstructive.Chapter06.Arithmetic
import Bridger.RealAnalysisConstructive.Chapter04.Endpoints
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {S : Set ℝ} {f g F G : ℝ → ℝ} {a b c p : ℝ}

lemma scaleD (k : ℝ) (u : UD f F S) : UD (fun x => k*f x) (fun x => k*F x) S := by
  apply proposition_6_1_3.2.mpr
  refine ⟨_,leftErr (err u) (show Bdd (fun _ => k) S from ⟨|k|+1,fun _ _ => by linarith⟩),
    fun x _ y _ _ => ?_⟩
  linear_combination k * p202_l42 f F x y

lemma subD (u : UD f F S) (v : UD g G S) : UD (fun x => f x-g x) (fun x => F x-G x) S := by
  simpa [sub_eq_add_neg] using theorem_6_2_3_sum u (scaleD (-1) v)

lemma compactBound (u : UC f (Icc a b)) : Bdd f (Icc a b) := by
  obtain ⟨M,h⟩ := corollary_4_1_20 u
  exact ⟨M+1,fun x i => by linarith [h x i]⟩

lemma compactD (u : ∀ x ∈ Icc a b, HasDerivAt f (F x) x) (v : ContinuousOn F (Icc a b)) :
    UD f F (Icc a b) := smoothD ordConnected_Icc u (contUC v)

lemma mulD (u : UD f F (Icc a b)) (v : UD g G (Icc a b)) :
    UD (fun x => f x*g x) (fun x => F x*g x+f x*G x) (Icc a b) :=
  theorem_6_2_3_product u v (compactBound (contUC (continuousD u)))
    (compactBound (contUC (continuousD v))) (compactBound (proposition_6_1_11 u))
    (compactBound (proposition_6_1_11 v))

theorem corollary_6_2_6_corrected (h : 0 < a) (k : ∀ x ∈ S, log a*x ≤ c) :
    UD (fun x => a^x) (fun x => a^x*log a) S := by
  have u := proposition_6_2_5 (proposition_6_1_14 c)
    (restrictD (exercise_6_1_1_b (log a)) (subset_univ S)) (fun x i => k x i)
    ⟨exp c+1,fun x i => by rw [abs_of_pos (exp_pos _)]; linarith [exp_le_exp.mpr (mem_Iic.mp i)]⟩
    ⟨|log a|+1,fun _ _ => by linarith⟩
  simpa [Function.comp_def,rpow_def_of_pos h] using u

theorem corollary_6_2_6_counterexample : 0 < exp (-1) ∧
    ¬ UD (fun x => exp (-1)^x) (fun x => exp (-1)^x*log (exp (-1))) (Iic 0) := by
  refine ⟨exp_pos _,fun u => ?_⟩
  obtain ⟨d,p,h⟩ := proposition_6_1_11 u 1 one_pos
  have t := h (-4/d) (by show -4/d ≤ 0; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le)
    (-4/d-d/2) (by show -4/d-d/2 ≤ 0; have := div_pos (show (0:ℝ)<4 by norm_num) p; rw [neg_div]; linarith)
    (by rw [sub_sub_cancel,abs_of_pos (half_pos p)]; exact half_lt_self p)
  simp only [rpow_def_of_pos (exp_pos _),log_exp,neg_one_mul,mul_neg,mul_one,neg_sub_neg,
    neg_div,neg_neg,neg_sub] at t
  have k := (p206_l11 (4/d) (d/2- -(4/d))).1
  have l := mul_le_mul_of_nonneg_right (add_one_le_exp (4/d)) (half_pos p).le
  have z : 4/d*(d/2) = (2:ℝ) := by field_simp; ring
  simp only [sub_neg_eq_add] at k t
  nlinarith [(abs_le.mp t).2]

theorem p211_l07 (h : 0 < a) (p : ℝ) : a^p = exp (p*log a) := by
  rw [rpow_def_of_pos h,mul_comm]

theorem corollary_6_2_7 (h : 0 < a) (p : ℝ) : UD (fun x => x^p) (fun x => p*x^(p-1)) (Icc a b) := by
  have u := scaleD p (restrictD (proposition_6_1_15 h) (show Icc a b ⊆ Ici a from fun _ i => i.1))
  obtain ⟨M,k⟩ := compactBound (contUC (continuousD u))
  apply replaceD (proposition_6_2_5 (proposition_6_1_14 M) u
    (fun x i => (le_abs_self _).trans (k x i).le)
    ⟨exp M+1,fun x i => by rw [abs_of_pos (exp_pos _)]; linarith [exp_le_exp.mpr (mem_Iic.mp i)]⟩
    (compactBound (proposition_6_1_11 u)))
  · intro x i; exact (p211_l07 (h.trans_le i.1) p).symm
  · intro x i
    have X := h.trans_le i.1
    dsimp only
    rw [← p211_l07 X,rpow_sub_one X.ne']; ring

abbrev remark_6_2_8 := @example_6_1_7

theorem corollary_6_2_10 (h : 0 < c) (ha : 0 < a) (n : a ≠ 1) :
    UD (logb a) (fun x => 1/(x*log a)) (Ici c) := by
  have L : log a ≠ 0 := log_ne_zero_of_pos_of_ne_one ha n
  apply replaceD (scaleD (1/log a) (proposition_6_1_15 h))
  · intro x _; unfold logb; ring
  · intro x _; ring

theorem summary_6_2_11_1 : UD sin cos univ := by
  obtain ⟨u,v,h,k,z,l,_⟩ := exercise_6_1_6_hint_counterexample
  exact exercise_6_1_6 u v h k z l

theorem summary_6_2_11_2 : UD cos (fun x => -sin x) univ := by
  intro e p
  obtain ⟨d,q,r⟩ := summary_6_2_11_1 e p
  refine ⟨d,q,fun x _ y _ n t => ?_⟩
  simpa [dq,definition_6_1_1,sin_add,cos_add] using
    r (x+π/2) trivial (y+π/2) trivial (by simpa) (by simpa)

theorem summary_6_2_11_3 (h : Away cos S) :
    UD tan (fun x => (1/cos x)^2) S := by
  have A : Bdd sin S := ⟨2,fun x _ => by linarith [abs_sin_le_one x]⟩
  have B : Bdd cos S := ⟨2,fun x _ => by linarith [abs_cos_le_one x]⟩
  apply replaceD (corollary_6_2_4 (restrictD summary_6_2_11_1 (subset_univ S))
    (restrictD summary_6_2_11_2 (subset_univ S)) A h B (by simpa [Bdd,definition_4_1_13] using A))
  · intro x _; exact (tan_eq_sin_div_cos x).symm
  · intro x _
    dsimp only
    rw [show cos x*cos x-sin x* -sin x = 1 by nlinarith [sin_sq_add_cos_sq x],div_pow,one_pow]

theorem remark_6_2_12 (x : ℝ) : (sin x = 0 ↔ ∃ n : ℤ, n*π = x) ∧
    (cos x = 0 ↔ ∃ n : ℤ, x = π/2+n*π) := by
  refine ⟨sin_eq_zero_iff,?_⟩
  rw [cos_eq_zero_iff]
  apply exists_congr; intro n; ring_nf

theorem p212_l30 (p : 0 < a) (k : ∀ x ∈ S, ∀ n : ℤ, a ≤ |x-(π/2+n*π)|) :
    UD tan (fun x => (1/cos x)^2) S := by
  apply summary_6_2_11_3
  refine ⟨a/π,by positivity,fun x i => ?_⟩
  let n := ⌊x/π⌋
  let t := x-(π/2+n*π)
  have w : |t| ≤ π/2 := by
    have l := (le_div_iff₀ pi_pos).mp (Int.floor_le (x/π))
    have r := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (x/π))
    unfold t n; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h : |sin t| = |cos x| := by
    rw [show t = x-π/2-n*π by unfold t; ring,sin_sub_int_mul_pi,sin_sub_pi_div_two,abs_mul]
    simp
  rw [← h]
  have A : 2/π*|t| ≤ |sin t| := by
    have l := mul_le_sin (abs_nonneg t) w
    rcases le_total 0 t with o|o
    · rw [abs_of_nonneg o] at l ⊢; exact l.trans (le_abs_self _)
    · rw [abs_of_nonpos o,sin_neg] at l; rw [abs_of_nonpos o]; exact l.trans (neg_le_abs _)
  exact lt_of_lt_of_le (by
    have L : a ≤ |t| := k x i n
    field_simp; linarith) A

abbrev ExponentialDirection := @corollary_6_2_6_corrected
abbrev ExponentialLeftFailure := @corollary_6_2_6_counterexample
abbrev PowerLogRepresentation := @p211_l07
abbrev RealPowerRule := @corollary_6_2_7
abbrev RootRayPreview := @remark_6_2_8
abbrev BaseLogRule := @corollary_6_2_10
abbrev SineUniformDerivative := @summary_6_2_11_1
abbrev CosineUniformDerivative := @summary_6_2_11_2
abbrev TangentUniformDerivative := @summary_6_2_11_3
abbrev TrigonometricZeros := @remark_6_2_12
abbrev PoleDistanceGap := @p212_l30

end
end Bridger.RealAnalysisConstructive.Chapter06
