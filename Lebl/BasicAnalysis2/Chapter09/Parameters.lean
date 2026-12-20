import Lebl.BasicAnalysis2.Chapter09.Leibniz
import Lebl.BasicAnalysis1.Chapter05.Primitives
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Real Lebl.BasicAnalysis1.Chapter05
open scoped Topology ContDiff

private theorem truncate {f : ℝ → ℝ} {a b : ℝ} (h : Continuous f)
    (z : ∀ t, t ≤ a ∨ b ≤ t → f t = 0) : Whole f (area f a b) := by
  have w (x y : ℝ) (e : x ≤ y) (k : ∀ t ∈ Icc x y, f t = 0) : area f x y = 0 := by
    rw [(p188_l43 (example_5_1_11 e 0).1 (g := f) (fun t ht => (k t ht).symm)).2,
      (example_5_1_11 e 0).2,zero_mul]
  refine ⟨fun _ _ _ _ i => lemma_5_2_7 i h.continuousOn,fun x => area f x b,fun x _ =>
    tendsto_const_nhds.congr' ?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop b] with y hy
    linarith [w b y hy (fun t ht => z _ (.inr ht.1)),balance h b y x]
  · filter_upwards [eventually_le_atBot a] with x hx
    linarith [w x a hx (fun t ht => z _ (.inl ht.2)),balance h a b x]

private theorem whole_unique {f : ℝ → ℝ} {a b : ℝ} (h : Whole f a) (k : Whole f b) : a = b := by
  obtain ⟨_,g,u,v⟩ := h
  obtain ⟨_,r,w,t⟩ := k
  have : g = r := funext fun x => tendsto_nhds_unique (u x trivial) (w x trivial)
  exact tendsto_nhds_unique (this ▸ v) t

theorem exercise_9_1_2 {h g : ℝ → ℝ} (ch : Continuous h) (dg : ContDiff ℝ 1 g)
    (k : ∃ M > 0, ∀ t : ℝ, M ≤ |t| → g t = 0) :
    ∃ F : ℝ → ℝ, (∀ x, Whole (fun y => h y*g (x-y)) (F x)) ∧ Differentiable ℝ F := by
  obtain ⟨M,m,w⟩ := k
  let K := fun y x => h y*g (x-y)
  have c : Continuous (Function.uncurry K) := by
    have := dg.continuous
    unfold Function.uncurry K; fun_prop
  have l (x u : ℝ) (hu : |u-x| < 1) :
      Whole (fun y => K y u) (SliceIntegral (x-M-1) (x+M+1) K u) := by
    apply truncate (c.comp (continuous_id.prodMk continuous_const))
    intro t ht
    have s : M ≤ |u-t| := by
      rw [abs_lt] at hu
      rcases ht with i|i
      · linarith [le_abs_self (u-t)]
      · linarith [neg_le_abs (u-t)]
    simp [K,w _ s]
  let F := fun x => SliceIntegral (x-M-1) (x+M+1) K x
  have r (x : ℝ) : Whole (fun y => K y x) (F x) := l x x (by simp)
  refine ⟨F,r,fun x => ?_⟩
  have d := globalRule (g := fun y t => h y*deriv g (t-y))
    (show x-M-1 ≤ x+M+1 by linarith) c
    (fun y t => (((dg.differentiable one_ne_zero _).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const y)).const_mul (h y) |>.congr_deriv (by simp)))
    (by have := dg.continuous_deriv le_rfl; unfold Function.uncurry; fun_prop) x
  apply HasDerivAt.differentiableAt (d.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with u hu
  exact whole_unique (r u) (l x u (by simpa [Metric.mem_ball,Real.dist_eq] using hu))
abbrev CompactConvolutionDifferentiable := @exercise_9_1_2 -- 68:13-20 A single finite truncation computes the two-ended integral throughout a neighborhood.

def weighted (f : ℝ → ℝ) (n : ℕ) := SliceIntegral 0 1 (fun t x => t^n*f (t*x))

private theorem weightD {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    HasDerivAt (weighted f n) (weighted (deriv f) (n+1) x) x := by
  obtain ⟨u,v⟩ := contDiff_infty_iff_deriv.mp h
  have cf := h.continuous
  have cg := v.continuous
  apply globalRule (f := fun t x => t^n*f (t*x)) (g := fun t x => t^(n+1)*deriv f (t*x))
    zero_le_one (by unfold Function.uncurry; fun_prop) _ (by unfold Function.uncurry; fun_prop)
  intro t y
  convert! ((u (t*y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_mul t)).const_mul (t^n) using 1
  rw [pow_succ]; ring

private theorem weightSmooth (k : ℕ) {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ k (weighted f n) := by
  induction k generalizing f n with
  | zero =>
    simpa using (show Continuous (weighted f n) from
      continuous_iff_continuousAt.mpr fun x => (weightD h n x).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (weightD h n x).differentiableAt,by simp,?_⟩
    rw [show deriv (weighted f n) = weighted (deriv f) (n+1) from
      funext fun x => (weightD h n x).deriv]
    exact ih (contDiff_infty_iff_deriv.mp h).2 _

theorem p068_l24 {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (x : ℝ) :
    f x-f 0 = area (deriv f) 0 x ∧ area (deriv f) 0 x = x*weighted (deriv f) 0 x := by
  have c := (contDiff_infty_iff_deriv.mp h).2.continuous
  have d := (contDiff_infty_iff_deriv.mp h).1
  have j : Continuous (fun t : ℝ => t^0*deriv f (t*x)) := by fun_prop
  refine ⟨(everywhere c (fun t => (d t).hasDerivAt) 0 x).symm,?_⟩
  rw [everywhere c (fun t => (d t).hasDerivAt)]
  have z := (lemma_5_2_7 zero_le_one j.continuousOn).scale x
  have e := everywhere (F := fun t => f (t*x)) (j.const_mul x) (fun t => by
    convert! (d (t*x)).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const x) using 1
    simp; ring) 0 1
  simpa [weighted,SliceIntegral,p065_l07] using e.symm.trans z.2
abbrev SmoothDivisionIdentity := @p068_l24 -- 68:24-27 Apply the fundamental theorem to both the original and the rescaled segment.

theorem exercise_9_1_3 {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (z : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, f x = x*g x) ∧ g 0 = deriv f 0 ∧
      (deriv f 0 ≠ 0 → g 0 ≠ 0) := by
  have t : weighted (deriv f) 0 0 = deriv f 0 := by
    simpa [weighted,SliceIntegral,p065_l07] using
      (example_5_1_11 (show (0:ℝ) ≤ 1 by norm_num) (deriv f 0)).2
  exact ⟨_,contDiff_infty.mpr fun k => weightSmooth k (contDiff_infty_iff_deriv.mp h).2 0,
    fun x => by simpa [z] using (p068_l24 h x).1.trans (p068_l24 h x).2,t,by rw [t]; exact id⟩
abbrev SmoothFactorAtZero := @exercise_9_1_3 -- 68:21-23 Repeated parameter differentiation keeps the averaged derivative smooth and identifies its value at zero.

def moment (n : ℕ) := SliceIntegral 0 1 (fun x t => x^n*exp (t*x))

theorem p068_l30 (n : ℕ) (t : ℝ) : HasDerivAt (moment n) (moment (n+1) t) t := by
  apply globalRule (f := fun x t => x^n*exp (t*x)) (g := fun x t => x^(n+1)*exp (t*x))
    zero_le_one (by unfold Function.uncurry; fun_prop) _ (by unfold Function.uncurry; fun_prop)
  intro x y
  convert! ((hasDerivAt_id' y).mul_const x).exp.const_mul (x^n) using 1
  rw [pow_succ]; ring
abbrev DifferentiateMoment := p068_l30 -- 68:28-33 Each parameter differentiation increases the power by one.

def expMoment : ℕ → ℝ
  | 0 => exp 1-1
  | n+1 => exp 1-(n+1:ℝ)*expMoment n

theorem exercise_9_1_4 :
    (∀ t : ℝ, area (fun x => exp (t*x)) 0 1 = if t = 0 then 1 else (exp t-1)/t) ∧
    ∀ n : ℕ, area (fun x => x^n*exp x) 0 1 = expMoment n := by
  have z (t : ℝ) : t * moment 0 t = exp t-1 := by
    have j := (lemma_5_2_7 zero_le_one
      (show ContinuousOn (fun x => exp (t*x)) (Icc 0 1) by fun_prop)).scale t
    have e := everywhere (F := fun x => exp (t*x))
      (show Continuous (fun x => t*exp (t*x)) by fun_prop) (fun x => by
        convert! ((hasDerivAt_id' x).const_mul t).exp using 1; ring) 0 1
    simpa [moment,SliceIntegral,p065_l07] using j.2.symm.trans e
  have r (n : ℕ) (t : ℝ) : t * moment (n+1) t = exp t-(n+1:ℝ)*moment n t := by
    induction n generalizing t with
    | zero =>
      have h := (hasDerivAt_id' t).mul (p068_l30 0 t)
      have k := (hasDerivAt_exp t).sub_const 1
      have v := h.unique (k.congr_of_eventuallyEq (Eventually.of_forall z))
      norm_num at v ⊢; linarith
    | succ n ih =>
      have h := (hasDerivAt_id' t).mul (p068_l30 (n+1) t)
      have k := (hasDerivAt_exp t).sub ((p068_l30 n t).const_mul (n+1:ℝ))
      have v := h.unique (k.congr_of_eventuallyEq (Eventually.of_forall ih))
      push_cast; linarith
  constructor
  · intro t; split
    · subst t; simpa using (example_5_1_11 (show (0:ℝ) ≤ 1 by norm_num) 1).2
    · apply (eq_div_iff ‹t ≠ 0›).mpr
      simpa [moment,SliceIntegral,p065_l07,mul_comm] using z t
  · intro n
    suffices moment n 1 = expMoment n by simpa [moment,SliceIntegral,p065_l07]
    induction n with
    | zero => simpa [expMoment] using z 1
    | succ n ih => simpa [expMoment,ih] using r n 1
abbrev ExponentialMomentRecurrence := exercise_9_1_4 -- 68:28-33 Include the zero parameter and compute all unit-exponent moments by differentiating the product identity.

end Lebl.BasicAnalysis2.Chapter09
