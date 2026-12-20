import Lebl.BasicAnalysis1.Chapter04.Peano

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Chapter03 Polynomial
open scoped Topology
variable {I : Set ℝ} {f : ℝ → ℝ} {c x M : ℝ} {n : ℕ}

theorem p174_l03 (f : ℝ → ℝ) (d c : ℝ) (I : Set ℝ) :
    HasDerivWithinAt f d I c ↔
      Limit I (fun y => (f y-(f c+d*(y-c)))/(y-c)) c 0 := by
  have e : ∀ᶠ y in punct I c, (f y-(f c+d*(y-c)))/(y-c) = (f y-f c)/(y-c)-d := by
    filter_upwards [self_mem_nhdsWithin] with y h
    have ne := sub_ne_zero.mpr (show y ≠ c from h.2)
    field_simp; ring
  rw [definition_4_1_1]
  unfold Limit
  rw [tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub (tendsto_const_nhds (x := d))
  · intro h
    simpa using h.add (tendsto_const_nhds (x := d))
abbrev AffineResidualCriterion := p174_l03

-- One precise sufficient condition for the unspecified converse: the
-- moving polynomials agree to quadratic accuracy in their lower jets.
theorem p174_l04 (P : ℝ → Polynomial ℝ) (deg : ∀ x, (P x).natDegree ≤ n)
    (fit : ∀ x, f x = (P x).eval x)
    (compat : ∀ k < n, ∀ x, ∃ r > 0, ∀ y, |y-x| < r →
      |(derivative^[k] (P y)).eval y - (derivative^[k] (P x)).eval y| ≤ |y-x|^2) :
    TimesDifferentiable n f univ ∧
      ∀ k ≤ n, ∀ x, iteratedDeriv k f x = (derivative^[k] (P x)).eval x := by
  let A := fun k y => (derivative^[k] (P y)).eval y
  have u (k) (hk : k < n) (x) : HasDerivAt (A k) (A (k+1) x) x := by
    let p := derivative^[k] (P x)
    have e : HasDerivAt (fun y => A k y - p.eval y) 0 x := by
      obtain ⟨r,w,t⟩ := compat k hk x
      rw [← hasDerivWithinAt_univ,definition_4_1_1,definition_3_1_3 (clusterReal _)]
      refine fun ε a => ⟨min r ε,lt_min w a,fun y m h => ?_⟩
      obtain ⟨l,b⟩ := lt_min_iff.mp h
      have z := abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from m.2))
      rw [show A k x - p.eval x = 0 from sub_self _,sub_zero,sub_zero,abs_div,div_lt_iff₀ z]
      exact (t _ l).trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_right b z)
    have a := e.add (exercise_4_1_4 p x)
    simpa [A,p,Function.iterate_succ_apply',Pi.add_def] using a
  have v (k) (hk : k ≤ n) : iteratedDeriv k f = A k := by
    induction k with
    | zero => simpa [A] using funext fit
    | succ k ih =>
      rw [iteratedDeriv_succ,ih (by omega)]
      exact funext fun x => (u k hk x).deriv
  refine ⟨fun k hk => ?_,fun k hk x => congrFun (v k hk) x⟩
  rw [iteratedDerivWithin_univ,v k hk.le]
  exact fun x _ => (u k hk x).differentiableAt.differentiableWithinAt
abbrev CoherentLocalPolynomialModels := @p174_l04

theorem p171_l23_counterexample :
    Differentiable ℝ (fun _ : ℝ => (0:ℝ)) ∧
    ¬ ∃ p : Polynomial ℝ, p.natDegree = 1 ∧
      Limit univ (fun y => (0-p.eval y)/y) 0 0 := by
  refine ⟨differentiable_const _,?_⟩
  rintro ⟨p,e,t⟩
  have l : Limit univ (fun y => y) 0 0 := tendsto_id.mono_left nhdsWithin_le_nhds
  have w : Limit univ (fun y => p.eval y) 0 0 := by
    have u := (t.mul l).neg
    rw [zero_mul,neg_zero] at u
    refine u.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y h
    rw [div_mul_cancel₀ _ (show y ≠ 0 from h.2),zero_sub,neg_neg]
  have z := proposition_3_1_4 (clusterReal 0)
    (punctContinuous.mp ((exercise_4_1_4 p 0).continuousAt.continuousWithinAt (s := univ))) w
  have d : HasDerivAt (fun y => p.eval y) 0 0 := by
    rw [← hasDerivWithinAt_univ,definition_4_1_1]
    simpa [z,neg_div] using t.neg
  have a := (exercise_4_1_4 p 0).unique d
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at a
  have ne := coeff_natDegree (p := p)
  rw [e] at ne
  have lead := leadingCoeff_ne_zero.mpr (show p ≠ 0 by intro k; simp [k] at e)
  exact lead (ne.symm.trans (by simpa using a))
abbrev ZeroFunctionCannotHaveLinearLeadingTerm := p171_l23_counterexample

def fitted (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c M x : ℝ) :=
  Remainder f n I c x - M*(x-c)^(n+1)

theorem p172_l28 (e : f x = taylorWithinEval f n I c x + M*(x-c)^(n+1)) :
    fitted f n I c M c = 0 ∧ fitted f n I c M x = 0 := by
  unfold fitted Remainder p172_l19
  exact ⟨by simp,by linarith⟩
abbrev FittedErrorVanishesTwice := @p172_l28

theorem p172_l34 (df : DifferentiableWithinAt ℝ f I x) (n : ℕ) (c M : ℝ) :
    HasDerivWithinAt (fitted f (n+1) I c M)
      (fitted (derivWithin f I) n I c (M*((n:ℝ)+2)) x) I x ∧
    fitted (derivWithin f I) n I c (M*((n:ℝ)+2)) c = 0 := by
  have p := (((hasDerivAt_id' x).sub_const c).fun_pow (n+2)).const_mul M
  have a := hasDerivAt_taylorWithinEval_succ (s := I) (x₀ := c) (x := x) f n
  refine ⟨((df.hasDerivWithinAt.sub a.hasDerivWithinAt).sub p.hasDerivWithinAt).congr_deriv ?_,
    by simp [fitted,Remainder,p172_l19]⟩
  simp [fitted,Remainder,p172_l19,mul_assoc]
abbrev FittedErrorDerivativeStep := @p172_l34

theorem p172_l35 (o : I.OrdConnected) (hc : c ∈ I) (hx : x ∈ I \ {c})
    (df : DifferentiableOn ℝ f I) (h : fitted f (n+1) I c M x = 0) :
    ∃ y ∈ I \ {c}, Between c x y ∧ fitted (derivWithin f I) n I c (M*((n:ℝ)+2)) y = 0 := by
  let g := fitted f (n+1) I c M
  let G := fitted (derivWithin f I) n I c (M*((n:ℝ)+2))
  have d : DerivativesOn g G I := fun x m => (p172_l34 (df x m) n c M).1
  have z : g c = 0 := by simp [g,fitted,Remainder,p172_l19]
  change g x = 0 at h
  rcases (show x ≠ c from hx.2).lt_or_gt with l|l
  · obtain ⟨y,m,k,e⟩ := segmentIncrement o d hx.1 hc l
    rw [z,h,sub_zero,eq_comm,mul_eq_zero] at e
    exact ⟨y,⟨k,m.2.ne⟩,.inr m,e.resolve_right (sub_ne_zero.mpr l.ne')⟩
  · obtain ⟨y,m,k,e⟩ := segmentIncrement o d hc hx.1 l
    rw [z,h,sub_zero,eq_comm,mul_eq_zero] at e
    exact ⟨y,⟨k,m.1.ne'⟩,.inl m,e.resolve_right (sub_ne_zero.mpr l.ne')⟩
abbrev RolleStepForFittedJet := @p172_l35

theorem p173_l03 (n : ℕ) (M c : ℝ) (df : DifferentiableWithinAt ℝ (iteratedDerivWithin n f I) I x) :
    HasDerivWithinAt (fitted (iteratedDerivWithin n f I) 0 I c ((n+1).factorial*M))
      (iteratedDerivWithin (n+1) f I x - (n+1).factorial*M) I x := by
  rw [iteratedDerivWithin_succ]
  have d := (hasDerivAt_id' x).sub_const c
  unfold fitted
  simpa [Remainder,p172_l19,Pi.sub_def] using!
    (df.hasDerivWithinAt.sub_const (iteratedDerivWithin n f I c)).sub
      (d.const_mul ((n+1).factorial*M)).hasDerivWithinAt
abbrev LastFittedDerivative := @p173_l03

end Lebl.BasicAnalysis1.Chapter04
