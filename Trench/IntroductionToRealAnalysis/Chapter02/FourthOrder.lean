import Trench.IntroductionToRealAnalysis.Chapter02.Substitution

/-! §2.5. Four-entry computations, retaining the zeroth coefficient for multiplication. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Real Topology Finset
variable {f g : ℝ → ℝ} {a u v w s t U V W S T : ℝ}

def Four (f : ℝ → ℝ) (a u v w s t : ℝ) :=
  p082_l40 4 f a ∧ f a = u ∧ iteratedDeriv 1 f a = v ∧ iteratedDeriv 2 f a = w ∧
    iteratedDeriv 3 f a = s ∧ iteratedDeriv 4 f a = t

theorem Four.transport (h : Four f a u v w s t) (e : g =ᶠ[𝓝 a] f) : Four g a u v w s t := by
  have aux (n : ℕ) (x : ℝ) (q : g =ᶠ[𝓝 x] f) (p : p082_l40 n f x) : p082_l40 n g x := by
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
      exact ⟨(q.eventuallyEq_nhds.and p.1).mono fun _ k => ih _ k.1 k.2,
        p.2.congr_of_eventuallyEq (q.eventuallyEq_nhds.mono fun _ k => k.iteratedDeriv_eq _)⟩
  exact ⟨aux _ _ e h.1,by simpa only [e.self_of_nhds,e.iteratedDeriv_eq] using h.2⟩

theorem Four.ofTower (A B C D : ℝ → ℝ)
    (d : ∀ᶠ x in 𝓝 a, HasDerivAt f (A x) x ∧ HasDerivAt A (B x) x ∧
      HasDerivAt B (C x) x ∧ HasDerivAt C (D x) x) : Four f a (f a) (A a) (B a) (C a) (D a) := by
  have e : iteratedDeriv 1 f =ᶠ[𝓝 a] A := by
    rw [iteratedDeriv_one]; exact d.mono fun _ h => h.1.deriv
  have q : iteratedDeriv 2 f =ᶠ[𝓝 a] B := by
    rw [iteratedDeriv_succ]; exact e.deriv.trans (d.mono fun _ h => h.2.1.deriv)
  have r : iteratedDeriv 3 f =ᶠ[𝓝 a] C := by
    rw [iteratedDeriv_succ]; exact q.deriv.trans (d.mono fun _ h => h.2.2.1.deriv)
  have u : ∀ᶠ x in 𝓝 a, p082_l40 1 f x := d.mono fun _ h =>
    ⟨Eventually.of_forall fun _ => trivial,by simpa using h.1.differentiableAt⟩
  have v : ∀ᶠ x in 𝓝 a, p082_l40 2 f x :=
    ((eventually_eventually_nhds.mpr u).and (e.eventuallyEq_nhds.and d)).mono
      fun _ h => ⟨h.1,h.2.2.2.1.differentiableAt.congr_of_eventuallyEq h.2.1⟩
  have w : ∀ᶠ x in 𝓝 a, p082_l40 3 f x :=
    ((eventually_eventually_nhds.mpr v).and (q.eventuallyEq_nhds.and d)).mono
      fun _ h => ⟨h.1,h.2.2.2.2.1.differentiableAt.congr_of_eventuallyEq h.2.1⟩
  have j := d.self_of_nhds.2.2.2.congr_of_eventuallyEq r
  exact ⟨⟨w,j.differentiableAt⟩,rfl,e.self_of_nhds,q.self_of_nhds,r.self_of_nhds,
    by rw [iteratedDeriv_succ,j.deriv]⟩

theorem Four.mul (h : Four f a u v w s t) (k : Four g a U V W S T) :
    Four (f*g) a (u*U) (v*U+u*V) (w*U+2*v*V+u*W)
      (s*U+3*w*V+3*v*W+u*S) (t*U+4*s*V+6*w*W+4*v*S+u*T) := by
  obtain ⟨p,p₀,p₁,p₂,p₃,p₄⟩ := h
  obtain ⟨q,q₀,q₁,q₂,q₃,q₄⟩ := k
  have e (i : ℕ) (hi : i ≤ 4) := (productJet (orderDown p hi) (orderDown q hi)).2
  refine ⟨(productJet p q).1,by simp [p₀,q₀],?_⟩
  have h₁ := e 1 (by decide)
  have h₂ := e 2 (by decide)
  have h₃ := e 3 (by decide)
  have h₄ := e 4 (by decide)
  norm_num [convolution,jet,sum_range_succ,Nat.factorial,p₀,p₁,p₂,p₃,p₄,
    q₀,q₁,q₂,q₃,q₄,← iteratedDeriv_one] at h₁ h₂ h₃ h₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Four.onePlus (h : Four f a 0 v w s t) :
    Four (fun x => 1+f x) a 1 v w s t := by
  have lift (n : ℕ) (y : ℝ) (p : p082_l40 n f y) :
      p082_l40 n (fun x => 1+f x) y := by
    induction n generalizing y with
    | zero => trivial
    | succ n ih =>
      refine ⟨p.1.mono fun _ q => ih _ q,?_⟩
      cases n with
      | zero => simpa using (pointFirst p).const_add 1
      | succ n =>
        rw [show iteratedDeriv (n+1) (fun x => 1+f x) = iteratedDeriv (n+1) f from
          funext fun _ => iteratedDeriv_const_add (by omega) 1]
        exact p.2
  exact ⟨lift 4 a h.1,by simp [h.2.1],
    (iteratedDeriv_const_add (by decide : 0 < 1) 1).trans h.2.2.1,
    (iteratedDeriv_const_add (by decide : 0 < 2) 1).trans h.2.2.2.1,
    (iteratedDeriv_const_add (by decide : 0 < 3) 1).trans h.2.2.2.2.1,
    (iteratedDeriv_const_add (by decide : 0 < 4) 1).trans h.2.2.2.2.2⟩

theorem Four.unitInv (h : Four f a 1 v w s t) :
    Four (fun x => (f x)⁻¹) a 1 (-v) (2*v^2-w) (-6*v^3+6*v*w-s)
      (24*v^4-36*v^2*w+6*w^2+8*v*s-t) := by
  obtain ⟨p,p₀,p₁,p₂,p₃,p₄⟩ := h
  let D := fun x => 1-p108_l19 f 4 a x
  have d : Four D a 0 (-v) (-w) (-s) (-t) := by
    have u : ContDiff ℝ (4 : ℕ) D := by
      unfold D
      rw [(p108_l27 ..).1]
      unfold p107_l35; fun_prop
    have z (j : ℕ) (l : 0 < j) (r : j ≤ 4) :
        iteratedDeriv j D a = -iteratedDeriv j f a := by
      unfold D
      rw [iteratedDeriv_const_sub l,iteratedDeriv_neg,(p108_l27 ..).2.1 j r]
    exact ⟨pointOfTower (contDiff_nat_iff_iteratedDeriv.mp u).2,by simp [D,p108_l19,p₀],
      (z 1 (by decide) (by decide)).trans (congrArg Neg.neg p₁),
      (z 2 (by decide) (by decide)).trans (congrArg Neg.neg p₂),
      (z 3 (by decide) (by decide)).trans (congrArg Neg.neg p₃),
      (z 4 (by decide) (by decide)).trans (congrArg Neg.neg p₄)⟩
  have step {g : ℝ → ℝ} {b c e k : ℝ} (r : Four g a 1 b c e k) :
      Four (fun x => 1+D x*g x) a 1 (-v) (-w-2*v*b)
        (-s-3*w*b-3*v*c) (-t-4*s*b-6*w*c-4*v*e) := by
    apply Four.onePlus (f := D*g)
    convert d.mul r using 1 <;> ring
  let G := fun x => ∑ j ∈ range 5, D x ^ j
  have q : Four G a 1 (-v) (2*v^2-w) (-6*v^3+6*v*w-s)
      (24*v^4-36*v^2*w+6*w^2+8*v*s-t) := by
    convert step (step (step d.onePlus)) using 1
    all_goals first | (funext x; simp only [G,sum_range_succ]; ring) | ring
  have z (j : ℕ) (m : j ≤ 4) :
      iteratedDeriv j (fun x => (f x)⁻¹) a = iteratedDeriv j G a := by
    rw [← (p108_l27 (fun x => (f x)⁻¹) 4 a).2.1 j m,
      exercise_2_5_12_a_corrected p p₀]
    exact (p108_l27 G 4 a).2.1 j m
  exact ⟨reciprocalPoint p (by simp [p₀]),by simp [p₀],
    (z 1 (by decide)).trans q.2.2.1,(z 2 (by decide)).trans q.2.2.2.1,
    (z 3 (by decide)).trans q.2.2.2.2.1,(z 4 (by decide)).trans q.2.2.2.2.2⟩

theorem sinFour (x : ℝ) : Four sin x (sin x) (cos x) (-sin x) (-cos x) (sin x) := by
  apply Four.ofTower cos (fun t => -sin t) (fun t => -cos t) sin
  exact Eventually.of_forall fun y => ⟨hasDerivAt_sin y,hasDerivAt_cos y,
    (hasDerivAt_sin y).neg,by simpa using! (hasDerivAt_cos y).neg⟩

theorem cosFour (x : ℝ) : Four cos x (cos x) (-sin x) (-cos x) (sin x) (cos x) := by
  apply Four.ofTower (fun t => -sin t) (fun t => -cos t) sin cos
  exact Eventually.of_forall fun y => ⟨hasDerivAt_cos y,(hasDerivAt_sin y).neg,
    by simpa using! (hasDerivAt_cos y).neg,hasDerivAt_sin y⟩

theorem logFour : Four log 1 0 1 (-1) 2 (-6) := by
  refine ⟨logPoint _ one_pos,log_one,?_,?_,?_,?_⟩
  · simpa using (logTower 0 zero_lt_one).1
  · norm_num [(logTower 1 zero_lt_one).1]
  · norm_num [(logTower 2 zero_lt_one).1,Nat.factorial]
  · norm_num [(logTower 3 zero_lt_one).1,Nat.factorial]

-- @118:33-34 ProductExponentialSine
theorem exercise_2_5_10_b_i : Four (fun x => exp x*sin x) 0 0 1 2 2 0 := by
  have p : Four exp 0 1 1 1 1 1 :=
    ⟨expPoint 4 0,by simp [expTower]⟩
  convert! p.mul (sinFour 0) using 1 <;> norm_num

-- @118:35-36 ProductCosineLogarithm
theorem exercise_2_5_10_b_ii :
    Four (fun x => cos (π*x/2)*log x) 1 0 0 (-π) (3*π/2) (-4*π+π^3/2) := by
  let b := π/2
  have h : Four (fun x => cos (b*x)) 1 (cos (b*1)) (-b*sin (b*1))
      (-b^2*cos (b*1)) (b^3*sin (b*1)) (b^4*cos (b*1)) := by
    apply Four.ofTower (fun x => -b*sin (b*x)) (fun x => -b^2*cos (b*x))
      (fun x => b^3*sin (b*x)) (fun x => b^4*cos (b*x))
    refine Eventually.of_forall fun x => ?_
    have t := (hasDerivAt_id' x).const_mul b
    exact ⟨t.cos.congr_deriv (by ring),(t.sin.const_mul (-b)).congr_deriv (by ring),
      (t.cos.const_mul (-b^2)).congr_deriv (by ring),(t.sin.const_mul (b^3)).congr_deriv (by ring)⟩
  rw [show (fun x => cos (π*x/2)*log x) = (fun x => cos (b*x))*log by
    funext x; simp only [b,Pi.mul_apply]; rw [show π*x/2 = π/2*x by ring]]
  convert h.mul logFour using 1 <;> simp [b] <;> ring

-- @118:37-38 ProductSquareCosine
theorem exercise_2_5_10_b_iii :
    Four (fun x => x^2*cos x) (π/2) 0 (-π^2/4) (-2*π) (-6+π^2/4) (4*π) := by
  have h : Four (fun y : ℝ => y^2) (π/2) ((π/2)^2) (2*(π/2)) 2 0 0 := by
    apply Four.ofTower (fun x => 2*x) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    exact Eventually.of_forall fun x => ⟨by simpa using hasDerivAt_pow 2 x,
      by simpa using (hasDerivAt_id' x).const_mul 2,hasDerivAt_const ..,hasDerivAt_const ..⟩
  convert! h.mul (cosFour (π/2)) using 1 <;> norm_num <;> ring

-- @118:39-40 ProductReciprocalExponential
theorem exercise_2_5_10_b_iv :
    Four (fun x => (1+x)⁻¹*exp (-x)) 0 1 (-2) 5 (-16) 65 := by
  have p : Four (fun x => 1+x) 0 1 1 0 0 0 := by
    have h := Four.ofTower (a := 0) (f := fun x => 1+x) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (Eventually.of_forall fun x => ⟨(hasDerivAt_id' x).const_add 1,
        hasDerivAt_const ..,hasDerivAt_const ..,hasDerivAt_const ..⟩)
    simpa using h
  have u (x : ℝ) : HasDerivAt (fun t => exp (-t)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have q := Four.ofTower (a := 0) (f := fun x => exp (-x))
    (fun x => -exp (-x)) (fun x => exp (-x)) (fun x => -exp (-x)) (fun x => exp (-x))
    (Eventually.of_forall fun x => ⟨u x,by simpa using! (u x).neg,u x,by simpa using! (u x).neg⟩)
  convert! p.unitInv.mul q using 1 <;> norm_num

-- @119:23-24 CosecantAtHalfPi
theorem exercise_2_5_12_b_i : Four (fun x => (sin x)⁻¹) (π/2) 1 0 1 0 5 := by
  have p := sinFour (π/2)
  norm_num at p
  convert p.unitInv using 1 <;> norm_num

-- @119:25-26 ReciprocalQuadraticAtZero
theorem exercise_2_5_12_b_ii :
    Four (fun x : ℝ => (1+x+x^2)⁻¹) 0 1 (-1) 0 6 (-24) := by
  have h := Four.ofTower (a := 0) (f := fun x => 1+x+x^2)
    (fun x => 1+2*x) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    (Eventually.of_forall fun x => ⟨by simpa using!
      ((hasDerivAt_id' x).const_add 1).add (hasDerivAt_pow 2 x),
      by simpa using ((hasDerivAt_id' x).const_mul 2).const_add 1,
      hasDerivAt_const ..,hasDerivAt_const ..⟩)
  norm_num at h
  convert h.unitInv using 1 <;> norm_num

-- @119:27-28 SecantAtQuarterPi
theorem exercise_2_5_12_b_iii :
    Four (fun x => (cos x)⁻¹) (π/4) (√2) (√2) (3*√2) (11*√2) (57*√2) := by
  have h := Four.ofTower (a := π/4) (f := fun x => √2*cos x)
    (fun x => √2 * -sin x) (fun x => √2 * -cos x) (fun x => √2*sin x) (fun x => √2*cos x)
    (Eventually.of_forall fun x => ⟨(hasDerivAt_cos x).const_mul _,
      (hasDerivAt_sin x).neg.const_mul _,by simpa using (hasDerivAt_cos x).neg.const_mul (√2),
      (hasDerivAt_sin x).const_mul _⟩)
  have e : √2*(√2/2) = 1 := by rw [← mul_div_assoc,mul_self_sqrt (by norm_num)]; norm_num
  simp only [cos_pi_div_four,sin_pi_div_four,mul_neg,e] at h
  have c := Four.ofTower (a := π/4) (f := fun _ => √2)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (Eventually.of_forall fun _ => ⟨hasDerivAt_const ..,hasDerivAt_const ..,
      hasDerivAt_const ..,hasDerivAt_const ..⟩)
  have q := c.mul h.unitInv
  rw [show (fun _ : ℝ => √2) * (fun x => (√2*cos x)⁻¹) =
      (fun x => (cos x)⁻¹) by funext x; simp [mul_inv_rev,mul_comm,mul_assoc,
        mul_left_comm,(show √2 ≠ 0 by positivity)]] at q
  convert q using 1 <;> ring

-- @119:29-30 ReciprocalShiftedLogarithm
theorem exercise_2_5_12_b_iv :
    Four (fun x => (1+log (1+x))⁻¹) 0 1 (-1) 3 (-14) 88 := by
  have h : Four (fun x => 1+log (1+x)) 0 1 1 (-1) 2 (-6) := by
    have u := Four.ofTower (a := 0) (f := fun x => 1+log (1+x)) (fun x => 1/(1+x))
      (fun x => -1/(1+x)^2) (fun x => 2/(1+x)^3) (fun x => -6/(1+x)^4)
    have v : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+x :=
      (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))
    have q := u (v.mono fun x hx => by
      have d := (hasDerivAt_id' x).const_add 1
      exact ⟨(d.log hx.ne').const_add _,
        ((hasDerivAt_const x (1:ℝ)).fun_div d hx.ne').congr_deriv (by ring),
        ((hasDerivAt_const x (-1:ℝ)).fun_div (d.pow 2) (pow_ne_zero _ hx.ne')).congr_deriv
          (by norm_num; field_simp <;> ring),
        ((hasDerivAt_const x (2:ℝ)).fun_div (d.pow 3) (pow_ne_zero _ hx.ne')).congr_deriv
          (by norm_num; field_simp <;> ring)⟩)
    simpa using q
  convert h.unitInv using 1 <;> norm_num

theorem Four.polynomial (h : Four f 0 u v w s t) (x : ℝ) :
    p108_l19 f 4 0 x = u + v*x + w*x^2/2 + s*x^3/6 + t*x^4/24 := by
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄⟩ := h
  rw [(p108_l27 ..).1]
  norm_num [p107_l35,jet,sum_range_succ,Nat.factorial,h₀,h₁,h₂,h₃,h₄,← iteratedDeriv_one]
  ring

-- @119:7-9 CosineOfSineAtZero
theorem exercise_2_5_11_b : Four (cos ∘ sin) 0 1 0 (-1) 0 5 := by
  have c := cosFour 0
  have s := sinFour 0
  have d : p082_l40 4 cos (sin 0) := by simpa using c.1
  obtain ⟨w,e⟩ := exercise_2_5_11_a d s.1
  rw [sin_zero] at e
  let G := p108_l19 cos 4 0 ∘ p108_l19 sin 4 0
  let q : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 2 then -1/2 else
    if j = 4 then 5/24 else 0
  have u : p082_l40 4 G 0 := by
    apply composedPoint _ (polynomialPoint ..)
    simp only [p108_l19,taylorWithinEval_self,sin_zero]
    exact polynomialPoint ..
  have r : Tendsto (fun x => (G x-p107_l35 q 4 0 x)/(x-0)^4) (𝓝[≠] 0) (𝓝 0) := by
    let R := fun x : ℝ => x^2 * (-1/24 + x^2/144 - x^4/1296 + x^6/31104)
    have v : ContinuousAt R 0 := by unfold R; fun_prop
    have t : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
      simpa [R] using continuousAt_iff_punctured_nhds.mp v
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [show G x = p108_l19 cos 4 0 (p108_l19 sin 4 0 x) from rfl,c.polynomial,s.polynomial]
    norm_num [q,p107_l35,sum_range_succ,R]
    field_simp; ring
  have z (j : ℕ) (h : j ≤ 4) : iteratedDeriv j (cos ∘ sin) 0 = q j * (j.factorial:ℝ) := by
    rw [← (p108_l27 (cos ∘ sin) 4 0).2.1 j h,e,(p108_l27 G 4 0).2.1 j h]
    exact (div_eq_iff (by positivity : (j.factorial:ℝ) ≠ 0)).mp
      (exercise_2_5_8_b (n := 3) u r j h).symm
  exact ⟨w,by simp,by simpa [q] using z 1 (by decide),
    by norm_num [z 2 (by decide),q,Nat.factorial],
    by norm_num [z 3 (by decide),q,Nat.factorial],
    by norm_num [z 4 (by decide),q,Nat.factorial]⟩

abbrev ProductExponentialSine := @exercise_2_5_10_b_i
abbrev ProductCosineLogarithm := @exercise_2_5_10_b_ii
abbrev ProductSquareCosine := @exercise_2_5_10_b_iii
abbrev ProductReciprocalExponential := @exercise_2_5_10_b_iv
abbrev CosecantAtHalfPi := @exercise_2_5_12_b_i
abbrev ReciprocalQuadraticAtZero := @exercise_2_5_12_b_ii
abbrev SecantAtQuarterPi := @exercise_2_5_12_b_iii
abbrev ReciprocalShiftedLogarithm := @exercise_2_5_12_b_iv
abbrev CosineOfSineAtZero := @exercise_2_5_11_b

end
end Trench.IntroductionToRealAnalysis.Chapter02
