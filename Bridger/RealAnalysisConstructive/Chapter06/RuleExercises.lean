import Bridger.RealAnalysisConstructive.Chapter06.Functions
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Roots

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05 Polynomial
variable {S T : Set ℝ} {f g h F G H : ℝ → ℝ} {a b c : ℝ}

theorem exercise_6_2_2_product (n : ℕ) :
    UD (fun x => x^(n+1)) (fun x => (n+1:ℝ)*x^n) (Icc a b) := by
  have D : UD (fun x => x) (fun _ => 1) (Icc a b) := by
    simpa using restrictD (exercise_6_1_1_b 1) (subset_univ (Icc a b))
  induction n with
  | zero => simpa using D
  | succ n ih =>
    apply replaceD (mulD ih D)
    · intro x _; dsimp only; rw [pow_succ _ (n+1)]
    · intro x _; push_cast; ring

theorem exercise_6_2_2_sum (P : ℝ[X]) :
    UD (fun x => P.eval x) (fun x => P.derivative.eval x) (Icc a b) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => simpa [derivative_add] using theorem_6_2_3_sum h k
  | monomial n r =>
    cases n with
    | zero => simpa [← C_mul_X_pow_eq_monomial] using
        restrictD (exercise_6_1_1_a r) (subset_univ (Icc a b))
    | succ n =>
      simpa [← C_mul_X_pow_eq_monomial,derivative_mul,derivative_X_pow,mul_assoc] using
        scaleD r (exercise_6_2_2_product (a := a) (b := b) n)

theorem exercise_6_2_2_div (P Q : ℝ[X]) (h : Away (fun x => Q.eval x) (Icc a b)) :
    UD (fun x => P.eval x/Q.eval x) (fun x =>
      (Q.eval x*P.derivative.eval x-P.eval x*Q.derivative.eval x)/Q.eval x^2) (Icc a b) := by
  have u := exercise_6_2_2_sum (a := a) (b := b) P
  have v := exercise_6_2_2_sum (a := a) (b := b) Q
  exact corollary_6_2_4 u v (compactBound (contUC (continuousD u))) h
    (compactBound (proposition_6_1_11 u)) (compactBound (proposition_6_1_11 v))

theorem exercise_6_2_3 (u : UD f F (Icc a b)) (v : UD g G (Icc a b)) (w : UD h H (Icc a b)) :
    UD (fun x => f x*g x*h x) (fun x => F x*g x*h x+f x*G x*h x+f x*g x*H x) (Icc a b) :=
  replaceD (mulD (mulD u v) w) (fun _ _ => rfl) (fun _ _ => by ring)

theorem exercise_6_2_4_a (p : 0 < a) :
    UD (fun x => x^(1/3:ℝ)) (fun x => (1/3)*x^(-2/3:ℝ)) (Icc a b) := by
  simpa only [show (1/3:ℝ)-1 = -2/3 by norm_num] using corollary_6_2_7 (b := b) p (1/3)

theorem exercise_6_2_4_b : UD (fun x => x*exp x) (fun x => (1+x)*exp x) (Icc a b) :=
  compactD (fun x _ => by simpa [add_mul,Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_exp x)) (by fun_prop)

theorem exercise_6_2_8_hint (n : ℕ) : Tendsto (fun x : ℝ => x^n*exp (-x)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n 1 one_pos

theorem exercise_6_2_8 (n : ℕ) (c : ℝ) : UD (fun x => x^n*exp (-x))
    (fun x => n*(x^(n-1)*exp (-x))-x^n*exp (-x)) (Ici c) := by
  apply smoothD ordConnected_Ici
  · intro x _
    apply ((hasDerivAt_pow n x).mul (hasDerivAt_id' x).neg.exp).congr_deriv
    simp only [Pi.neg_apply]
    ring
  · apply exercise_4_2_4 (L := 0) (fun _ _ _ _ => contUC (by fun_prop))
    simpa using ((exercise_6_2_8_hint (n-1)).const_mul (n:ℝ)).sub (exercise_6_2_8_hint n)

theorem exercise_6_2_4_c (c : ℝ) : UD (fun x => x*exp (-x)) (fun x => (1-x)*exp (-x)) (Ici c) := by
  simpa [sub_mul] using exercise_6_2_8 1 c

abbrev exercise_6_2_4_d_square := example_6_1_5
theorem exercise_6_2_4_d_cube : UD (fun x => x^3) (fun x => 3*x^2) (Icc a b) := by
  simpa using example_6_1_6 (a := a) (b := b) 3

theorem exercise_6_2_5_a (u : UD f F T) (v : UD g G S) (m : MapsTo g S T)
    (r : ∀ x ∈ S, f (g x) = x) {x : ℝ} (i : x ∈ S) (q : UniqueDiffWithinAt ℝ S x) :
    G x = 1/F (g x) := by
  have l := (withinD u (m i)).comp x (withinD v i) m
  have e : F (g x)*G x = 1 := UniqueDiffWithinAt.eq_deriv S q
    (l.congr (fun t j => (r t j).symm) (r x i).symm) (hasDerivWithinAt_id _ _)
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one e)).mpr (by rwa [mul_comm])

theorem exercise_6_2_5_b_sin (v : UC h S) (r : ∀ x ∈ S, sin (h x) = x) (k : Away cos (h '' S)) :
    UD h (fun x => 1/cos (h x)) S :=
  proposition_6_2_9 (restrictD summary_6_2_11_1 (subset_univ _)) v (mapsTo_image _ _) r k

theorem exercise_6_2_5_b_cos (v : UC h S) (r : ∀ x ∈ S, cos (h x) = x) (k : Away sin (h '' S)) :
    UD h (fun x => 1/ -sin (h x)) S :=
  proposition_6_2_9 (restrictD summary_6_2_11_2 (subset_univ _)) v (mapsTo_image _ _) r
    (by simpa [Away,definition_4_1_14] using k)

theorem exercise_6_2_5_b_tan (v : UC h S) (r : ∀ x ∈ S, tan (h x) = x) (k : Away cos (h '' S)) :
    UD h (fun x => 1/(1+x^2)) S := by
  have l (t) (j : t ∈ h '' S) : (1/cos t)^2 = 1+tan t^2 := by
    have := awayNe k j
    rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq t]
  apply replaceD (proposition_6_2_9 (summary_6_2_11_3 k) v (mapsTo_image _ _) r
    ⟨1/2,by norm_num,fun t j => by dsimp only; rw [l t j,abs_of_pos (by positivity)]; nlinarith [sq_nonneg (tan t)]⟩)
    (fun _ _ => rfl)
  intro x i; dsimp only; rw [l _ (mem_image_of_mem _ i),r x i]

def p213_l13 (f : ℝ → ℝ) (a k : ℝ) := ∀ x ∈ Icc (-a) a, f (-x) = k*f x

lemma crowdedSegment (p : a < b) : Crowded (Icc a b) := by
  intro x i d q
  rcases i.2.eq_or_lt with rfl|o
  · obtain ⟨y,l,k⟩ := exists_between (max_lt p (show x-d < x by linarith))
    exact ⟨y,⟨(le_max_left _ _).trans l.le,k.le⟩,k.ne,abs_lt.mpr
      ⟨by linarith [(max_lt_iff.mp l).2],by linarith⟩⟩
  · obtain ⟨y,l,k⟩ := exists_between (lt_min o (show x < x+d by linarith))
    exact ⟨y,⟨i.1.trans l.le,(lt_min_iff.mp k).1.le⟩,l.ne',abs_lt.mpr
      ⟨by linarith,by linarith [(lt_min_iff.mp k).2]⟩⟩

theorem exercise_6_2_6_b (p : 0 < a) (u : UD f F (Icc (-a) a)) {k : ℝ} (v : p213_l13 f a k) :
    p213_l13 F a (-k) := by
  have m : MapsTo (fun x => -x) (Icc (-a) a) (Icc (-a) a) :=
    fun _ i => ⟨by linarith [i.2],by linarith [i.1]⟩
  have r : UD (fun x => f (-x)) (fun x => -F (-x)) (Icc (-a) a) := by
    intro e q
    obtain ⟨d,l,h⟩ := u e q
    refine ⟨d,l,fun x i y j n t => ?_⟩
    have w := h _ (m i) _ (m j) (by simpa using n) (by simpa [neg_add_eq_sub,abs_sub_comm] using t)
    rw [show dq (fun x => f (-x)) x y- -F (-x) = -(dq f (-x) (-y)-F (-x)) by
      unfold dq definition_6_1_1; rw [neg_sub_neg,← neg_sub y x,div_neg_eq_neg_div]; ring,abs_neg]
    exact w
  intro x i
  have h := proposition_6_1_10 (crowdedSegment (by linarith : -a < a))
    (replaceD r (show EqOn _ (fun x => k*f x) _ from fun _ j => v _ j) (fun _ _ => rfl))
    (scaleD k u) i
  linarith

theorem exercise_6_2_6_a (p : 0 < a) (u : UD f F (Icc (-a) a)) (v : p213_l13 f a 1) : F 0 = 0 := by
  have h := exercise_6_2_6_b p u v 0 ⟨by linarith,p.le⟩
  rw [neg_zero] at h; linarith

theorem exercise_6_2_7_hint (u : UD f F (Ioo a b)) (i : c ∈ Ioo a b) (p : 0 < f c) :
    Tendsto (fun n : ℕ => log (f (c+1/(n:ℝ))/f c)*(1/(n:ℝ))) atTop (𝓝 0) := by
  have l := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have k := (continuousD u).continuousAt (isOpen_Ioo.mem_nhds i)
  have H : Tendsto (fun n : ℕ => f (c+1/(n:ℝ))/f c) atTop (𝓝 1) := by
    simpa [p.ne'] using (k.tendsto.comp (show Tendsto (fun n : ℕ => c+1/(n:ℝ)) atTop (𝓝 c)
      by simpa using l.const_add c)).div_const (f c)
  simpa using (H.log one_ne_zero).mul l

theorem exercise_6_2_7 (u : UD f F (Ioo a b)) (i : c ∈ Ioo a b) (p : 0 < f c) :
    Tendsto (fun n : ℕ => (f (c+1/(n:ℝ))/f c)^(1/(n:ℝ))) atTop (𝓝 1) := by
  have L := (exercise_6_2_7_hint u i p).exp
  rw [← Real.exp_eq_exp_ℝ,exp_zero] at L
  have k := (continuousD u).continuousAt (isOpen_Ioo.mem_nhds i)
  have l : Tendsto (fun n : ℕ => c+1/(n:ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
  apply L.congr'
  filter_upwards [(k.tendsto.comp l).eventually (lt_mem_nhds p)] with n h
  exact (rpow_def_of_pos (div_pos h p) _).symm

theorem exercise_6_2_9_hint (P : ℝ[X]) (p : P ≠ 0) :
    ∃ n : ℕ, ∃ R : ℝ[X], P = X^n*R ∧ R.eval 0 ≠ 0 := by
  by_cases z : P.eval 0 = 0
  · obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr (show P.coeff 0 = 0 by simpa [coeff_zero_eq_eval_zero] using z)
    have q := right_ne_zero_of_mul p
    obtain ⟨n,R,e,h⟩ := exercise_6_2_9_hint Q q
    exact ⟨n+1,R,by rw [e,pow_succ']; ring,h⟩
  · exact ⟨0,P,by simp,z⟩
termination_by P.natDegree
decreasing_by rw [show P = X*Q by assumption,natDegree_mul X_ne_zero q,natDegree_X]; omega

lemma eulerFactor (n : ℕ) (P : ℝ[X]) :
    X * derivative (X^n*P) = X^n*((n:ℝ[X])*P+X*derivative P) := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_mul,derivative_X_pow,Nat.add_sub_cancel]; simp [map_add]; ring

theorem exercise_6_2_9 (P Q : ℝ[X]) (T : Set ℝ) (t : T.Infinite)
    (q : ∀ x ∈ T, Q.eval x ≠ 0) (z : ∀ x ∈ T, x ≠ 0) :
    ¬ ∀ x ∈ T, HasDerivAt (fun y => P.eval y/Q.eval y) (1/x) x := by
  intro u
  have D : X*derivative P*Q-P*(X*derivative Q) = Q^2 := by
    apply eq_of_infinite_eval_eq
    apply t.mono
    intro x i
    have l := ((P.hasDerivAt x).div (Q.hasDerivAt x) (q x i)).unique (u x i)
    rw [div_eq_div_iff (pow_ne_zero _ (q x i)) (z x i)] at l
    simp only [mem_setOf_eq,eval_sub,eval_mul,eval_X,eval_pow]; linarith
  obtain ⟨x,i⟩ := t.nonempty
  have Q0 : Q ≠ 0 := fun h => q x i (by simp [h])
  have P0 : P ≠ 0 := by rintro rfl; simp [Q0] at D; exact pow_ne_zero 2 Q0 D.symm
  obtain ⟨m,A,rfl,H⟩ := exercise_6_2_9_hint P P0
  obtain ⟨n,B,rfl,K⟩ := exercise_6_2_9_hint Q Q0
  rw [eulerFactor,eulerFactor] at D
  let R := ((m:ℝ[X])*A+X*derivative A)*B-A*((n:ℝ[X])*B+X*derivative B)
  have E : X^m*R = X^n*B^2 := by
    apply mul_left_cancel₀ (pow_ne_zero n X_ne_zero)
    unfold R; linear_combination D
  have V : R.eval 0 = ((m:ℝ)-n)*A.eval 0*B.eval 0 := by simp [R]; ring
  rcases le_or_gt n m with h|h
  · have e : X^(m-n)*R = B^2 := by
      apply mul_left_cancel₀ (pow_ne_zero n X_ne_zero)
      rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le h]
    have w := congrArg (eval (0:ℝ)) e
    rcases h.eq_or_lt with rfl|h
    · simp [V,K] at w; exact pow_ne_zero 2 K w.symm
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h),K] at w; exact pow_ne_zero 2 K w.symm
  · have e : R = X^(n-m)*B^2 := by
      apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
      rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]
    have w := congrArg (eval (0:ℝ)) e
    have l : (m:ℝ) ≠ n := by exact_mod_cast h.ne
    simp [V,zero_pow (Nat.sub_ne_zero_of_lt h),H,K,sub_ne_zero.mpr l] at w

abbrev ProductOnlyPowers := @exercise_6_2_2_product
abbrev PolynomialRule := @exercise_6_2_2_sum
abbrev RationalRule := @exercise_6_2_2_div
abbrev ThreeFactorRule := @exercise_6_2_3
abbrev CubeRootRegion := @exercise_6_2_4_a
abbrev ExponentialMoment := @exercise_6_2_4_b
abbrev PolynomialTail := @exercise_6_2_8_hint
abbrev DecayingMoments := @exercise_6_2_8
abbrev NegativeExponentialMoment := @exercise_6_2_4_c
abbrev SquareRegion := @exercise_6_2_4_d_square
abbrev CubeRegion := @exercise_6_2_4_d_cube
abbrev ChainInverseFormula := @exercise_6_2_5_a
abbrev InverseSineBranch := @exercise_6_2_5_b_sin
abbrev InverseCosineBranch := @exercise_6_2_5_b_cos
abbrev InverseTangentBranch := @exercise_6_2_5_b_tan
abbrev ReflectionParity := @p213_l13
abbrev ParityReversal := @exercise_6_2_6_b
abbrev EvenCenterSlope := @exercise_6_2_6_a
abbrev RootLimitLog := @exercise_6_2_7_hint
abbrev PrintedRootLimit := @exercise_6_2_7
abbrev ExtractOriginPower := @exercise_6_2_9_hint
abbrev NoRationalLogPrimitive := @exercise_6_2_9

end
end Bridger.RealAnalysisConstructive.Chapter06
