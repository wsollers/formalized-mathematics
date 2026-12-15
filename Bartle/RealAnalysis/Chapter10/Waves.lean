import Bartle.RealAnalysis.Chapter10.Abel

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b r : ℝ} {f g : ℝ → ℝ}

theorem powerParts (p : 0 < r) (i : 0 < a) (j : a < b) :
    HasG (fun x => sin x*x^(-r)) a b (-cos b*b^(-r)+cos a*a^(-r)-
      GI (fun x => r*cos x*x^(-r-1)) a b) := by
  have D : Relative (fun x => -cos x) sin (Icc a b) := fun x _ => by simpa [Pi.neg_def] using ((hasDerivAt_cos x).neg.hasDerivWithinAt (s := Icc a b))
  have H : Relative (fun x => x^(-r)) (fun x => -r*x^(-r-1)) (Icc a b) :=
    fun x k => (hasDerivAt_rpow_const (.inl (i.trans_le k.1).ne')).hasDerivWithinAt
  have G : G (fun x => r*cos x*x^(-r-1)) a b := p289_l36 j (.inr (.inl
    ((continuousOn_const.mul continuous_cos.continuousOn).mul (continuousOn_id.rpow_const
      fun x k => .inl (i.trans_le k.1).ne'))))
  have R := (G.val j.le).congr (g := fun x => -cos x*(-r*x^(-r-1))) (by intro; intro; ring)
  have J :=  (theorem_10_1_15 j D H).2 ⟨_,R⟩
  rw [R.val j.le] at J; convert! J using 1 <;> ring

theorem partsTail (p : 0 < r) : Ray (fun x => sin x*x^(-r)) 1 := by
  have A : RayLeb (fun x => r*cos x*x^(-r-1)) 1 := by
    apply rayCompare (by fun_prop) (rayBridge.mpr ((integrableOn_Ioi_rpow_of_lt
      (by linarith : -r-1 < -1) zero_lt_one).const_mul r))
    intro x j; have z := zero_lt_one.trans j
    rw [abs_mul,abs_mul,abs_of_pos p,abs_of_nonneg (rpow_nonneg z.le _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.le (abs_cos_le_one _)) (by positivity)
  obtain ⟨L,h⟩ := A.1
  have Y : Tendsto (fun x : ℝ => -cos x*x^(-r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_rpow_neg_atTop p); filter_upwards [eventually_gt_atTop (0:ℝ)] with x j
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (rpow_nonneg j.le _)]
    exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)
  refine ⟨_,theorem_10_3_2.mpr ⟨fun x i => ⟨_,powerParts p zero_lt_one i⟩,
    ((Y.add_const (cos 1*(1:ℝ)^(-r))).sub (theorem_10_3_2.mp h).2).congr' ?_⟩⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x i; exact ((powerParts p zero_lt_one i).val i.le).symm

theorem p309_l25 (i : 0 < a) (j : a < b) : GI sinc 0 b-GI sinc 0 a =
    -cos b/b+cos a/a-GI (fun x => cos x/x^2) a b := by
  have A := powerParts zero_lt_one i j
  have B := A.congr (g := sinc) (fun _ k => sincEq (i.trans_le k.1))
  rw [((exercise_10_3_18_a.prefix _ (i.trans j)).increment i.le j.le le_rfl).val j.le |>.symm,B.val j.le]
  have E : (fun x : ℝ => 1*cos x*x^(-(1:ℝ)-1)) = fun x => cos x/x^2 := by
    funext t; rw [one_mul,show -(1:ℝ)-1 = -↑(2:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv]
  rw [E,rpow_neg i.le,rpow_neg (i.trans j).le]; simp [div_eq_mul_inv]

theorem example_10_3_4_d : Continuous sinc ∧ Ray sinc 0 := by
  refine ⟨continuous_sinc,(splitRay zero_lt_one).mpr ⟨exercise_10_3_18_a.prefix _ zero_lt_one,?_⟩⟩
  exact (partsTail zero_lt_one).congr fun _ j => sincEq (zero_lt_one.trans_le j)

theorem hint_10_3_13_a (n : ℕ) {x : ℝ} (i : x ∈ Icc (n*π+π/4) (n*π+3*π/4)) :
    1/√2 ≤ |sin x| ∧ (1:ℝ)/2 < 1/√2 ∧ 1/((n+1:ℝ)*π) < 1/x := by
  have p := pi_pos; have q : 0 ≤ n*π := by positivity
  have S : 1/√2 = sin (π/4) := by rw [sin_pi_div_four]; field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have H : (1:ℝ)/2 < 1/√2 := by rw [S,sin_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  refine ⟨?_,H,one_div_lt_one_div_of_lt (by linarith [i.1]) (by linarith [i.2])⟩
  rw [show sin x = (-1:ℝ)^n*sin (x-n*π) by rw [← sin_add_nat_mul_pi,sub_add_cancel],abs_mul,abs_pow,S]; simp only [abs_neg,abs_one,one_pow,one_mul]
  apply le_trans _ (le_abs_self _)
  rcases le_total (x-n*π) (π/2) with z|z
  · apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [i.1]
  rw [← sin_pi_sub (x-n*π)]; apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [i.2]

theorem exercise_10_3_13_a (n : ℕ) : 1/(4*(n+1:ℝ)) < GI (fun x => |sinc x|) (n*π) ((n+1:ℝ)*π) := by
  let a := n*π; let b := (n+1:ℝ)*π
  have p : a < b := by unfold a b; linarith [pi_pos]
  have q : 0 < b := by unfold b; positivity
  have H : G (fun t => |sinc t|) a b := p289_l36 p (.inr (.inl continuous_sinc.abs.continuousOn))
  have J := interiorFTC (F := fun x => -cos x) (f := sin) p (by fun_prop) (fun t _ => by simpa [Pi.neg_def] using (hasDerivAt_cos t).neg)
  have B := absBound p.le (show G (fun x => 1/b*sin x) a b from ⟨_,J.scale (1/b)⟩) H (by
    intro t i; rw [abs_mul,abs_of_pos (one_div_pos.mpr q)]
    by_cases z : t = 0
    · simp [z]
    have h : 0 < t := lt_of_le_of_ne ((show 0 ≤ a by unfold a; positivity).trans i.1) (Ne.symm z)
    rw [sinc_of_ne_zero z,abs_div,abs_of_pos h,mul_comm]; simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h i.2) (abs_nonneg _))
  rw [(J.scale (1/b)).val p.le,abs_mul,abs_of_pos (one_div_pos.mpr q)] at B
  have E : |-cos b- -cos a| = 2 := by
    unfold a b; rw [show (n+1:ℝ)*π=π+n*π by ring,cos_add_nat_mul_pi,cos_nat_mul_pi,cos_pi]
    rw [show -((-1:ℝ)^n * -1) - -((-1:ℝ)^n) = 2*(-1:ℝ)^n by ring,abs_mul,abs_pow]; norm_num
  rw [E] at B; apply lt_of_lt_of_le _ B; unfold b; field_simp; nlinarith [pi_lt_four,Nat.cast_nonneg (α := ℝ) n]

theorem hint_10_3_13_b (n : ℕ) (h : (n:ℝ)*π ≤ b) :
    (∑ k ∈ Finset.range n, (1/(k+1:ℝ)))/4 ≤ GI (fun t => |sinc t|) 0 b := by
  have H {x : ℝ} (q : 0 ≤ x) : G (fun t => |sinc t|) 0 x := by
    rcases q.eq_or_lt with rfl|q; exact ⟨_,selfG _ _⟩; exact p289_l36 q (.inr (.inl continuous_sinc.abs.continuousOn))
  induction n generalizing b with
  | zero => simpa using (H (by simpa using h : 0 ≤ b)).pos (by simpa using h) (fun _ _ => abs_nonneg _)
  | succ n ih =>
    push_cast at h; have q : 0 ≤ (n:ℝ)*π := by positivity
    have r : n*π ≤ (n+1:ℝ)*π := by linarith [pi_pos]
    have A := H (q.trans (r.trans h)); have B := A.inc (fun _ _ => abs_nonneg _) ⟨q.trans r,h⟩ ⟨q.trans (r.trans h),le_rfl⟩ h
    rw [Finset.sum_range_succ,add_div]; apply le_trans _ B
    rw [(A.subinterval le_rfl (q.trans r) h).cut q r]
    exact add_le_add (ih le_rfl) (by simpa [div_eq_mul_inv,mul_comm] using (exercise_10_3_13_a n).le)

theorem exercise_10_3_13_b : ¬ Ray (fun x => |sinc x|) 0 ∧ ¬ RayLeb sinc 0 := by
  suffices h : ¬ Ray (fun x => |sinc x|) 0 from ⟨h,fun k => h k.2⟩
  intro h
  obtain ⟨B,k⟩ := (exercise_10_3_4 exercise_10_3_18_a.prefix h.prefix).mp ⟨exercise_10_3_18_a,h⟩
  obtain ⟨n,i⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (4*B))).exists
  linarith [hint_10_3_13_b n le_rfl,(le_abs_self _).trans (k (n*π) (by positivity))]

theorem exercise_10_3_14 : Ray (fun t => 1/√t*sin t) 0 := by
  refine (splitRay zero_lt_one).mpr ⟨rootTrig continuous_sin abs_sin_le_one,(partsTail (by norm_num : (0:ℝ)<1/2)).congr ?_⟩
  intro x i; dsimp only; rw [rootFactor (zero_lt_one.trans_le i),mul_comm]

theorem squareSub (h : Ray f 0) (C : ∀ x > 0, ContinuousAt f x) (z : ∀ x ≥ 0, f (x^2)*(2*x) = 2*g x) : Ray g 0 := by
  obtain ⟨L,k⟩ := h; obtain ⟨H,T⟩ := theorem_10_3_2.mp k
  have W (b : ℝ) (i : 0 < b) : HasG g 0 b (GI f 0 (b^2)/2) := by
    have p : 0 < b^2 := by positivity
    have V := theorem_10_1_12 (E := {0}) (U := ∅) (φ := fun t => t^2) (v := fun t => 2*t) i
      (theorem_10_1_11_a p (H _ p)) (by fun_prop) (by intro t j; exact ⟨sq_nonneg _,pow_le_pow_left₀ j.1 j.2 _⟩)
      (fun x j n => theorem_10_1_11_c (H _ p) j (C _ (lt_of_le_of_ne j.1 (Ne.symm n))).continuousWithinAt)
      (fun t _ _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 b)) (by
        apply (countable_singleton (0:ℝ)).mono
        intro t ht; rcases ht with h|h
        · simpa using h.2
        exact h.elim)
    convert! (V.2.1.scale (1/2)).congr (g := g) (fun x j => by dsimp only; rw [z _ j.1]; ring) using 1; simp; ring
  exact ⟨L/2,theorem_10_3_2.mpr ⟨fun _ i => ⟨_,W _ i⟩,((T.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).div_const 2).congr'
    ((eventually_gt_atTop 0).mono fun _ i => ((W _ i).val i.le).symm)⟩⟩

theorem exercise_10_3_15 : Ray (fun t => sin (t^2)) 0 := by
  apply squareSub exercise_10_3_14 (by intro x i; fun_prop (disch := first | positivity | intro x; positivity))
  intro x i; rw [sqrt_sq i]; rcases i.eq_or_lt with rfl|i; simp; field_simp

theorem exercise_10_3_19 : Ray (fun t => √t*sin (t^2)) 0 ∧ ∀ B K : ℝ, ∃ x > K, B < √x*sin (x^2) := by
  constructor
  · have H : Ray (fun x => sin x*x^(-(1/4:ℝ))) 0 := by
      apply (splitRay zero_lt_one).mpr; refine ⟨(dominated (by fun_prop) rootL ?_).1,
        inversePowerTail (by norm_num) (sineControl 1).1 (sineControl 1).2⟩
      intro t i; rw [abs_mul,abs_of_nonneg (rpow_nonneg i.1.le _),← rootFactor i.1]
      exact (mul_le_of_le_one_left (rpow_nonneg i.1.le (-(1/4:ℝ))) (abs_sin_le_one t)).trans (rpow_le_rpow_of_exponent_ge i.1 i.2.le (by norm_num))
    apply squareSub (g := fun t => √t*sin (t^2)) H (fun x i => continuous_sin.continuousAt.mul (continuousAt_id.rpow_const (.inl i.ne')))
    intro t i; rcases i.eq_or_lt with rfl|i
    · simp
    have E : (t^2)^(-(1/4:ℝ))*t = √t := by
      rw [← rpow_natCast_mul i.le,← rpow_add_one i.ne',sqrt_eq_rpow]; norm_num
    linarith [congrArg (fun z => sin (t^2)*z) E]
  intro B K
  have V := tendsto_natCast_atTop_atTop.atTop_mul_const (show (0:ℝ)<2*π by positivity)
  have T := tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ (π/2) V)
  obtain ⟨n,i,j⟩ := ((T.eventually (eventually_gt_atTop K)).and ((tendsto_sqrt_atTop.comp T).eventually (eventually_gt_atTop B))).exists
  exact ⟨_,i,by simp only [Function.comp_apply] at *; rw [sq_sqrt (by positivity),sin_add_nat_mul_two_pi,sin_pi_div_two,mul_one]; exact j⟩

abbrev ConditionalDirichletIntegral := @example_10_3_4_d
abbrev SincTailByParts := @p309_l25
abbrev SincLobeLowerBound := @exercise_10_3_13_a
abbrev SincNotAbsolutelyIntegrable := @exercise_10_3_13_b
abbrev RootSineByParts := @exercise_10_3_14
abbrev FresnelBySubstitution := @exercise_10_3_15
abbrev GrowingFresnelAmplitude := @exercise_10_3_19
abbrev MiddleHalfSineBound := @hint_10_3_13_a
abbrev HarmonicSincPrefixes := @hint_10_3_13_b

end
end Bartle.RealAnalysis.Chapter10
