import Bartle.RealAnalysis.Chapter10.RayTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {s b r a L : ℝ} {f g : ℝ → ℝ}

theorem rayNonneg (h : HasRay f a L) (z : ∀ x ≥ a, 0 ≤ f x) : RayLeb f a := by
  refine ⟨⟨_,h⟩,L,fun e p => ?_⟩; obtain ⟨δ,d,i,j,U⟩ := h e p
  refine ⟨δ,d,i,j,fun x P k => ?_⟩
  have E : S (fun x => |f x|) P = S f P := by
    unfold S; congr 1; apply List.map_congr_left; intro I m; dsimp only; rw [abs_of_nonneg (z _ (tagIn k.1 m).1)]
  rw [E]; exact U x P k

theorem expTail (p : 0 < s) : Tendsto (fun x => exp (-s*x)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const p)).congr fun x => by simp [mul_comm])

theorem expD (p : 0 < s) (x : ℝ) : HasDerivAt (fun t => -exp (-s*t)/s) (exp (-s*x)) x := by
  convert! (((hasDerivAt_id' x).const_mul (-s)).exp.neg.div_const s) using 1; field_simp

theorem hint_10_3_9_a (p : 0 < s) (i : 0 < b) : HasG (fun x => exp (-s*x)) 0 b ((1-exp (-s*b))/s) := by
  convert! interiorFTC i (F := fun x => -exp (-s*x)/s) (by fun_prop) (fun x _ => expD p x) using 1
  simp; ring

theorem exercise_10_3_9_a (p : 0 < s) : RayLeb (fun x => exp (-s*x)) 0 ∧ HasRay (fun x => exp (-s*x)) 0 (1/s) := by
  have H : HasRay (fun x => exp (-s*x)) 0 (1/s) := by
    apply theorem_10_3_2.mpr; refine ⟨fun _ i => ⟨_,hint_10_3_9_a p i⟩,?_⟩
    have A := ((expTail p).const_sub 1).div_const s; rw [sub_zero] at A
    exact A.congr' ((eventually_gt_atTop 0).mono fun x i => ((hint_10_3_9_a p i).val i.le).symm)
  exact ⟨rayNonneg H (fun x _ => (exp_pos _).le),H⟩

theorem exercise_10_3_9_b (p : 0 < s) : HasRay (fun x => exp (-s*x)) 0 (1/s) := by
  simpa [one_div, neg_div] using theorem_10_3_5 (a := 0) countable_empty (F := fun x => -exp (-s*x)/s)
    (by fun_prop) ((expTail p).neg.div_const s) (fun x _ _ => expD p x)

theorem momentStep (p : 0 < s) (n : ℕ) (i : 0 < b) :
    HasG (fun x => x^(n+1)*exp (-s*x)) 0 b
      (-b^(n+1)*exp (-s*b)/s+((n:ℝ)+1)/s*GI (fun x => x^n*exp (-s*x)) 0 b) := by
  let H (x : ℝ) := x^(n+1)
  have D : Relative H (fun x => (n+1:ℝ)*x^n) (Icc 0 b) := fun x _ => by
    simpa [H,Pi.pow_def] using (hasDerivAt_pow (n+1) x).hasDerivWithinAt (s := Icc 0 b)
  have W : G (fun x => exp (-s*x)*H x) 0 b := p289_l36 i (.inr (.inl (by unfold H; fun_prop)))
  have Y := theorem_10_1_15 i D (F := H) (H := fun x => -exp (-s*x)/s) (g := fun x => exp (-s*x))
    (fun x _ => (expD p x).hasDerivWithinAt)
  have Z : G (fun x => H x*exp (-s*x)) 0 b := W.congr (fun _ _ => mul_comm ..)
  have U := Y.2 Z
  have V : G (fun x => x^n*exp (-s*x)) 0 b := p289_l36 i (.inr (.inl (by fun_prop)))
  have A := (((V.val i.le).scale (-(n+1:ℝ)/s)).congr (g := fun x => (n+1:ℝ)*x^n*(-exp (-s*x)/s))
    (fun _ _ => by ring)).val i.le
  have B := U.val i.le; rw [A] at B; unfold H at B Z; simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero] at B
  convert! Z.val i.le using 1; linear_combination -B

theorem exercise_10_3_11 (p : 0 < s) (n : ℕ) : HasRay (fun x => x^n*exp (-s*x)) 0 (n.factorial/s^(n+1)) := by
  induction n with
  | zero => simpa using exercise_10_3_9_b p
  | succ n ih =>
    apply theorem_10_3_2.mpr; refine ⟨fun _ i => ⟨_,momentStep p n i⟩,?_⟩
    have A : Tendsto (fun x : ℝ => -x^(n+1)*exp (-s*x)/s) atTop (𝓝 0) := by
      simpa only [rpow_natCast,neg_mul, neg_zero, zero_div] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(n+1:ℕ)) s p).neg.div_const s)
    have V := A.add ((theorem_10_3_2.mp ih).2.const_mul (((n:ℝ)+1)/s))
    convert! V.congr' (f₂ := GI (fun x => x^(n+1)*exp (-s*x)) 0)
      ((eventually_gt_atTop 0).mono fun x i => ((momentStep p n i).val i.le).symm) using 2
    rw [Nat.factorial_succ,pow_succ s (n+1)]; push_cast; ring

theorem exercise_10_3_10_a (p : 0 < s) : HasRay (fun x => x*exp (-s*x)) 0 (1/s^2) := by
  simpa using exercise_10_3_11 p 1

theorem exercise_10_3_10_b (p : 0 < s) : HasRay (fun x => x*exp (-s*x)) 0 (1/s^2) := by
  let F x := -(x*exp (-s*x))/s-exp (-s*x)/s^2
  have T : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s p).neg.div_const s).sub ((expTail p).div_const (s^2)))
  have A := theorem_10_3_5 (f := fun x => x*exp (-s*x)) (a := 0) countable_empty
    (show ContinuousOn F (Ici 0) by unfold F; fun_prop) T (by
      intro x _ _; have D := ((hasDerivAt_id' x).const_mul (-s)).exp
      convert! (((hasDerivAt_id' x).mul D).neg.div_const s).sub (D.div_const (s^2)) using 1; field_simp; ring)
  simpa [F] using A

theorem hint_10_3_12_a (h : exp 1 ≤ a) : 1/a ≤ log a/a :=
  div_le_div_of_nonneg_right (by simpa using log_le_log (exp_pos _) h) ((exp_pos _).le.trans h)

theorem exercise_10_3_12_a : ¬ Ray (fun x => x⁻¹*log x) 1 := by
  rintro ⟨L,h⟩
  have H (b : ℝ) (i : 1 < b) : HasG (fun t => t⁻¹*log t) 1 b ((log b)^2/2) := by
    convert! interiorFTC (F := fun t => (log t)^2/2) (f := fun t => t⁻¹*log t) i
      ((((continuousOn_id.log fun x j => (zero_lt_one.trans_le j.1).ne').pow 2).div_const 2)) (by
        intro t j; convert! ((hasDerivAt_log (zero_lt_one.trans j.1).ne').pow 2).div_const 2 using 1; ring) using 1 <;> norm_num
  have T : Tendsto (fun t => (log t)^2/2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_log_atTop).atTop_div_const (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop T _ ((theorem_10_3_2.mp h).2.congr'
    ((eventually_gt_atTop 1).mono fun x i => (H _ i).val i.le))

theorem hint_10_3_12_b (p : 1 < r) (i : 1 < b) : HasG (fun x => x^(-r)*log x) 1 b
    (b^(1-r)/(1-r)*log b-GI (fun x => x^(-r)) 1 b/(1-r)) := by
  let F (x : ℝ) := x^(1-r)/(1-r)
  have D : Relative F (fun x => x^(-r)) (Icc 1 b) := by
    intro x j; have m := zero_lt_one.trans_le j.1
    apply HasDerivAt.hasDerivWithinAt
    convert! (hasDerivAt_rpow_const (p := 1-r) (.inl m.ne')).div_const (1-r) using 1
    rw [show 1-r-1 = -r by ring]; field_simp [sub_ne_zero.mpr p.ne]
  have A := ((theorem_10_3_2.mp (example_10_3_4_a p)).1 b i).val i.le
  have B := (A.scale (1/(1-r))).congr (g := fun x => F x*x⁻¹) (by
    intro x j; dsimp only; unfold F; rw [rpow_sub (zero_lt_one.trans_le j.1),rpow_one,rpow_neg (zero_le_one.trans j.1)];
    have m := zero_lt_one.trans_le j.1; field_simp [sub_ne_zero.mpr p.ne])
  have T := (theorem_10_1_15 i D (H := log) (g := fun x => x⁻¹) (fun x j =>
    (hasDerivAt_log (zero_lt_one.trans_le j.1).ne').hasDerivWithinAt)).2 ⟨_,B⟩
  rw [B.val i.le] at T
  simpa [F,div_eq_mul_inv,mul_comm] using T

theorem exercise_10_3_12_b (p : 1 < r) : HasRay (fun x => x^(-r)*log x) 1 (1/(r-1)^2) := by
  apply theorem_10_3_2.mpr; refine ⟨fun _ i => ⟨_,hint_10_3_12_b p i⟩,?_⟩
  have W : Tendsto (fun x : ℝ => x^(1-r)/(1-r)*log x) atTop (𝓝 0) := by
    have T := (isLittleO_log_rpow_atTop (sub_pos.mpr p)).tendsto_div_nhds_zero
    rw [← zero_div (1-r)]; apply (T.div_const (1-r)).congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x i
    rw [show 1-r = -(r-1) by ring,rpow_neg i.le]; ring
  have A := W.sub ((theorem_10_3_2.mp (example_10_3_4_a p)).2.div_const (1-r))
  convert! A.congr' (f₂ := GI (fun x => x^(-r)*log x) 1)
    ((eventually_gt_atTop 1).mono fun x i => ((hint_10_3_12_b p i).val i.le).symm) using 2
  field_simp [sub_ne_zero.mpr p.ne,sub_ne_zero.mpr p.ne']; ring

abbrev ExponentialByHake := @exercise_10_3_9_a
abbrev ExponentialByPrimitive := @exercise_10_3_9_b
abbrev FirstMomentByParts := @exercise_10_3_10_a
abbrev FirstMomentByPrimitive := @exercise_10_3_10_b
abbrev ExponentialFactorialMoment := @exercise_10_3_11
abbrev LogarithmicTailDivergence := @exercise_10_3_12_a
abbrev LogarithmicPowerMoment := @exercise_10_3_12_b
abbrev FiniteExponentialPrefix := @hint_10_3_9_a
abbrev LogTailLowerBound := @hint_10_3_12_a
abbrev PowerLogParts := @hint_10_3_12_b

end
end Bartle.RealAnalysis.Chapter10
