import Bartle.RealAnalysis.Chapter08.Spikes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03 Chapter06 Chapter07 Real
open scoped Classical
variable {F G : Family} {f g : ℝ → ℝ} {a b x : ℝ} {n : ℕ}

theorem exercise_8_2_11 (l : a < b) (h : Pointwise F f (Icc a b))
    (d : ∀ n ≥ 1, Relative (F n) (G n) (Icc a b))
    (c : ∀ n ≥ 1, ContinuousOn (G n) (Icc a b)) (v : UniformLimit G g (Icc a b)) :
    (∀ x ∈ Icc a b, f x-f a = J g a x) ∧ Relative f g (Icc a b) := by
  have C := theorem_8_2_2 c v
  have e (x) (hx : x ∈ Icc a b) : f x-f a = J g a x := by
    rcases hx.1.eq_or_lt with rfl|u
    · simp [J]
    have s : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have r (n : ℕ) (p : 1 ≤ n) : HasR (G n) a x (F n x-F n a) :=
      noExceptions u ((c n p).mono s) (fun y hy => (d n p y (s hy)).mono s)
    exact tendsto_nhds_unique (((h x hx).sub (h a (left_mem_Icc.mpr l.le))).congr'
      ((eventually_ge_atTop 1).mono fun n p => (HasR.val u (r n p)).symm))
      (theorem_8_2_4 u (fun n p => ⟨_,r n p⟩) (v.mono s)).2
  have w (x) (hx : x ∈ Icc a b) : f x = J g a x+f a := (sub_eq_iff_eq_add.mp (e x hx))
  exact ⟨e,fun x hx => ((theorem_7_3_6 l C x hx).add_const (f a)).congr w (w x hx)⟩
abbrev ContinuousDerivativeIntegralProof := @exercise_8_2_11

theorem exercise_8_2_12 :
    let F : Family := fun n x => exp (-(n*x^2))
    (∀ n, R (F n) 1 2) ∧ Lim (fun n => J (F n) 1 2) 0 := by
  let F : Family := fun n x => exp (-(n*x^2))
  have r (n) : R (F n) 1 2 := theorem_7_2_6 (by norm_num) (by unfold F; fun_prop)
  have t : UniformLimit F (fun _ => 0) (Icc 1 2) := by
    apply majorize (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
    exact Eventually.of_forall fun n x hx => by
      simp only [F,sub_zero,abs_of_pos (exp_pos _),Function.comp_apply,exp_le_exp,neg_le_neg_iff]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith [hx.1])
  exact ⟨r,by simpa [J] using (theorem_8_2_4 (by norm_num) (fun n _ => r n) t).2⟩
abbrev GaussianTailIntegralLimit := @exercise_8_2_12

abbrev sincFamily : Family := fun n x => sinc (n*x)
theorem hint_8_2_13 (p : 0 < a) (q : 1 ≤ n) :
    SupNorm (Icc a π) (sincFamily n) ≤ 1/(n*a) := by
  have h (x : ℝ) (hx : x ∈ Icc a π) : |sincFamily n x| ≤ 1/(n*a) := by
    have t := p.trans_le hx.1
    rw [sincFamily,sinc_of_ne_zero (by positivity),abs_div,abs_of_pos (show 0 < (n:ℝ)*x by positivity)]
    exact (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg _)))
  exact (p242_l53 (bv h) (by positivity)).mpr h
abbrev SincAwayNorm := @hint_8_2_13

lemma sincLimit : Pointwise sincFamily origin (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
  · subst x; change Tendsto (fun n : ℕ => sinc ((n:ℝ)*0)) atTop (𝓝 (origin 0)); simpa [origin] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  rw [origin,if_neg h.ne']
  apply smallError (exercise_3_1_4 (1/x))
  filter_upwards [eventually_ge_atTop 1] with n p
  rw [sub_zero,p239_l35,sincFamily,sinc_of_ne_zero (by positivity),abs_div,
    abs_of_pos (show 0 < (n:ℝ)*x by positivity),show 1/x/(n:ℝ) = 1/(n*x) by ring]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)

theorem exercise_8_2_13 (p : 0 < a) :
    (∀ n : ℕ, 1 ≤ n → Oriented (fun x => sin (n*x)/(n*x)) a π) ∧
    Lim (fun n => J (fun x => sin (n*x)/(n*x)) a π) 0 := by
  have H (a b : ℝ) (u : 0 < a) (l : a < b) :
      (∀ n : ℕ, 1 ≤ n → R (fun x => sin (n*x)/(n*x)) a b) ∧
      Lim (fun n => J (fun x => sin (n*x)/(n*x)) a b) 0 := by
    let F : Family := fun n x => sin (n*x)/(n*x)
    have r (n : ℕ) (q : 1 ≤ n) : R (F n) a b := theorem_7_2_6 l
      ((show ContinuousOn (sincFamily n) (Icc a b) by unfold sincFamily; fun_prop).congr
        (fun x hx => by have z := u.trans_le hx.1; exact (sinc_of_ne_zero (by positivity)).symm))
    have t : UniformLimit F (fun _ => 0) (Icc a b) := by
      apply majorize (exercise_3_1_4 (1/a))
      filter_upwards [eventually_ge_atTop 1] with n q x hx
      have z := u.trans_le hx.1
      dsimp only [F]; rw [sub_zero,abs_div,abs_of_pos (show 0 < (n:ℝ)*x by positivity),show 1/a/(n:ℝ) = 1/(n*a) by ring]
      exact (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg _)))
    exact ⟨r,by simpa [J] using (theorem_8_2_4 l r t).2⟩
  rcases lt_trichotomy a π with l|l|l
  · exact ⟨fun n q => Or.inr (by rw [min_eq_left l.le,max_eq_right l.le]; exact (H a π p l).1 n q),
      (H a π p l).2⟩
  · subst a; simp [Oriented,J,Lim]
  refine ⟨fun n q => Or.inr (by rw [min_eq_right l.le,max_eq_left l.le]; exact (H π a pi_pos l).1 n q),?_⟩
  have t := (H π a pi_pos l).2.neg
  rw [neg_zero] at t
  exact t.congr' (Eventually.of_forall fun n =>
    (definition_7_2_11 (fun x => sin (n*x)/(n*x)) π a).1.symm)
abbrev SineQuotientSignedIntegral := @exercise_8_2_13

theorem exercise_8_2_13_zero :
    (∀ n ≥ 1, HasR (sincFamily n) 0 π (J (sincFamily n) 0 π)) ∧
    ¬ UniformLimit sincFamily origin (Icc 0 π) ∧ Lim (fun n => J (sincFamily n) 0 π) 0 ∧
    ∀ D : Family, (∀ n ≥ 1, ∀ x ∈ Ioc (0:ℝ) π, D n x = sin (n*x)/(n*x)) →
      (∀ n ≥ 1, R (D n) 0 π) ∧ Lim (fun n => J (D n) 0 π) 0 := by
  have C (n : ℕ) : ContinuousOn (sincFamily n) (Icc 0 π) := by unfold sincFamily; fun_prop
  have r (n : ℕ) (_ : 1 ≤ n) := theorem_7_2_6 pi_pos (C n)
  have z : HasR origin 0 π 0 := exercise_7_1_13 ((finite_singleton 0).subset
    (fun x hx => by by_contra h; exact hx.2 (if_neg h)))
  have t := (theorem_8_2_5 pi_pos r ⟨_,z⟩ (fun x hx => sincLimit x hx.1)
    one_pos (fun n _ x _ => abs_sinc_le_one _)).2
  rw [HasR.val pi_pos z] at t
  refine ⟨fun n q => value pi_pos (r n q),fun h => ?_,t,fun D w => ?_⟩
  · exact originJump (fun x hx => if_neg hx.1.ne') (by simp [origin]) pi_pos
      Ioo_subset_Icc_self (theorem_8_2_2 (fun n _ => C n) h 0 (left_mem_Icc.mpr pi_pos.le))
  have d (n : ℕ) (q : 1 ≤ n) : HasR (D n) 0 π (J (sincFamily n) 0 π) := by
    apply exercise_7_1_14 (value pi_pos (r n q))
    apply (finite_singleton 0).subset
    rintro x ⟨hx,u⟩
    by_contra y
    have v := lt_of_le_of_ne hx.1 (Ne.symm y)
    exact u ((w n q x ⟨v,hx.2⟩).trans (sinc_of_ne_zero (by positivity)).symm)
  exact ⟨fun n q => ⟨_,d n q⟩,t.congr' ((eventually_ge_atTop 1).mono
    fun n q => (HasR.val pi_pos (d n q)).symm)⟩
abbrev SineQuotientRemovableEndpoint := @exercise_8_2_13_zero

theorem exercise_8_2_14 :
    (∀ n ≥ 1, R (zoom ratio n) 0 1) ∧ Pointwise (zoom ratio) jump (Icc 0 1) ∧
    ¬ UniformLimit (zoom ratio) jump (Icc 0 1) ∧ HasR jump 0 1 1 ∧
    Lim (fun n => J (zoom ratio n) 0 1) (J jump 0 1) := by
  have C (n : ℕ) : ContinuousOn (zoom ratio n) (Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun x hx =>
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hx.1)).ne'
  have r (n : ℕ) (_ : 1 ≤ n) := theorem_7_2_6 zero_lt_one (C n)
  have h : Pointwise (zoom ratio) jump (Icc 0 1) := fun x hx => exercise_8_1_3 x hx.1
  have z : HasR jump 0 1 1 := by
    apply exercise_7_1_14 (g := fun _ => 1) (by simpa using example_7_1_3_a 1 0 1)
    exact (finite_singleton 0).subset fun x hx => by by_contra y; exact hx.2 (if_neg y)
  refine ⟨r,h,fun v => ?_,z,(theorem_8_2_5 zero_lt_one r ⟨_,z⟩ h one_pos ?_).2⟩
  · exact originJump (b := 1) (fun x hx => if_neg hx.1.ne') (by simp [jump]) one_pos
      Ioo_subset_Icc_self (theorem_8_2_2 (fun n _ => C n) v 0 (by simp))
  intro n _ x hx
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.1
  rw [zoom,ratio,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith
abbrev IntegralInterchangeDespiteJump := @exercise_8_2_14

abbrev mirrorCap : Family := fun n x => n*x*(1-x)^n
theorem hint_8_2_15 (p : 1 ≤ n) : SupNorm (Icc 0 1) (mirrorCap n) ≤ 1 := by
  have t (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |mirrorCap n x| ≤ 1 := by
    have b := Chapter05.theorem_5_3_2 (a := 0) (b := 1) (f := cap n) (by unfold cap; fun_prop)
    have r := leSup b (show 1-x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    obtain ⟨u,v,_⟩ := example_8_1_9_e.1 n p
    rw [v] at r
    rw [show mirrorCap n x = n*cap n (1-x) by unfold mirrorCap cap; ring,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    apply (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n)).trans
    unfold cap
    have q := mul_le_of_le_one_left (sub_nonneg.mpr u.2.le) (pow_le_one₀ (n := n) u.1.le u.2.le)
    apply (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n)).trans
    field_simp; linarith
  exact (p242_l53 (bv t) zero_le_one).mpr t
abbrev ReflectedCapUnitBound := @hint_8_2_15

theorem exercise_8_2_15 :
    Pointwise mirrorCap (fun _ => 0) (Icc 0 1) ∧
    ¬ UniformLimit mirrorCap (fun _ => 0) (Icc 0 1) ∧
    (∀ n ≥ 1, R (mirrorCap n) 0 1) ∧ Lim (fun n => J (mirrorCap n) 0 1) 0 := by
  have h : Pointwise mirrorCap (fun _ => 0) (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x; change Tendsto (fun n : ℕ => n*(0:ℝ)*(1-0)^n) atTop (𝓝 0); simp
    have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (dilate e)
    apply smallError t
    exact Eventually.of_forall fun n => by
      have l := sub_nonneg.mpr hx.2
      simp only [p239_l35,mirrorCap,sub_zero,abs_of_nonneg (show 0 ≤ n*x*(1-x)^n by positivity),
        Function.comp_apply,pow_one,← mul_neg,exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l (by linarith [add_one_le_exp (-x)]) _)
        (by positivity)
  have r (n : ℕ) (_ : 1 ≤ n) := theorem_7_2_6 zero_lt_one
    (show ContinuousOn (mirrorCap n) (Icc 0 1) by unfold mirrorCap; fun_prop)
  have t := (theorem_8_2_5 zero_lt_one r ⟨_,example_7_1_3_a 0 0 1⟩ h one_pos
    (fun n p x hx => (leSup (theorem_7_1_5 zero_lt_one (r n p)) hx).trans (hint_8_2_15 p))).2
  refine ⟨h,moving (show (0:ℝ) < (1/2)/exp 1 by positivity) (fun n => 1/(n+1:ℝ)) ?_,
    r,by simpa [J] using t⟩
  intro n p
  have v : (1:ℝ) ≤ n := by exact_mod_cast p
  have q : (1+1/(n:ℝ))^n ≤ exp 1 := by
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(n:ℝ))) n
    rwa [add_comm,← exp_nat_mul,mul_one_div,div_self (by positivity)] at h
  refine ⟨⟨by positivity,by rw [div_le_iff₀ (by positivity)]; linarith⟩,?_⟩
  rw [mirrorCap,sub_zero,show 1-1/(n+1:ℝ) = (1+1/(n:ℝ))⁻¹ by field_simp; ring,
    inv_pow,← div_eq_mul_inv]
  exact (div_le_div₀ (by positivity) (by field_simp; linarith) (by positivity) q).trans (le_abs_self _)
abbrev ReflectedCapConvergence := @exercise_8_2_15

theorem exercise_8_2_16 (r : SeqR)
    (h : ∀ x ∈ Icc (0:ℝ) 1, (∃ k ≥ 1, r k = x) ↔ ¬ Irrational x) :
    let D : Family := fun n => elementary (r '' Icc 1 n)
    (∀ n ≥ 1, HasR (D n) 0 1 0) ∧ (∀ m n, m ≤ n → ∀ x, D m x ≤ D n x) ∧
    Pointwise D dirichlet (Icc 0 1) ∧ ¬ R dirichlet 0 1 := by
  refine ⟨fun n _ => exercise_7_1_13 (((finite_Icc 1 n).image r).subset ?_),
    fun m n l x => ?_,fun x hx => ?_,exercise_7_1_12⟩
  · exact fun x hx => by by_contra w; exact hx.2 (indicator_of_notMem w _)
  · have t : r '' Icc 1 m ⊆ r '' Icc 1 n := image_mono (Icc_subset_Icc le_rfl l)
    simp only [elementary,indicator]; split_ifs <;> grind
  apply tendsto_const_nhds.congr'
  by_cases y : Irrational x
  · exact Eventually.of_forall fun n => by
      have z : x ∉ r '' Icc 1 n := by rintro ⟨k,t,e⟩; exact (h x hx).mp ⟨k,t.1,e⟩ y
      simp [p239_l35,dirichlet,Chapter05.splitRat,elementary,y,z]
  obtain ⟨k,t,e⟩ := (h x hx).mpr y
  filter_upwards [eventually_ge_atTop k] with n p
  have w : x ∈ r '' Icc 1 n := ⟨k,⟨t,p⟩,e⟩
  simp [p239_l35,dirichlet,Chapter05.splitRat,elementary,y,w]
abbrev FiniteRationalIndicators := @exercise_8_2_16

end
end Bartle.RealAnalysis.Chapter08
