import Trench.IntroductionToRealAnalysis.Chapter03.LogGrowth

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn segmentIncrement)
open scoped Topology
variable {w d : ℝ → ℝ} {a b p q : ℝ}

def DecreasingTail (w : ℝ → ℝ) := Tendsto w atTop (𝓝 0) ∧
  ∃ b : ℝ, ∃ d, DerivativesOn w d (Ici b) ∧ ContinuousOn d (Ici b) ∧
    ∀ x ∈ Ici b, d x ≤ 0

private theorem decreasing_congr {v : ℝ → ℝ} (h : DecreasingTail w)
    (e : w =ᶠ[atTop] v) : DecreasingTail v := by
  obtain ⟨t,b,d,D,C,N⟩ := h
  obtain ⟨a,H⟩ := mem_atTop_sets.mp e
  have A : Ici (max a b) ⊆ Ici b := Ici_subset_Ici.mpr (le_max_right _ _)
  have B : EqOn w v (Ici (max a b)) := fun _ hx => H _ ((le_max_left a b).trans hx)
  exact ⟨t.congr' e,max a b,d,fun x hx =>
    ((D _ (A hx)).mono A).congr B.symm (B hx).symm,C.mono A,fun _ hx => N _ (A hx)⟩

private theorem wave_test (C : ContinuousOn w (Ici a)) (P : ∀ x ∈ Ici a, 0 < w x)
    (D : DecreasingTail w) :
    Conv (fun x => sin x*w x) a atTop ∧
    (Conv (fun x => |sin x*w x|) a atTop ↔ Conv w a atTop) := by
  obtain ⟨t,b,d,B,J,k⟩ := D
  obtain ⟨x,l,_,X,m,u⟩ := p171_l33.1
  obtain ⟨n,hn⟩ := (X.eventually (eventually_ge_atTop (max a b))).exists
  have A : Ici (x n) ⊆ Ici a := Ici_subset_Ici.mpr (le_trans (le_max_left _ _) hn)
  have R : Ici (x n) ⊆ Ici b := Ici_subset_Ici.mpr (le_trans (le_max_right _ _) hn)
  have G : DerivativesOn w d (Ici (x n)) := fun _ hx => (B _ (R hx)).mono R
  have M : AntitoneOn w (Ici (x n)) := by
    intro y hy z hz e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    obtain ⟨r,_,hr,h⟩ := segmentIncrement ordConnected_Ici G hy hz e
    exact sub_nonpos.mp (h.symm ▸ mul_nonpos_of_nonpos_of_nonneg (k r (R hr)) (sub_nonneg.mpr e.le))
  have H : LocalOn (fun t => sin t * w t) (Ici a) := local_cont ordConnected_Ici (continuous_sin.continuousOn.mul C)
  have I := local_cont ordConnected_Ici C
  have V := exercise_3_4_17_b (infEnd (x n)) G (local_cont ordConnected_Ici (J.mono R)) (.inr M) t
  have F (y : ℝ) (hy : y ∈ Ici (x n)) : |area sin (x n) y| ≤ 2 := by
    rw [primitive hy continuous_sin.continuousOn (F := fun r => -cos r)
      (fun r _ => by simpa using! (hasDerivAt_cos r).neg)]
    exact (abs_sub _ _).trans (by simp only [abs_neg]; linarith [abs_cos_le_one y,abs_cos_le_one (x n)])
  obtain ⟨_,_,_,L⟩ := theorem_3_4_10 (infEnd (x n)) continuous_sin.continuousOn G V F t
  have s : x n ∈ Ici a := A (mem_Ici.mpr le_rfl)
  rw [shift_tail H (mem_Ici.mpr le_rfl) s (Ici_mem_atTop a),shift_tail (local_abs H) (mem_Ici.mpr le_rfl) s (Ici_mem_atTop a),
    shift_tail I (mem_Ici.mpr le_rfl) s (Ici_mem_atTop a)]
  refine ⟨⟨_,L⟩,?_,?_⟩
  · rintro ⟨v,hv⟩
    by_contra z
    have Z := (p168_l10 (infEnd (x n)) (fun _ X _ Y e => I _ (A X) _ (A Y) e)
      ((eventually_ge_atTop a).mono fun _ h => (P _ h).le)).mp z
    exact not_tendsto_nhds_of_tendsto_atTop (theorem_3_4_12 (infEnd (x n))
      (local_cont ordConnected_Ici continuous_sin.continuousOn) (.inr M) Z zero_lt_two
      (fun i => x (i+n)) (fun _ _ e => l (Nat.add_lt_add_right e n)) (fun i => l.monotone (Nat.le_add_left _ _))
      (X.comp (tendsto_add_atTop_nat n)) (M := π) (fun i => by simpa [add_right_comm] using m (i+n))
      (fun i => by simpa [add_right_comm] using u (i+n))) v hv
  apply theorem_3_4_6_a (infEnd (x n)) (local_abs (fun _ X _ Y e => H _ (A X) _ (A Y) e))
    (fun _ X _ Y e => I _ (A X) _ (A Y) e)
  filter_upwards [eventually_ge_atTop a] with y hy
  rw [abs_mul,abs_of_pos (P y hy)]
  exact ⟨mul_nonneg (abs_nonneg _) (P y hy).le,mul_le_of_le_one_left (P y hy).le (abs_sin_le_one _)⟩

private theorem wave_grows (C : ContinuousOn w (Ici a)) (N : 1 ≤ a)
    (P : ∀ x ∈ Ici a, 0 < w x) (D : DecreasingTail (fun x => (w x)⁻¹)) :
    ¬ Conv (fun x => sin x*w x) a atTop := by
  rintro ⟨L,T⟩
  obtain ⟨t,b,d,B,J,k⟩ := D
  let c := max a b
  have A : Ici c ⊆ Ici a := Ici_subset_Ici.mpr (le_max_left _ _)
  have R : Ici c ⊆ Ici b := Ici_subset_Ici.mpr (le_max_right _ _)
  have G : DerivativesOn (fun x => (w x)⁻¹) d (Ici c) := fun _ hx => (B _ (R hx)).mono R
  have M : AntitoneOn (fun x => (w x)⁻¹) (Ici c) := by
    intro y hy z hz e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    obtain ⟨r,_,hr,h⟩ := segmentIncrement ordConnected_Ici G hy hz e
    exact sub_nonpos.mp (h.symm ▸ mul_nonpos_of_nonpos_of_nonneg (k r (R hr)) (sub_nonneg.mpr e.le))
  have H := continuous_sin.continuousOn.mul C
  have v := (shift_tail (local_cont ordConnected_Ici H) (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_left a b))
    (Ici_mem_atTop a)).mp ⟨L,T⟩
  obtain ⟨_,W⟩ := bounded_primitive (infEnd c) (local_cont ordConnected_Ici (H.mono A)) v
  obtain ⟨_,_,_,Y⟩ := theorem_3_4_10 (infEnd c) (H.mono A) G
    (exercise_3_4_17_b (infEnd c) G (local_cont ordConnected_Ici (J.mono R)) (.inr M) t) W t
  apply sine_diverges
  rw [shift_tail (local_cont ordConnected_Ici continuous_sin.continuousOn)
    (le_refl (1:ℝ)) (N.trans (le_max_left a b)) (Ici_mem_atTop 1)]
  exact (tail_congr (local_cont ordConnected_Ici continuous_sin.continuousOn)
    (fun x hx => (mul_inv_cancel_right₀ (P x (A hx)).ne' (sin x)).symm)).mpr ⟨_,Y⟩

private theorem smaller (l : 0 < p ∨ p = 0 ∧ q < 0) : DecreasingTail (weight p q) := by
  have h : Tendsto (weight p q) atTop (𝓝 0) ∧ ∀ᶠ x in atTop, q ≤ p*log x := by
    rcases l with h|⟨rfl,h⟩
    · exact ⟨(isLittleO_log_rpow_rpow_atTop q h).tendsto_div_nhds_zero,
        (tendsto_log_atTop.const_mul_atTop h).eventually (eventually_ge_atTop q)⟩
    refine ⟨?_,Eventually.of_forall fun x => by rw [zero_mul]; exact h.le⟩
    unfold weight
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp tendsto_log_atTop
  obtain ⟨b,H⟩ := mem_atTop_sets.mp ((eventually_gt_atTop (1:ℝ)).and h.2)
  let d := fun x => weight p q x*(q-p*log x)/(x*log x)
  refine ⟨h.1,b,d,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · have u := (H x hx).1
    have e := zero_lt_one.trans u
    have v := log_pos u
    have w := rpow_pos_of_pos e p
    have Z := (((hasDerivAt_log e.ne').rpow_const (p := q) (.inl v.ne')).div
      (hasDerivAt_rpow_const (p := p) (.inl e.ne')) w.ne')
    convert! Z.hasDerivWithinAt using 1
    unfold d weight
    rw [rpow_sub_one v.ne',rpow_sub_one e.ne']; field_simp <;> ring
  · have e := zero_lt_one.trans (H x hx).1
    have v := log_pos (H x hx).1
    unfold d weight; fun_prop (disch := first | left; positivity | positivity)
  obtain ⟨u,v⟩ := H x hx
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (weight_pos _ _ u).le (sub_nonpos.mpr v))
    (mul_pos (zero_lt_one.trans u) (log_pos u)).le

private theorem log_wave (p q : ℝ) (n : q ≠ 0) :
    let f := fun x => sin x*weight p q x
    (Absolute f 2 (Ici 2) atTop ↔ 1 < p ∨ p = 1 ∧ q < -1) ∧
    (Conditional f 2 (Ici 2) atTop ↔ (0 < p ∨ p = 0 ∧ q < 0) ∧
      ¬ (1 < p ∨ p = 1 ∧ q < -1)) := by
  intro f
  have C := (weight_cont p q).mono (Ici_subset_Ioi.mpr one_lt_two)
  have P (x : ℝ) (hx : x ∈ Ici (2:ℝ)) := weight_pos p q (one_lt_two.trans_le hx)
  have H : LocalOn f (Ici 2) := local_cont ordConnected_Ici (continuous_sin.continuousOn.mul C)
  by_cases h : 0 < p ∨ p = 0 ∧ q < 0
  · obtain ⟨K,R⟩ := wave_test C P (smaller h)
    simp only [Absolute,definition_3_4_8,Conditional,p172_l20,H,h,K,R,weight_tail one_lt_two,
      true_and,and_self]
    unfold f at *
    simp only [K,R,weight_tail one_lt_two,true_and]
  have z : 0 < -p ∨ -p = 0 ∧ -q < 0 := by
    rcases (le_of_not_gt (fun w => h (.inl w))).eq_or_lt with u|u
    · exact .inr ⟨by linarith,neg_neg_of_pos (lt_of_le_of_ne
        (le_of_not_gt (fun w => h (.inr ⟨u,w⟩))) n.symm)⟩
    exact .inl (neg_pos.mpr u)
  have W : DecreasingTail (fun x => (weight p q x)⁻¹) := by
    apply decreasing_congr (smaller z)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp [weight,rpow_neg (log_pos hx).le,rpow_neg (zero_lt_one.trans hx).le,div_eq_mul_inv,mul_comm]
  have R := wave_grows C one_le_two P W
  have A : ¬ Absolute f 2 (Ici 2) atTop := fun w => R (theorem_3_4_9 (infEnd 2) w)
  have L : ¬ (1 < p ∨ p = 1 ∧ q < -1) := by
    rintro (l|⟨l,_⟩) <;> exact h (.inl (by linarith))
  exact ⟨iff_of_false A L,iff_of_false (fun w => R w.2.1) (fun w => h w.1)⟩

theorem exercise_3_4_18_b (p : ℝ) :
    let f := fun x => sin x/(x*log x^p)
    (Absolute f 2 (Ici 2) atTop ↔ 1 < p) ∧
    (Conditional f 2 (Ici 2) atTop ↔ p ≤ 1) := by
  intro f
  have C := (weight_cont 1 (-p)).mono (Ici_subset_Ioi.mpr one_lt_two)
  have P (x : ℝ) (hx : x ∈ Ici (2:ℝ)) := weight_pos 1 (-p) (one_lt_two.trans_le hx)
  have H : LocalOn f (Ici 2) := local_cont ordConnected_Ici (by
    intro x hx; have e := one_lt_two.trans_le (mem_Ici.mp hx); have v := log_pos e
    have u := zero_lt_one.trans e; unfold f
    exact continuous_sin.continuousWithinAt.div (continuousWithinAt_id.mul ((continuousAt_log u.ne').continuousWithinAt.rpow_const (.inl v.ne'))) (mul_ne_zero u.ne' (rpow_pos_of_pos v p).ne'))
  have E : EqOn f (fun x => sin x*weight 1 (-p) x) (Ici 2) := by
    intro x hx
    simp [f,weight,rpow_neg (log_pos (one_lt_two.trans_le hx)).le,div_eq_mul_inv] <;> ring
  obtain ⟨K,R⟩ := wave_test C P (smaller (.inl zero_lt_one))
  have W := (tail_congr H E).mpr K
  have B : Conv (fun t => |f t|) 2 atTop ↔ 1 < p := by
    rw [tail_congr (local_abs H) (fun x hx => congrArg abs (E hx)),R,weight_tail one_lt_two]
    simp
  simp [Absolute,definition_3_4_8,Conditional,p172_l20,H,W,B]
abbrev OscillationBeatsAllLogPowers := exercise_3_4_18_b -- 178:30-34

theorem exercise_3_4_18_c (p : ℝ) :
    let f := fun x => sin x/(x^p*log x)
    (Absolute f 2 (Ici 2) atTop ↔ 1 < p) ∧
    (Conditional f 2 (Ici 2) atTop ↔ 0 ≤ p ∧ p ≤ 1) := by
  have E : (fun x => sin x/(x^p*log x)) = (fun x => sin x*weight p (-1) x) := by
    ext; simp [weight,rpow_neg_one,div_eq_mul_inv] <;> ring
  rw [E]
  simpa [show (0 < p ∨ p = 0) = (0 ≤ p) by
    apply propext; constructor; · rintro (l|l) <;> linarith
    intro l; exact l.lt_or_eq.imp_right Eq.symm]
    using log_wave p (-1) (by norm_num)
abbrev BorderlineLogDecayAtPowerZero := exercise_3_4_18_c -- 178:35-39

private theorem quadratic_decay (h : 0 < p) :
    DecreasingTail (fun x => (1+x^2)^(-p)) := by
  have T : Tendsto (fun x : ℝ => 1+x^2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with x hx; nlinarith [sq_nonneg (x-1)]
  refine ⟨(tendsto_rpow_neg_atTop h).comp T,1,
    fun x => (2*x)*(-p)*(1+x^2)^(-p-1),fun x _ => ?_,
    (Continuous.mul (by fun_prop) ((continuous_const.add (continuous_id'.pow 2)).rpow_const fun x => .inl (by dsimp; positivity))).continuousOn,
    fun x hx => ?_⟩
  · simpa using ((((hasDerivAt_id' x).pow 2).const_add 1).rpow_const
      (p := -p) (.inl (by dsimp; positivity))).hasDerivWithinAt (s := Ici 1)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (zero_le_one.trans hx))
      (neg_nonpos.mpr h.le)) (by positivity)

theorem exercise_3_4_18_f (p : ℝ) :
    let f := fun x : ℝ => sin x/(1+x^2)^p
    let T := fun g => ∃ L, SplitLimit g univ atBot atTop 0 L
    (T (fun x => |f x|) ↔ 1/2 < p) ∧ (T f ∧ ¬ T (fun x => |f x|) ↔ 0 < p ∧ p ≤ 1/2) := by
  intro f T
  let w := fun x : ℝ => (1+x^2)^(-p)
  have C : Continuous w := (continuous_const.add (continuous_id'.pow 2)).rpow_const fun x => .inl (by dsimp; positivity)
  have P (x : ℝ) (_ : x ∈ Ici (1:ℝ)) : 0 < w x := rpow_pos_of_pos (by positivity) _
  have e : f = fun x => sin x*w x :=
    funext fun x => by rw [show w x = ((1+x^2)^p)⁻¹ from rpow_neg (by positivity) _]; rfl
  have F : Continuous f := by rw [e]; exact continuous_sin.mul C
  have H := local_cont ordConnected_Ici (F.continuousOn (s := Ici 1))
  have R : (fun x => f (-x)) = (fun x => -f x) := by ext; simp [f,neg_div]
  have S : (fun x => |f (-x)|) = (fun x => |f x|) := by ext; simp [f,neg_div]
  have L : T f ↔ Conv f 1 atTop := by
    have J := scale_iff H (neg_ne_zero.mpr one_ne_zero)
    simp only [neg_one_mul] at J
    unfold T; rw [whole_line F,R,J,and_self]
  have A : T (fun x => |f x|) ↔ Conv (fun x => |f x|) 1 atTop := by
    unfold T; rw [whole_line F.abs,S,and_self]
  rw [L,A,e]
  rcases lt_trichotomy 0 p with h|rfl|h
  · obtain ⟨K,J⟩ := wave_test C.continuousOn P (quadratic_decay h)
    have W : Conv w 1 atTop ↔ 1 < 2*p := by
      apply at_infinity (local_cont ordConnected_Ici C.continuousOn) zero_lt_one
      have Y := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).rpow_const
        (p := -p) (.inl (by norm_num))
      norm_num at Y
      apply Y.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [show (x^2)⁻¹+1 = (1+x^2)/x^2 by field_simp <;> ring,div_rpow (by positivity)
        (by positivity),kernel,rpow_mul hx.le,rpow_two,rpow_neg (sq_nonneg x),one_div]
    have v : 1 < 2*p ↔ 1/2 < p := by constructor <;> intro <;> linarith
    simp only [J,W,K,h,v,true_and,not_lt]
  · have n : ¬ Conv (fun x => |sin x|) 1 atTop :=
      fun k => sine_diverges (theorem_3_4_9 (infEnd 1)
        ⟨local_cont ordConnected_Ici continuous_sin.continuousOn,k⟩)
    norm_num [w,n,sine_diverges]
  have D : DecreasingTail (fun x => (w x)⁻¹) := by
    apply decreasing_congr (quadratic_decay (neg_pos.mpr h))
    exact Eventually.of_forall fun x => by simp [w,rpow_neg (by positivity : 0 ≤ 1+x^2)]
  have n := wave_grows C.continuousOn le_rfl P D
  have k : ¬ Conv (fun x => |sin x*w x|) 1 atTop := fun t =>
    n (theorem_3_4_9 (infEnd 1)
      ⟨local_cont ordConnected_Ici (continuous_sin.mul C).continuousOn,t⟩)
  simp only [k,n,h.not_gt,show ¬ 1/2 < p by linarith,false_and,iff_self,and_self]
abbrev OddSineHasTwoIndependentQuadraticTails := exercise_3_4_18_f -- 178:51-55

end Trench.IntroductionToRealAnalysis.Chapter03
