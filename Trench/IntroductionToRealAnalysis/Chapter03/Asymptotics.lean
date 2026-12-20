import Trench.IntroductionToRealAnalysis.Chapter03.Oscillatory

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {f g : ℝ → ℝ} {p q a b c L : ℝ}

def Origin (f : ℝ → ℝ) (b : ℝ) := ∃ L, AtLeft f 0 b L

theorem move_origin (e : 0 < c) (w : c ≤ b) (h : LocalOn f (Ioc 0 b)) :
    Origin f b ↔ Origin f c := by
  constructor
  · rintro ⟨L,_,_,t⟩
    exact ⟨_,e,fun _ hx => h _ ⟨hx.1,hx.2.trans w⟩ _ ⟨e,w⟩ hx.2,
      (p215_l24 h ⟨e,w⟩ ⟨e.trans_le w,le_rfl⟩ (Ioc_mem_nhdsGT (e.trans_le w))).2.mp t⟩
  rintro ⟨L,_,_,t⟩
  exact ⟨L+area f c b,e.trans_le w,fun _ hx => h _ hx _ ⟨e.trans_le w,le_rfl⟩ hx.2,
    (p215_l24 h ⟨e,w⟩ ⟨e.trans_le w,le_rfl⟩ (Ioc_mem_nhdsGT (e.trans_le w))).2.mpr
      (by simpa using t)⟩

theorem origin_compare (e : 0 < b) (h : LocalOn f (Ioc 0 b)) (i : LocalOn g (Ioc 0 b))
    (k : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ f x ∧ f x ≤ L*g x) (t : Origin g b) :
    Origin f b := by
  obtain ⟨d,hd,w⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp k
  obtain ⟨c,l,r⟩ := exists_between (lt_min hd e)
  obtain ⟨u,v⟩ := lt_min_iff.mp r
  have Z (x : ℝ) (hx : x ∈ Ioc 0 c) : 0 ≤ f x ∧ f x ≤ L*g x := w ⟨hx.1,hx.2.trans_lt u⟩
  obtain ⟨M,_,_,T⟩ := (move_origin l v.le i).mp t
  have H : LocalOn f (Ioc 0 c) :=
    fun _ X _ Y e => h _ ⟨X.1,X.2.trans v.le⟩ _ ⟨Y.1,Y.2.trans v.le⟩ e
  have B := right_mem_Ioc.mpr l
  have S := (p215_l63 H B (Ioc_mem_nhdsGT l) (fun _ hx _ hy _ hz =>
    (Z _ (ordConnected_Ioc.out hx hy hz)).1)).2 (fun x hx => by
      filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy using hy.2)
  have U : BddAbove ((fun x => area f x c) '' Ioc 0 c) := by
    refine ⟨L*M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply ge_of_tendsto (T.const_mul L)
    filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
    have Y : y ∈ Ioc 0 c := ⟨hy.1,hy.2.trans hx.2⟩
    have J := (i _ ⟨Y.1,Y.2.trans v.le⟩ _ ⟨l,v.le⟩ Y.2).scale L
    rw [← J.2]
    apply le_trans (b := area f y c)
    · rw [H.split Y hx B]; exact le_add_of_nonneg_left ((H _ Y _ hx hy.2).nonneg
        fun _ hz => (Z _ (ordConnected_Ioc.out Y hx hz)).1)
    exact (H _ Y _ B Y.2).mono J.1 fun _ hz => (Z _ (ordConnected_Ioc.out Y B hz)).2
  exact (move_origin l v.le h).mpr ⟨_,l,fun _ hx => H _ hx _ B hx.2,
    (S.1 _).mpr (isLUB_csSup ⟨_,c,B,rfl⟩ U)⟩

theorem near_zero (e : 0 < b) (h : LocalOn f (Ioc 0 b)) (z : 0 < L)
    (k : Tendsto (fun x => f x/kernel p x) (𝓝[>] 0) (𝓝 L)) :
    Origin f b ↔ p < 1 := by
  have i (d : ℝ) : LocalOn (kernel p) (Ioc 0 d) :=
    fun _ X _ Y l => power_local p _ X.1 _ Y.1 l
  have W : Origin (kernel p) b ↔ p < 1 := by
    rw [move_origin (lt_min e zero_lt_one) (min_le_left _ _) (i b),
      ← move_origin (lt_min e zero_lt_one) (min_le_right _ _) (i 1)]
    exact (exercise_3_4_4_d p).2.1
  have B : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ f x ∧ f x ≤ (L+1)*kernel p x ∧
      0 ≤ kernel p x ∧ kernel p x ≤ (2/L)*f x := by
    filter_upwards [self_mem_nhdsWithin,k.eventually (lt_mem_nhds (half_lt_self z)),
      k.eventually (gt_mem_nhds (lt_add_one L))] with x hx l u
    have P := positive_kernel p hx
    have b := (lt_div_iff₀ P).mp l
    exact ⟨(mul_pos (half_pos z) P).le.trans b.le,((div_lt_iff₀ P).mp u).le,P.le,
      by rw [div_mul_eq_mul_div]; apply (le_div_iff₀ z).mpr; linarith⟩
  exact ⟨fun t => W.mp (origin_compare e (i b) h (B.mono fun _ hx => hx.2.2) t),
    fun t => origin_compare e h (i b) (B.mono fun _ hx => ⟨hx.1,hx.2.1⟩) (W.mpr t)⟩

theorem at_infinity (h : LocalOn f (Ici 1)) (z : 0 < L)
    (k : Tendsto (fun x => f x/kernel p x) atTop (𝓝 L)) : Conv f 1 atTop ↔ 1 < p :=
  (theorem_3_4_7_a (infEnd 1) h (example_3_4_3 p).1
    ((eventually_gt_atTop 0).mono fun _ hx => positive_kernel p hx) z k).1.trans (conv_power p)

theorem both (h : LocalOn f (Ioi 0)) :
    (∃ L, SplitLimit f (Ioi 0) (𝓝[>] 0) atTop 1 L) ↔ Origin f 1 ∧ Conv f 1 atTop := by
  constructor
  · rintro ⟨_,_,_,L,K,t,u,_⟩
    exact ⟨⟨L,zero_lt_one,fun _ hx => h _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2,t⟩,K,u⟩
  rintro ⟨⟨L,_,_,t⟩,K,u⟩
  exact ⟨_,mem_Ioi.mpr zero_lt_one,h,L,K,t,u,rfl⟩

theorem scale_one (p : ℝ) :
    Tendsto (fun x : ℝ => kernel p (1+x)/kernel p x) atTop (𝓝 1) := by
  have t := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1).rpow_const
    (p := -p) (.inl (by norm_num))
  rw [zero_add,one_rpow] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [show x⁻¹+1 = (1+x)/x by field_simp,rpow_neg (by positivity),
    div_rpow (by positivity) hx.le]
  simp [kernel,div_eq_mul_inv,mul_comm]

theorem example_3_4_10 (p : ℝ) :
    Conv (fun x => kernel p (1+x)) 1 atTop ↔ 1 < p := by
  apply at_infinity _ zero_lt_one (scale_one p)
  apply local_cont ordConnected_Ici
  exact (rp_cont p).comp (continuousOn_const.add continuousOn_id)
    (fun x hx => show 1 ≤ 1+x by linarith [show 1 ≤ x from hx])
abbrev ShiftedPowersHaveSameTailThreshold := example_3_4_10 -- 169:36-47

theorem example_3_4_11 (p q : ℝ) :
    (∃ L, SplitLimit (fun x => kernel p x*kernel q (1+x)) (Ioi 0) (𝓝[>] 0) atTop 1 L) ↔
      p < 1 ∧ 1 < p+q := by
  let f := fun x => kernel p x*kernel q (1+x)
  have i : LocalOn f (Ioi 0) := by
    intro x hx y hy e
    exact (power_local p x hx y hy e).mul (lemma_5_2_7 e ((rp_cont q).comp
      (continuousOn_const.add continuousOn_id) (fun z hz => show 1 ≤ 1+z from
        le_add_of_nonneg_right ((show 0 < x from hx).le.trans hz.1))))
  rw [both i]
  apply and_congr
  · apply near_zero zero_lt_one (p := p) (L := 1)
      (fun _ X _ Y l => i _ X.1 _ Y.1 l) zero_lt_one
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have k := ((U.const_add 1).rpow_const (p := q) (.inl (by norm_num))).inv₀
      (by simp)
    simp only [add_zero,one_rpow,inv_one] at k
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have P := positive_kernel p hx
    rw [mul_div_cancel_left₀ _ P.ne',kernel,one_div]
  apply at_infinity (p := p+q) (fun _ X _ Y e =>
    i _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e) zero_lt_one
  apply (scale_one q).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have P := rpow_pos_of_pos hx p
  simp only [f,kernel,rpow_add hx]; field_simp
abbrev TwoIndependentPowerConditions := example_3_4_11 -- 169:48-170:34

theorem sin_quotient : Tendsto (fun x => sin x/x) (𝓝[>] 0) (𝓝 1) := by
  have u := (Chapter02.theorem_2_1_6.mp (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0))).2
  rw [show slope sin 0 = fun x => (sin x-sin 0)/(x-0) from funext fun _ => slope_def_field ..] at u
  simpa using u

theorem exercise_3_4_9_a (p : ℝ) :
    Origin (fun x => sin x/x^p) (π/2) ↔ p < 2 := by
  rw [show (p < 2) = (p-1 < 1) by apply propext; constructor <;> intro <;> linarith]
  refine near_zero (half_pos pi_pos) (fun _ hx _ hy e => lemma_5_2_7 e
    (continuous_sin.continuousOn.div (by
      intro z hz; exact (continuousAt_rpow_const _ _ (.inl (hx.1.trans_le hz.1).ne')).continuousWithinAt)
      fun z hz => (rpow_pos_of_pos (hx.1.trans_le hz.1) p).ne')) zero_lt_one ?_
  apply sin_quotient.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [kernel,rpow_sub_one hx.ne']
  have P := rpow_pos_of_pos hx p
  field_simp
abbrev SineRelaxesPowerByOneOrder := exercise_3_4_9_a -- 177:3-9

theorem exercise_3_4_9_b (p : ℝ) :
    Origin (fun x => cos x/x^p) (π/2) ↔ p < 1 := by
  refine near_zero (half_pos pi_pos) (fun _ hx _ hy e => lemma_5_2_7 e
    (continuous_cos.continuousOn.div (by
      intro z hz; exact (continuousAt_rpow_const _ _ (.inl (hx.1.trans_le hz.1).ne')).continuousWithinAt)
      fun z hz => (rpow_pos_of_pos (hx.1.trans_le hz.1) p).ne')) zero_lt_one ?_
  have L := (continuous_cos.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  rw [cos_zero] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have P := rpow_pos_of_pos hx p
  rw [kernel]; field_simp
abbrev CosineDoesNotRelaxPowerAtZero := exercise_3_4_9_b -- 177:10-15

theorem exercise_3_4_9_c (p : ℝ) :
    (∃ L, SplitLimit (fun x => x^p*exp (-x)) (Ioi 0) (𝓝[>] 0) atTop 1 L) ↔ -1 < p := by
  let f := fun x : ℝ => x^p*exp (-x)
  have h : LocalOn f (Ioi 0) := local_cont ordConnected_Ioi (fun x hx =>
    ((continuousAt_rpow_const x p (.inl (ne_of_gt hx))).mul
      (continuous_exp.continuousAt.comp continuousAt_id.neg)).continuousWithinAt)
  have T : Conv f 1 atTop := by
    apply theorem_3_4_7_c (infEnd 1) (fun _ X _ Y e =>
      h _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e) (example_3_4_3 2).1 _ _
      ((conv_power 2).mpr one_lt_two)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact ⟨positive_kernel _ hx,(mul_pos (rpow_pos_of_pos hx p) (exp_pos _)).le⟩
    have k := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+2) 1 zero_lt_one
    apply k.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [f,kernel,rpow_add hx,div_eq_mul_inv]; ring
  rw [both h,and_iff_left T]
  have E : -1 < p ↔ -p < 1 := by constructor <;> intro <;> linarith
  rw [E]
  refine near_zero zero_lt_one (fun _ X _ Y e => h _ X.1 _ Y.1 e) zero_lt_one ?_
  have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have W := (continuous_exp.tendsto _).comp U.neg
  rw [neg_zero,exp_zero] at W
  apply W.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have P := rpow_pos_of_pos hx p
  simp only [Function.comp_apply,f,kernel,rpow_neg hx.le]; field_simp
abbrev GammaTailAndOriginThreshold := exercise_3_4_9_c -- 177:16-19

theorem exercise_3_4_18_d (p : ℝ) :
    let f := fun x : ℝ => sin (1/x)/x^p
    (Absolute f 1 (Ici 1) atTop ↔ 0 < p) ∧ ¬ Conditional f 1 (Ici 1) atTop := by
  intro f
  have H : LocalOn f (Ici 1) := local_cont ordConnected_Ici (by
    intro x hx
    have e := zero_lt_one.trans_le (mem_Ici.mp hx)
    exact ((continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id e.ne')).div
      (continuousAt_rpow_const x p (.inl e.ne')) (rpow_pos_of_pos e p).ne').continuousWithinAt)
  have N : Nonoscillatory f atTop := by
    left
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have e := zero_lt_one.trans_le hx
    have l : 1/x ≤ π := (one_div_le_one_div_of_le zero_lt_one hx).trans
      (by linarith [pi_gt_three])
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) l) (rpow_pos_of_pos e p).le
  have B := exercise_3_4_16 (infEnd 1) H N
  refine ⟨B.symm.trans ?_,fun t => t.2.2 (B.mp t.2.1).2⟩
  rw [show (0 < p) = (1 < p+1) by apply propext; constructor <;> intro <;> linarith]
  apply at_infinity H zero_lt_one
  apply (sin_quotient.comp tendsto_inv_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have P := rpow_pos_of_pos hx p
  simp only [Function.comp_apply,kernel,rpow_add_one hx.ne',f,one_div]; field_simp
abbrev SineOfReciprocalIsEventuallyPositive := exercise_3_4_18_d -- 178:40-45

end Trench.IntroductionToRealAnalysis.Chapter03
