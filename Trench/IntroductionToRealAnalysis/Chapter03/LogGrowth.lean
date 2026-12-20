import Trench.IntroductionToRealAnalysis.Chapter03.TwoTails
import Trench.IntroductionToRealAnalysis.Chapter02.SeriesModels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {a b p q : ℝ}

def weight (p q x : ℝ) := log x^q/x^p

theorem weight_pos (p q : ℝ) (h : 1 < a) : 0 < weight p q a :=
  div_pos (rpow_pos_of_pos (log_pos h) _) (rpow_pos_of_pos (zero_lt_one.trans h) _)

theorem weight_cont (p q : ℝ) : ContinuousOn (weight p q) (Ioi 1) := by
  intro x hx
  have e := zero_lt_one.trans (mem_Ioi.mp hx)
  exact (((continuousAt_log e.ne').rpow_const (.inl (log_pos hx).ne')).div
    (continuousAt_rpow_const _ _ (.inl e.ne')) (rpow_pos_of_pos e _).ne').continuousWithinAt

theorem weight_small (e : b < p) (q : ℝ) :
    Tendsto (fun x => weight p q x/kernel b x) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_rpow_atTop q (sub_pos.mpr e)).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [weight,kernel,rpow_sub hx,div_eq_mul_inv,inv_inv,mul_inv_rev]; ring

theorem weight_tail (e : 1 < a) (p q : ℝ) :
    Conv (weight p q) a atTop ↔ 1 < p ∨ (p = 1 ∧ q < -1) := by
  have h := zero_lt_one.trans e
  have I := local_cont ordConnected_Ici ((weight_cont p q).mono (Ici_subset_Ioi.mpr e))
  have J (b : ℝ) : LocalOn (kernel b) (Ici a) :=
    fun _ X _ Y l => power_local b _ (h.trans_le X) _ (h.trans_le Y) l
  have K (b : ℝ) : Conv (kernel b) a atTop ↔ 1 < b :=
    (shift_tail (power_local b) (mem_Ioi.mpr h) (mem_Ioi.mpr zero_lt_one) (Ioi_mem_atTop 0)).trans (conv_power b)
  rcases lt_trichotomy 1 p with l|rfl|l
  · obtain ⟨b,u,v⟩ := exists_between l
    exact iff_of_true (theorem_3_4_7_c (infEnd a) I (J b) (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx using
        ⟨positive_kernel _ (zero_lt_one.trans (mem_Ioi.mp hx)),(weight_pos p q hx).le⟩)
      (weight_small v q) ((K _).mpr u)) (.inl l)
  · have W : (∃ L, HasTail (fun t => 1/(t*log t^(-q))) a L) ↔ 1 < -q := by
      simpa [logProduct,Chapter02.p106_l63] using exercise_3_4_10 (a := a) 0 (-q)
        (fun x hx => log_pos (e.trans_le hx))
    have E : EqOn (weight 1 q) (fun t => 1/(t*log t^(-q))) (Ici a) := by
      intro x hx
      simp [weight,rpow_neg (log_pos (e.trans_le hx)).le,div_eq_mul_inv,mul_comm]
    rw [tail_congr I E]
    have T : Conv (fun t => 1/(t*log t^(-q))) a atTop ↔ 1 < -q := by
      rw [← W]
      exact exists_congr fun L => ⟨fun t =>
        ⟨fun _ hx => (p188_l43 (I _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hx) hx) (E.mono Icc_subset_Ici_self)).1,t⟩,fun t => t.2⟩
    rw [T]; simp; constructor <;> intro <;> linarith
  have t : Tendsto (fun x => kernel 1 x/weight p q x) atTop (𝓝 0) := by
    apply (isLittleO_log_rpow_rpow_atTop (-q) (sub_pos.mpr l)).tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp only [weight,kernel,rpow_neg (log_pos hx).le,rpow_sub (zero_lt_one.trans (mem_Ioi.mp hx)),
      div_eq_mul_inv,one_mul,mul_inv_rev,inv_inv]; ring
  exact iff_of_false (fun k => (lt_irrefl (1:ℝ)) ((K 1).mp
    (theorem_3_4_7_c (infEnd a) (J 1) I (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx using
        ⟨weight_pos p q hx,(positive_kernel _ (zero_lt_one.trans (mem_Ioi.mp hx))).le⟩) t k)))
    (by simp [l.not_gt,l.ne])

theorem exercise_3_4_25_d (p : ℝ) :
    let f := fun x : ℝ => log x^p
    ¬ (∃ L, EndsAt f (Ioi 1) 2 L) ∧ ¬ (∃ L, EndsAt (fun x => |f x|) (Ioi 1) 2 L) := by
  intro f
  have n : ¬ Conv f 2 atTop := by
      have k := weight_tail one_lt_two 0 p
      unfold weight at k
      simpa [f,show ¬(1:ℝ)<0 by norm_num] using k
  have T {g : ℝ → ℝ} (k : EqOn f g (Ioi 1)) : ¬ ∃ L, EndsAt g (Ioi 1) 2 L := by
    rintro ⟨L,t⟩
    obtain ⟨_,_,u,_,v,_⟩ := (ends_congr k (mem_Ioi.mpr one_lt_two) ordConnected_Ioi).mpr t
    apply n; refine ⟨u,Metric.tendsto_nhds.mpr ?_⟩
    intro ε h
    obtain ⟨x,hx,w⟩ := v ε h
    filter_upwards [eventually_ge_atTop x] with y hy
    rw [Real.dist_eq]; exact w _ ((show 1 < x from hx).trans_le hy) hy
  exact ⟨T (fun _ _ => rfl),T (fun x hx => (abs_of_pos (rpow_pos_of_pos (log_pos hx) p)).symm)⟩
abbrev NoLogMomentOnUpperRay := exercise_3_4_25_d -- 179:31-34

theorem exercise_3_4_11_d (p q : ℝ) :
    (∃ L, SplitLimit (fun x => log (1+x)^p*log x^q/x^(p+q)) (Ioi 1)
      (𝓝[>] 1) atTop 2 L) ↔ -1 < q ∧ 1 < p+q := by
  let f := fun x : ℝ => log (1+x)^p*log x^q/x^(p+q)
  have C : ContinuousOn f (Ioi 1) := by
    intro x hx
    have h := zero_lt_one.trans (mem_Ioi.mp hx)
    have A := log_pos (lt_add_of_pos_right 1 h)
    have B := log_pos hx
    apply ContinuousWithinAt.div
    · exact ((((continuousWithinAt_const (b := (1:ℝ))).add continuousWithinAt_id).log (show 1 + x ≠ 0 by positivity)).rpow_const (.inl A.ne')).mul ((continuousWithinAt_id.log h.ne').rpow_const (.inl B.ne'))
    · exact continuousWithinAt_id.rpow_const (.inl h.ne')
    exact (rpow_pos_of_pos h _).ne'
  have I := local_cont ordConnected_Ioi C
  have K : Conv f 2 atTop ↔ 1 < p+q := by
    have R : Tendsto (fun x => log (1+x)/log x) atTop (𝓝 1) := by
      have T := ((Chapter02.example_2_4_7.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul
        tendsto_log_atTop.inv_tendsto_atTop).add_const 1
      norm_num at T
      apply T.congr'
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have e := zero_lt_one.trans hx
      have v := log_pos hx
      rw [show log (1+x) = log (1+1/x)+log x by
        rw [← log_mul (by positivity) e.ne']; congr 1; field_simp; ring]
      field_simp
    have W : Tendsto (fun x => f x/weight (p+q) (p+q) x) atTop (𝓝 1) := by
      have T := R.rpow_const (p := p) (.inl one_ne_zero)
      rw [one_rpow] at T
      apply T.congr'
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have e := zero_lt_one.trans hx
      have v := log_pos hx
      have a := rpow_pos_of_pos v q
      have b := rpow_pos_of_pos e (p+q)
      unfold f weight
      rw [div_rpow (log_pos (lt_add_of_pos_right 1 e)).le v.le,rpow_add v]
      field_simp
    rw [(theorem_3_4_7_a (infEnd 2) (local_cont ordConnected_Ici
      (C.mono (Ici_subset_Ioi.mpr one_lt_two))) (local_cont ordConnected_Ici
      ((weight_cont _ _).mono (Ici_subset_Ioi.mpr one_lt_two)))
      ((eventually_gt_atTop 1).mono fun _ h => weight_pos _ _ h) zero_lt_one W).1,
      weight_tail one_lt_two]
    exact or_iff_left (fun w => by linarith [w.1,w.2])
  let g := fun x => f (1+x)
  have H := local_cont ordConnected_Ioc (C.comp (f := fun x => 1+x) (continuousOn_const.add continuousOn_id)
    (show MapsTo (fun x => 1+x) (Ioc 0 1) (Ioi 1) from fun x h => lt_add_of_pos_right _ h.1))
  have J : Origin g 1 ↔ -1 < q := by
    rw [show (-1 < q) = (-q < 1) by apply propext; constructor <;> intro <;> linarith]
    refine near_zero zero_lt_one H (rpow_pos_of_pos (log_pos one_lt_two) p) ?_
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have W := ((((U.const_add 1).const_add 1).log (by norm_num)).rpow_const
      (p := p) (.inl (by norm_num))).mul
        ((Chapter02.theorem_2_1_6.mp Chapter02.exercise_2_4_6).2.rpow_const
          (p := q) (.inl one_ne_zero))
    have T := W.div ((U.const_add 1).rpow_const (p := p+q) (.inl (by norm_num))) (by simp)
    norm_num at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    unfold g f
    simp only [Pi.div_apply,Pi.mul_apply]
    rw [div_rpow (log_pos (lt_add_of_pos_right 1 hx)).le hx.le,kernel,rpow_neg hx.le]
    simp only [one_div,inv_inv]; ring
  have A (x : ℝ) (hx : x ∈ Ioc 0 1) : area g x 1 = area f (1+x) 2 := by
    have T := theorem_3_3_17 (G := fun t => 1+t)
      (fun t _ => ((hasDerivAt_id' t).const_add 1).hasDerivWithinAt)
      (example_5_1_11 hx.2 1).1 (a := 1+x) (b := 2)
      (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (C.mono (fun _ ht => (lt_add_of_pos_right 1 hx.1).trans_le ht.1))
    norm_num [g] at T ⊢
    exact T.2
  rw [← K,← J]
  constructor
  · rintro ⟨_,_,_,X,Y,l,r,_⟩
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have T : Tendsto (fun x : ℝ => 1+x) (𝓝[>] 0) (𝓝[>] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using U.const_add 1,
        eventually_mem_nhdsWithin.mono fun _ hx => mem_Ioi.mpr (lt_add_of_pos_right _ (mem_Ioi.mp hx))⟩
    exact ⟨⟨X,zero_lt_one,fun _ hx => H _ hx _ ⟨zero_lt_one,le_rfl⟩ hx.2,
      (l.comp T).congr' (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using
        (A x hx).symm)⟩,Y,r⟩
  rintro ⟨⟨X,_,_,l⟩,Y,r⟩
  have U : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have T : Tendsto (fun x : ℝ => x-1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using U.sub_const 1,
      eventually_mem_nhdsWithin.mono fun _ hx => mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hx))⟩
  refine ⟨_,mem_Ioi.mpr one_lt_two,I,X,Y,(l.comp T).congr' ?_,r,rfl⟩
  filter_upwards [T.eventually (Ioc_mem_nhdsGT zero_lt_one)] with x hx
  simpa using A (x-1) hx
abbrev TwoLogMomentsAtOneAndInfinity := exercise_3_4_11_d -- 177:66-71

theorem exercise_3_4_11_e (p q : ℝ) :
    Conv (fun x => (log (1+x)-log x)^q/x^p) 1 atTop ↔ 1 < p+q := by
  have P (x : ℝ) (h : 0 < x) : 0 < log (1+x)-log x :=
    sub_pos.mpr (log_lt_log h (lt_add_of_pos_left _ zero_lt_one))
  apply at_infinity _ zero_lt_one
  · have T := Chapter02.example_2_4_7.rpow_const (p := q) (.inl one_ne_zero)
    rw [one_rpow] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have E : log (1+1/x) = log (1+x)-log x := by
      rw [← log_div (by positivity) hx.ne',show (1+x)/x = 1+1/x by field_simp; ring]
    rw [E,mul_rpow hx.le (P x hx).le,kernel,rpow_add hx]
    have v := rpow_pos_of_pos hx p
    field_simp
  apply local_cont ordConnected_Ici
  intro x hx
  have e := zero_lt_one.trans_le (mem_Ici.mp hx)
  have z := P x e
  apply ContinuousWithinAt.div
  · apply ContinuousWithinAt.rpow_const
    · fun_prop (disch := positivity)
    exact .inl z.ne'
  · exact continuousWithinAt_id.rpow_const (.inl e.ne')
  exact (rpow_pos_of_pos e _).ne'
abbrev LogIncrementHasReciprocalOrder := exercise_3_4_11_e -- 177:72-76

theorem exercise_3_4_11_f (p q : ℝ) :
    (∃ L, SplitLimit (fun x : ℝ => (x-sin x)^q/x^p) (Ioi 0) (𝓝[>] 0) atTop 1 L) ↔
      q+1 < p ∧ p < 3*q+1 := by
  let f := fun x : ℝ => (x-sin x)^q/x^p
  have H : LocalOn f (Ioi 0) := local_cont ordConnected_Ioi (by
    intro x hx
    have e : 0 < x := hx
    have z := sub_pos.mpr (sin_lt e)
    exact ((continuousWithinAt_id.sub continuous_sin.continuousWithinAt).rpow_const (.inl z.ne')).div (continuousWithinAt_id.rpow_const (.inl e.ne')) (rpow_pos_of_pos e p).ne')
  have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Y : Tendsto (fun x => (x-sin x)/x^3) (𝓝[>] 0) (𝓝 (1/6)) := by
    have W := (((Chapter02.theorem_2_1_6.mp Chapter02.exercise_2_4_32).2.mul
      (U.pow 2)).const_sub (1/6))
    norm_num at W
    apply W.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp; ring
  have Z : Tendsto (fun x => (x-sin x)/x) atTop (𝓝 1) := by
    have T := (bounded_zero (Eventually.of_forall abs_sin_le_one)
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_sub 1
    rw [sub_zero] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  rw [both H,and_comm,show (q+1 < p) = (1 < p-q) by apply propext; constructor <;> intro <;> linarith,
    show (p < 3*q+1) = (p-3*q < 1) by apply propext; constructor <;> intro <;> linarith]
  apply and_congr
  · refine at_infinity (fun _ X _ Y e => H _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e)
      zero_lt_one ?_
    have T := Z.rpow_const (p := q) (.inl one_ne_zero)
    rw [one_rpow] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have w := rpow_pos_of_pos hx p
    unfold f; rw [div_rpow (sub_pos.mpr (sin_lt hx)).le hx.le,kernel,rpow_sub hx]; field_simp
  refine near_zero zero_lt_one (fun _ X _ Y e => H _ X.1 _ Y.1 e)
    (rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/6) q) ?_
  apply (Y.rpow_const (.inl (by norm_num))).congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have w := rpow_pos_of_pos hx p
  unfold f
  rw [div_rpow (sub_pos.mpr (sin_lt hx)).le (by positivity),kernel,rpow_sub hx,rpow_mul hx.le,
    show x^(3:ℝ) = x^3 by norm_cast]
  field_simp
abbrev SineDeficitChangesFromCubicToLinear := exercise_3_4_11_f -- 177:77-82

end Trench.IntroductionToRealAnalysis.Chapter03
