import Trench.IntroductionToRealAnalysis.Chapter03.Asymptotics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology

theorem exercise_3_4_8_a :
    Tendsto (area (fun x => (log x+sin x)/√x) 1) atTop atTop := by
  have C : ContinuousOn (fun x => (log x+sin x)/√x) (Ici (1:ℝ)) := by
    intro x hx
    have e := zero_lt_one.trans_le (mem_Ici.mp hx)
    exact (((continuousAt_log e.ne').add continuous_sin.continuousAt).div
      continuous_sqrt.continuousAt (sqrt_pos.mpr e).ne').continuousWithinAt
  apply theorem_3_4_6_b (infEnd 1) (example_3_4_3 1).1 (local_cont ordConnected_Ici C) _
    p214_l66.1
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop 2)] with x hx k
  have e := zero_lt_one.trans_le hx
  have j : √x ≤ x := by nlinarith [sq_sqrt e.le]
  rw [kernel,rpow_one]
  exact (one_div_le_one_div_of_le (sqrt_pos.mpr e) j).trans
    (div_le_div_of_nonneg_right (by linarith [neg_one_le_sin x]) (sqrt_nonneg _))
abbrev LogDominatesSineAtInfinity := exercise_3_4_8_a -- 176:102-109

theorem exercise_3_4_8_c :
    Tendsto (area (fun x => (1+cos x^2)/√(1+x^2)) 0) atTop atTop := by
  let f := fun x => (1+cos x^2)/√(1+x^2)
  have h : LocalOn f (Ici 0) := local_cont ordConnected_Ici (by
    intro x hx; apply ContinuousAt.continuousWithinAt; unfold f; fun_prop (disch := positivity))
  have I : LocalOn f (Ici 1) := fun _ X _ Y e =>
    h _ (mem_Ici.mpr (zero_le_one.trans (mem_Ici.mp X))) _ (mem_Ici.mpr (zero_le_one.trans (mem_Ici.mp Y))) e
  have D : ¬ Conv f 1 atTop := by
    intro C
    apply (not_congr (conv_power 1)).mpr (lt_irrefl _)
    apply theorem_3_4_6_a (infEnd 1) (example_3_4_3 1).1 (g := fun x => 2*f x)
      (fun _ X _ Y e => ((I _ X _ Y e).scale _).1) _ (scaled (infEnd 1) I C 2)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have e := zero_lt_one.trans_le hx
    refine ⟨(positive_kernel _ e).le,?_⟩
    rw [kernel,rpow_one]
    unfold f
    rw [← mul_div_assoc,div_le_div_iff₀ e (by positivity)]
    have w : √(1+x^2) ≤ 2*x := by nlinarith [sq_sqrt (show 0 ≤ 1+x^2 by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (cos x)) e.le]
  apply (p168_l10 (infEnd 0) h (Eventually.of_forall fun x => by unfold f; positivity)).mp
  rintro ⟨L,t⟩
  exact D ⟨_,(p215_l24 h (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (Ici_mem_atTop 0)).1.mp t⟩
abbrev CosineSquareCannotRemoveLogDivergence := exercise_3_4_8_c -- 176:115-121

theorem exercise_3_4_8_d :
    ∃ L, SplitLimit (fun x => (4+cos x)/((1+x)*√x)) (Ioi 0) (𝓝[>] 0) atTop 1 L := by
  let f := fun x => (4+cos x)/((1+x)*√x)
  have H : LocalOn f (Ioi 0) := local_cont ordConnected_Ioi (by
    intro x hx
    have e : 0 < x := hx
    unfold f; apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity))
  have b (x : ℝ) : 0 < 4+cos x ∧ 4+cos x ≤ 5 := by
    constructor <;> linarith [neg_one_le_cos x,cos_le_one x]
  rw [both H]
  constructor
  · apply origin_compare zero_lt_one (fun _ X _ Y e => H _ X.1 _ Y.1 e)
      (g := kernel (1/2)) (L := 5) (fun _ X _ Y e => power_local _ _ X.1 _ Y.1 e)
      _ ((exercise_3_4_4_d _).2.1.mpr (by norm_num))
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine ⟨(div_pos (b x).1 (by positivity)).le,?_⟩
    unfold f
    rw [kernel,← sqrt_eq_rpow,← mul_div_assoc,mul_one]
    exact div_le_div₀ (by norm_num) (b x).2 (sqrt_pos.mpr hx)
      (le_mul_of_one_le_left (sqrt_nonneg _) (le_add_of_nonneg_right hx.le))
  have i := (example_3_4_3 (1/2+1)).1
  refine theorem_3_4_6_a (infEnd 1) (fun _ X _ Y e =>
    H _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e)
    (g := fun t => 5*kernel (1/2+1) t) (fun _ X _ Y e => ((i _ X _ Y e).scale 5).1)
    ?_ (scaled (infEnd 1) i ((conv_power _).mpr (by norm_num)) 5)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  refine ⟨(div_pos (b x).1 (by positivity)).le,?_⟩
  unfold f
  rw [kernel,rpow_add_one hx.ne',← sqrt_eq_rpow,← mul_div_assoc,mul_one,mul_comm (√x)]
  exact div_le_div₀ (by norm_num) (b x).2 (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))
abbrev HalfPowerAtZeroThreeHalvesAtInfinity := exercise_3_4_8_d -- 176:122-125

theorem exercise_3_4_8_e :
    HasTail (fun x => (x^27+sin x)*exp (-x)) 0 ((Nat.factorial 27 : ℝ)+1/2) := by
  have H := exercise_3_4_5_a 27
  have K := exercise_3_4_5_b
  have E : (fun x : ℝ => (x^27+sin x)*exp (-x)) =
      (fun x => exp (-x)*x^27+exp (-x)*sin x) := by ext; ring
  rw [E]
  refine ⟨fun _ e => (theorem_3_3_1 (H.1 _ e) (K.1 _ e)).1,(H.2.add K.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
    (theorem_3_3_1 (H.1 x hx) (K.1 x hx)).2.symm
abbrev MomentPlusDampedSine := exercise_3_4_8_e -- 176:126-129

theorem exercise_3_4_11_c (p q : ℝ) :
    (∃ L, SplitLimit (fun x => x^p/(1+x^2)^q) (Ioi 0) (𝓝[>] 0) atTop 1 L) ↔
      -1 < p ∧ p < 2*q-1 := by
  let f := fun x : ℝ => x^p/(1+x^2)^q
  have H : LocalOn f (Ioi 0) := local_cont ordConnected_Ioi (by
    intro x hx; have e : 0 < x := hx
    exact ((continuousAt_rpow_const x p (.inl e.ne')).div
      ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const (Or.inl (show 1+x^2 ≠ 0 by positivity)))
      (show (1+x^2)^q ≠ 0 by positivity)).continuousWithinAt)
  rw [both H]
  apply and_congr
  · rw [show (-1 < p) = (-p < 1) by apply propext; constructor <;> intro <;> linarith]
    refine near_zero zero_lt_one (fun _ X _ Y e => H _ X.1 _ Y.1 e) zero_lt_one ?_
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have T := (((U.pow 2).const_add 1).rpow_const (p := q) (.inl (by norm_num))).inv₀
      (by simp)
    norm_num at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have t := rpow_pos_of_pos hx p
    simp only [f,kernel,rpow_neg hx.le]; field_simp
  rw [show (p < 2*q-1) = (1 < 2*q-p) by apply propext; constructor <;> intro <;> linarith]
  refine at_infinity (fun _ X _ Y e =>
    H _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e) zero_lt_one ?_
  have T := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).rpow_const
    (p := -q) (.inl (by norm_num))
  norm_num at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have t := rpow_pos_of_pos hx p
  rw [← inv_pow,show (x⁻¹)^2+1 = (1+x^2)/x^2 by field_simp,rpow_neg (by positivity),
    div_rpow (by positivity) (by positivity),kernel,rpow_sub hx,rpow_mul hx.le,rpow_two]
  unfold f; field_simp
abbrev PolynomialScaleTwoIndependentPowers := exercise_3_4_11_c -- 177:61-65

theorem answer_3_4_11_b_counterexample :
    (1:ℝ) ∉ Iio (1:ℝ) ∧
      ∃ L, SplitLimit (fun x : ℝ => (1-x)^(1:ℝ)*(1+x)^(1:ℝ)) (Ioo (-1) 1)
        (𝓝[>] (-1)) (𝓝[<] 1) 0 L := by
  simp only [rpow_one]
  let f := fun x : ℝ => (1-x)*(1+x)
  have H : LocalOn f univ := local_cont ordConnected_univ (by unfold f; fun_prop)
  have E : (-1:ℝ) < 0 := by norm_num
  have I := H _ (mem_univ (-1)) _ (mem_univ 0) E.le
  have J := H _ (mem_univ 0) _ (mem_univ 1) zero_le_one
  refine ⟨(show (1:ℝ) ∉ Iio 1 by simp),_,⟨E,zero_lt_one⟩,fun _ _ _ _ e => H _ (mem_univ _) _ (mem_univ _) e,
    area f (-1) 0,area f 0 1,?_,?_,rfl⟩
  · exact ((exercise_3_3_15 I (right_mem_Icc.mpr E.le)).1 _ (left_mem_Icc.mpr E.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT_of_mem ⟨le_rfl,E⟩)))
  exact ((theorem_5_3_3 J).1 _ (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT_of_mem ⟨zero_lt_one,le_rfl⟩)))
abbrev UnitExponentsGiveRegularPolynomial := answer_3_4_11_b_counterexample -- 564:45-45

end Trench.IntroductionToRealAnalysis.Chapter03
