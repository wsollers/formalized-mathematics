import Trench.IntroductionToRealAnalysis.Chapter03.Blocks

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Chapter03.Darboux Set Filter Real
open scoped Topology
variable {p q a b : ℝ}

theorem power_local (p : ℝ) : LocalOn (kernel p) (Ioi 0) :=
  fun _ hx _ _ e => continuousRI e (kernelContinuous p hx)

theorem positive_kernel (p : ℝ) {x : ℝ} (h : 0 < x) : 0 < kernel p x :=
  one_div_pos.mpr (rpow_pos_of_pos h _)

theorem example_3_4_3 (p : ℝ) :
    LocalOn (kernel p) (Ici 1) ∧
    (∀ c ≥ 1, p ≠ 1 → area (kernel p) 1 c = (c^(1-p)-1)/(1-p)) ∧
    (1 < p → HasTail (kernel p) 1 (1/(p-1))) ∧
    (p ≤ 1 → Tendsto (area (kernel p) 1) atTop atTop) := by
  have i (p : ℝ) : LocalOn (kernel p) (Ici 1) :=
    fun _ hx _ _ e => continuousRI e (kernelContinuous p (zero_lt_one.trans_le hx))
  refine ⟨i p,fun c hc hp => ?_,upperPower,fun hp => ?_⟩
  · rw [kernelArea zero_lt_one hc hp,one_rpow,sub_div]
  apply theorem_3_4_6_b (infEnd 1) (i 1) (i p) _ kernelOneDiverges.1
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact one_div_le_one_div_of_le (rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (rpow_le_rpow_of_exponent_le hx hp)
abbrev PowerAtInfinityIncludingNegativeOrders := @example_3_4_3 -- 164:39-75

theorem conv_power (p : ℝ) : Conv (kernel p) 1 atTop ↔ 1 < p := by
  refine ⟨fun ⟨L,t⟩ => lt_of_not_ge (fun h => ?_),fun w => ⟨_,(upperPower w).2⟩⟩
  exact not_tendsto_nhds_of_tendsto_atTop ((example_3_4_3 p).2.2.2 h) L t

theorem p170_l11 (p : ℝ) :
    (p < 1 → AtLeft (kernel p) 0 1 (1/(1-p))) ∧
    (1 ≤ p → Tendsto (fun x => area (kernel p) x 1) (𝓝[>] 0) atTop) := by
  constructor
  · intro h
    refine ⟨zero_lt_one,fun _ i => continuousRI i.2 (kernelContinuous p i.1),?_⟩
    have t : Tendsto (fun x : ℝ => x^(1-p)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow (sub_pos.mpr h).ne'] using
        ((continuousAt_rpow_const 0 (1-p) (.inr (sub_pos.mpr h).le)).continuousWithinAt
          (s := Ioi 0)).tendsto
    have k := (t.div_const (1-p)).const_sub (1/(1-p))
    rw [zero_div,sub_zero] at k
    apply k.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    rw [kernelArea hx.1 hx.2 h.ne,one_rpow]
  intro h
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,kernelOneDiverges.2.eventually (eventually_ge_atTop M)]
    with x hx k
  exact k.trans ((continuousRI hx.2 (kernelContinuous 1 hx.1)).mono
    (continuousRI hx.2 (kernelContinuous p hx.1)) (fun y hy =>
      one_div_le_one_div_of_le (rpow_pos_of_pos (hx.1.trans_le hy.1) _)
        (rpow_le_rpow_of_exponent_ge (hx.1.trans_le hy.1) hy.2 h)))
abbrev PowerAtZeroAllOrders := p170_l11 -- 170:11-17

theorem example_3_4_2 (p : ℝ) :
    let f := fun x => kernel p (1-x)
    LocalOn f (Ico 0 1) ∧
    (∀ c ∈ Ico 0 1, area f 0 c = area (kernel p) (1-c) 1) ∧
    (p < 1 → AtRight f 0 1 (1/(1-p))) ∧
    (1 ≤ p → Tendsto (area f 0) (𝓝[<] 1) atTop) := by
  intro f
  have C : ContinuousOn f (Ico 0 1) := by
    intro x hx
    exact (continuousAt_const.div
      ((continuousAt_rpow_const (1-x) p (.inl (sub_pos.mpr hx.2).ne')).comp
        (continuousAt_const.sub continuousAt_id))
      (rpow_pos_of_pos (sub_pos.mpr hx.2) p).ne').continuousWithinAt
  have i := local_cont ordConnected_Ico C
  have A (c : ℝ) (hc : c ∈ Ico 0 1) : area f 0 c = area (kernel p) (1-c) 1 := by
    have w := theorem_3_3_17 (G := fun t => 1-t)
      (fun t _ => (hasDerivAt_id' t).const_sub 1 |>.hasDerivWithinAt)
      (constantArea hc.1 (-1)).1 (fun x hx => show 1-x ∈ Icc (1-c) 1 from
        ⟨by linarith [hx.2],by linarith [hx.1]⟩) (kernelContinuous p (sub_pos.mpr hc.2))
    have k := RI.neg (i _ ⟨le_rfl,zero_lt_one⟩ c hc hc.1)
    have e := w.2
    simp only [mul_neg_one,sub_zero] at e
    rw [k.2,(reversal (kernel p) 1 (1-c)).1] at e
    exact neg_injective e
  have L : Tendsto (fun c : ℝ => 1-c) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have t : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using t.const_sub 1,
      by filter_upwards [self_mem_nhdsWithin] with c hc using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hc))⟩
  have B : (fun c => area (kernel p) (1-c) 1) =ᶠ[𝓝[<] 1] area f 0 := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x hx using (A x hx).symm
  exact ⟨i,A,fun h => ⟨zero_lt_one,fun _ hx => i _ ⟨le_rfl,zero_lt_one⟩ _ hx hx.1,
    (((p170_l11 p).1 h).2.2.comp L).congr' B⟩,fun h => (((p170_l11 p).2 h).comp L).congr' B⟩
abbrev ShiftedEndpointPower := example_3_4_2 -- 164:3-38

theorem p164_l05 (c : ℝ) (h : c ∈ Ico (0:ℝ) 1) :
    (∀ p : ℝ, p ≠ 1 → area (fun x => kernel p (1-x)) 0 c =
      ((1-c)^(1-p)-1)/(p-1)) ∧
    area (fun x => kernel 1 (1-x)) 0 c = -log (1-c) := by
  have w := sub_pos.mpr h.2
  have e : 1-c ≤ 1 := sub_le_self _ h.1
  constructor
  · intro p hp
    rw [(example_3_4_2 p).2.1 c h,kernelArea w e hp,one_rpow,
      show 1-p = -(p-1) by ring,div_neg,div_neg,sub_div]
    ring
  rw [(example_3_4_2 1).2.1 c h,show kernel 1 = fun t => 1/t by ext t; simp [kernel],
    logArea w zero_lt_one,log_one,zero_sub]
abbrev FiniteCutoffsForShiftedPowers := p164_l05 -- 164:5-38

theorem p164_l61 (c : ℝ) (hc : 1 ≤ c) : area (kernel 1) 1 c = log c := by
  rw [show kernel 1 = fun t => 1/t by ext t; simp [kernel],
    logArea zero_lt_one (zero_lt_one.trans_le hc),log_one,sub_zero]
abbrev LogarithmicCutoffAtCriticalOrder := p164_l61 -- 164:61-68

theorem example_3_4_8 (p : ℝ) :
    let f := fun x => (2+sin (π*x))*kernel p (1-x)
    (p < 1 → Conv f 0 (𝓝[<] 1)) ∧ (1 ≤ p → Tendsto (area f 0) (𝓝[<] 1) atTop) := by
  intro f
  let E := finiteEnd (a := 0) (b := 1) zero_lt_one
  obtain ⟨i,_,l,w⟩ := example_3_4_2 p
  have C : Continuous (fun x : ℝ => 2+sin (π*x)) := by fun_prop
  have j : LocalOn f (Ico 0 1) := fun _ X _ Y e =>
    (continuousRI e C.continuousOn).mul (i _ X _ Y e)
  have B : ∀ᶠ x in 𝓝[<] (1:ℝ), kernel p (1-x) ≤ f x ∧ f x ≤ 3*kernel p (1-x) := by
    filter_upwards [E.mem] with x hx
    have z := positive_kernel p (sub_pos.mpr hx.2)
    unfold f; constructor <;> nlinarith [neg_one_le_sin (π*x),sin_le_one (π*x)]
  refine ⟨fun h => theorem_3_4_6_a E j (g := fun t => 3*kernel p (1-t))
    (fun _ X _ Y e => ((i _ X _ Y e).scale 3).1) ?_ (scaled E i ⟨_,(l h).2.2⟩ 3),
    fun h => theorem_3_4_6_b E i j (B.mono fun _ z => z.1) (w h)⟩
  filter_upwards [E.mem,B] with x hx z
  exact ⟨(positive_kernel p (sub_pos.mpr hx.2)).le.trans z.1,z.2⟩
abbrev SinePerturbationPreservesEndpointThreshold := example_3_4_8 -- 167:35-65

theorem p169_l27 :
    Tendsto (fun x : ℝ => (1/x)/(1/x^2)) atTop atTop ∧
    Tendsto (fun x : ℝ => (1/x^2)/(1/x)) atTop (𝓝 0) ∧
    ¬ Conv (fun x => 1/x) 1 atTop ∧ Conv (fun x => 1/x^2) 1 atTop := by
  refine ⟨tendsto_id.congr' ?_,tendsto_inv_atTop_zero.congr' ?_,?_,⟨_,(squareTail zero_lt_one).2⟩⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx; field_simp <;> rfl
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx; field_simp <;> rfl
  have h := (not_congr (conv_power 1)).mpr (lt_irrefl _)
  unfold kernel at h
  simpa using h
abbrev ZeroOrInfiniteRatiosDoNotGiveEquivalence := p169_l27 -- 169:27-35

def p176_l11 (f : ℝ → ℝ) (a b : ℝ) := ∃ g, EqOn f g (Ioo a b) ∧ RI g a b
abbrev ProperAfterFillingEnds := p176_l11 -- 176:10-13

def p162_l33 (f : ℝ → ℝ) (a b : ℝ) :=
  (∃ L, AtLeft f a b L) ∧ ¬ ProperAfterFillingEnds f a b
abbrev StrictlyImproperAtLeft := p162_l33 -- 162:31-37

theorem exercise_3_4_4_d (p : ℝ) :
    (ProperAfterFillingEnds (kernel p) 0 1 ↔ p ≤ 0) ∧
    ((∃ L, AtLeft (kernel p) 0 1 L) ↔ p < 1) ∧
    (p < 1 → AtLeft (kernel p) 0 1 (1/(1-p))) := by
  have t := (p170_l11 p).1
  refine ⟨⟨?_,?_⟩,⟨?_,fun w => ⟨_,t w⟩⟩,t⟩
  · rintro ⟨g,h,i⟩
    by_contra! w
    obtain ⟨M,_,k⟩ := absoluteBound i.2.1
    obtain ⟨x,hx,z⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos w)).eventually (eventually_gt_atTop M))).exists
    have H := k x (Ioo_subset_Icc_self hx)
    rw [← h hx,kernel,one_div,← rpow_neg hx.1.le] at H
    exact z.not_ge ((le_abs_self _).trans H)
  · intro w
    refine ⟨fun x => x^(-p),fun x hx => by dsimp only; rw [kernel,one_div,rpow_neg hx.1.le],
      continuousRI zero_le_one ?_⟩
    exact fun _ _ => (continuousAt_rpow_const _ _ (.inr (neg_nonneg.mpr w))).continuousWithinAt
  rintro ⟨L,_,_,w⟩
  exact lt_of_not_ge fun h => not_tendsto_nhds_of_tendsto_atTop ((p170_l11 p).2 h) _ w
abbrev UnitPowerProperAndImproperClasses := exercise_3_4_4_d -- 176:36-39

theorem answer_3_4_4_d (p : ℝ) :
    StrictlyImproperAtLeft (kernel p) 0 1 ↔ 0 < p ∧ p < 1 := by
  obtain ⟨h,k,_⟩ := exercise_3_4_4_d p
  rw [StrictlyImproperAtLeft,p162_l33,k,h,not_le,and_comm]
abbrev SingularOnlyUnitPowerRange := answer_3_4_4_d -- 564:18-21

theorem exercise_3_4_4_e (p : ℝ) :
    ¬ ∃ L, SplitLimit (kernel p) (Ioi 0) (𝓝[>] 0) atTop 1 L := by
  rintro ⟨_,_,_,L,K,h,t,_⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    ((p170_l11 p).2 ((conv_power p).mp ⟨K,t⟩).le) L h
abbrev NoSinglePowerOnEntirePositiveRay := exercise_3_4_4_e -- 176:40-43

theorem exercise_3_4_8_f (p : ℝ) :
    ¬ ∃ L, SplitLimit (fun x => kernel p x*(2+sin x)) (Ioi 0) (𝓝[>] 0) atTop 1 L := by
  rintro ⟨_,_,i,L,K,h,t,_⟩
  have m (x : ℝ) (e : 0 < x) : kernel p x ≤ kernel p x*(2+sin x) := by
    nlinarith [positive_kernel p e,neg_one_le_sin x]
  have w : 1 < p := (conv_power p).mp (theorem_3_4_6_a (infEnd 1) (example_3_4_3 p).1
    (fun _ X _ Y e => i _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using
      ⟨(positive_kernel p hx).le,m x hx⟩) ⟨K,t⟩)
  apply not_tendsto_nhds_of_tendsto_atTop _ L h
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    ((p170_l11 p).2 w.le).eventually (eventually_ge_atTop M)] with x hx z
  exact z.trans ((power_local p _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2).mono (i _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2)
    fun y hy => m y (hx.1.trans_le hy.1))
abbrev BoundedPositiveSineFactorCannotFixBothEnds := exercise_3_4_8_f -- 176:130-133

end Trench.IntroductionToRealAnalysis.Chapter03
