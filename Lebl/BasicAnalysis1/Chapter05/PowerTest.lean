import Lebl.BasicAnalysis1.Chapter05.Improper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Filter Set Real
open scoped Topology
variable {a b p : ℝ} {f : ℝ → ℝ}

def kernel (p x : ℝ) := 1/x^p

theorem kernelContinuous (p : ℝ) (h : 0 < a) : ContinuousOn (kernel p) (Icc a b) := by
  intro x hx
  have t := h.trans_le hx.1
  exact (continuousAt_const.div (continuousAt_rpow_const _ _ (.inl t.ne'))
    (rpow_pos_of_pos t p).ne').continuousWithinAt

theorem p215_l03 (h : 0 < a) (i : a ≤ b) (k : p ≠ 1) :
    area (kernel p) a b = b^(1-p)/(1-p)-a^(1-p)/(1-p) := by
  apply primitive i (kernelContinuous p h) (F := fun x => x^(1-p)/(1-p))
  intro t ht
  have u := h.trans_le ht.1
  convert! (hasDerivAt_rpow_const (x := t) (p := 1-p) (.inl u.ne')).div_const (1-p) using 1
  rw [show 1-p-1 = -p by ring,rpow_neg u.le,kernel,one_div]
  field_simp [sub_ne_zero.mpr (Ne.symm k)]
abbrev TruncatedPowerIntegral := @p215_l03

theorem upperPower (w : 1 < p) : HasTail (kernel p) 1 (1/(p-1)) := by
  refine ⟨fun _ h => lemma_5_2_7 h (kernelContinuous _ zero_lt_one),?_⟩
  have t := ((tendsto_rpow_neg_atTop (sub_pos.mpr w)).div_const (1-p)).sub_const (1/(1-p))
  rw [show 0/(1-p)-1/(1-p) = 1/(p-1) by rw [zero_div,zero_sub,← div_neg,neg_sub]] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [p215_l03 zero_lt_one hx w.ne',one_rpow,neg_sub]

theorem p214_l66 :
    Tendsto (area (kernel 1) 1) atTop atTop ∧
    Tendsto (fun x => area (kernel 1) x 1) (𝓝[>] 0) atTop := by
  have e : kernel 1 = fun t => 1/t := by ext t; simp [kernel]
  rw [e]
  constructor
  · apply tendsto_log_atTop.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [p207_l44 zero_lt_one hx,log_one,sub_zero]
  apply (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply,p207_l44 (show 0 < x from hx) zero_lt_one,log_one,zero_sub]
abbrev ReciprocalDivergenceAtBothEnds := p214_l66

theorem exercise_5_5_1 :
    (∀ p : ℝ, 0 < p → p ≤ 1 → ¬ ∃ L, HasTail (kernel p) 1 L) ∧
    (∀ p : ℝ, 0 < p → p < 1 → AtLeft (kernel p) 0 1 (1/(1-p))) ∧
    (∀ p : ℝ, 1 ≤ p → ¬ ∃ L, AtLeft (kernel p) 0 1 L) := by
  refine ⟨?_,?_,?_⟩
  · rintro p _ h ⟨L,_,t⟩
    rcases h.eq_or_lt with rfl|h
    · exact not_tendsto_nhds_of_tendsto_atTop p214_l66.1 L t
    apply not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (sub_pos.mpr h)) (L*(1-p)+1)
    apply ((t.mul_const _).add_const _).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [p215_l03 zero_lt_one hx h.ne,one_rpow]
    field_simp [(sub_pos.mpr h).ne']; ring
  · intro p _ h
    refine ⟨zero_lt_one,fun _ i => lemma_5_2_7 i.2 (kernelContinuous _ i.1),?_⟩
    have t : Tendsto (fun x : ℝ => x^(1-p)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow (sub_pos.mpr h).ne'] using
        (continuousAt_rpow_const 0 (1-p) (.inr (sub_pos.mpr h).le)).continuousWithinAt
          (s := Ioi 0) |>.tendsto
    have k := (t.div_const (1-p)).const_sub (1/(1-p))
    rw [zero_div,sub_zero] at k
    apply k.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    rw [p215_l03 hx.1 hx.2 h.ne,one_rpow]
  rintro p h ⟨L,_,_,t⟩
  rcases h.eq_or_lt with rfl|h
  · exact not_tendsto_nhds_of_tendsto_atTop p214_l66.2 L t
  apply not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)) (1-L*(1-p))
  apply ((t.mul_const _).const_sub _).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  rw [p215_l03 hx.1 hx.2 h.ne',one_rpow]
  field_simp [(sub_neg.mpr h).ne]; ring
abbrev EndpointPowerCases := exercise_5_5_1

theorem proposition_5_5_2 (h : 0 < p) :
    (1 < p → HasTail (kernel p) 1 (1/(p-1))) ∧
    (p ≤ 1 → ¬ ∃ L, HasTail (kernel p) 1 L) ∧
    (p < 1 → AtLeft (kernel p) 0 1 (1/(1-p))) ∧
    (1 ≤ p → ¬ ∃ L, AtLeft (kernel p) 0 1 L) :=
  ⟨upperPower,exercise_5_5_1.1 p h,exercise_5_5_1.2.1 p h,exercise_5_5_1.2.2 p⟩
abbrev ImproperPowerTest := @proposition_5_5_2

theorem squareTail (h : 0 < a) : HasTail (fun x => 1/x^2) a (1/a) := by
  have i : ContinuousOn (fun x : ℝ => 1/x^2) (Ici a) :=
    continuousOn_const.div (continuousOn_id.pow _) fun x hx => pow_ne_zero _ (h.trans_le hx).ne'
  refine ⟨fun _ e => lemma_5_2_7 e (i.mono Icc_subset_Ici_self),?_⟩
  have t := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub (1/a)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop a] with x hx
  have r := p215_l03 h hx (by norm_num : (2:ℝ) ≠ 1)
  rw [show kernel 2 = (fun x : ℝ => 1/x^2) from funext fun x => by simp [kernel]] at r
  norm_num [kernel,show (1:ℝ)-2 = -1 by norm_num,rpow_neg_one] at r
  simpa [one_div,sub_eq_add_neg,add_comm,div_neg] using r.symm

theorem HasTail.scale {L : ℝ} (t : HasTail f a L) (c : ℝ) :
    HasTail (fun x => c*f x) a (c*L) :=
  ⟨fun x e => ((t.1 x e).scale c).1,(t.2.const_mul c).congr'
    ((eventually_ge_atTop a).mono fun x e => ((t.1 x e).scale c).2.symm)⟩

theorem exercise_5_5_12_corrected (h : Ray f 1) (w : ∃ M : ℝ, ∀ t ≥ 1, |t^2*f t| ≤ M) :
    ∃ L, HasTail f 1 L := by
  obtain ⟨M,m⟩ := w
  have k (t : ℝ) (ht : 1 ≤ t) : |f t| ≤ M*(1/t^2) := by
    have i := m t ht
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),mul_comm] at i
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le ht))).mpr i
  obtain ⟨L,l,_⟩ := proposition_5_5_5_i h k ((squareTail zero_lt_one).scale M)
  exact ⟨L,l⟩
abbrev SquareDecayWithLocalIntegrability := @exercise_5_5_12_corrected

theorem exercise_5_5_12_counterexample :
    ∃ f : ℝ → ℝ, (∀ t ≥ 1, |t^2*f t| ≤ 4) ∧ ¬ ∃ L, HasTail f 1 L := by
  let f := fun t : ℝ => if 1 ≤ t ∧ t ≤ 2 then dirichlet (t-1) else 0
  refine ⟨f,fun t ht => ?_,?_⟩
  · dsimp [f]; split
    · rename_i i
      have u := example_5_1_4.1 (t-1) ⟨by linarith,by linarith [i.2]⟩
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) u.1)]
      nlinarith [i.2,mul_le_mul_of_nonneg_left u.2 (sq_nonneg t)]
    simp
  rintro ⟨L,h,_⟩
  have i := h 2 (by norm_num)
  have j := exercise_5_1_8 i 1 1 zero_lt_one
  apply example_5_1_4.2.2.2
  norm_num at j
  exact (p188_l43 j (g := dirichlet) fun t ht => by
    have w : 1 ≤ t+1 ∧ t+1 ≤ 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    dsimp only [f]
    rw [if_pos w,add_sub_cancel_right]).1
abbrev BoundedWeightedButNotLocallyIntegrable := exercise_5_5_12_counterexample

theorem example_5_5_6 :
    ∃ L, HasTail (fun x => sin (x^2)*(x+2)/(x^3+1)) 0 L := by
  let f := fun x : ℝ => sin (x^2)*(x+2)/(x^3+1)
  have r : Ray f 0 := by
    intro b e
    exact lemma_5_2_7 e (ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => by
      have := hx.1; positivity))
  have k (x : ℝ) (hx : 1 ≤ x) : |f x| ≤ 3*(1/x^2) := by
    have p := zero_lt_one.trans_le hx
    unfold f
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < x+2),abs_of_pos (by positivity : 0 < x^3+1)]
    calc
      _ ≤ (1*(x+2))/x^3 := by gcongr; exact abs_sin_le_one _; linarith
      _ ≤ (3*x)/x^3 := by apply div_le_div_of_nonneg_right _ (by positivity); linarith
      _ = _ := by field_simp
  obtain ⟨L,t,_⟩ := proposition_5_5_5_i (r.sub zero_le_one) k ((squareTail zero_lt_one).scale 3)
  exact ⟨_,r.extend zero_le_one t⟩
abbrev OscillatoryRationalTail := example_5_5_6

theorem example_5_5_9 : Whole (fun x => 1/(1+x^2)) π := by
  have i : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  refine ⟨fun _ _ _ _ e => lemma_5_2_7 e i.continuousOn,fun a => π/2-arctan a,?_,?_⟩
  · intro a _
    exact ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub_const _).congr'
      (Eventually.of_forall fun b => (everywhere i hasDerivAt_arctan a b).symm)
  convert (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_sub (π/2) using 2
  ring
abbrev CauchyKernelOnLine := example_5_5_9

theorem exercise_5_5_5 :
    let f := fun t : ℝ => 1/√|t|
    AtRight f (-1) 0 2 ∧ AtLeft f 0 1 2 ∧ (2:ℝ)+2 = 4 := by
  intro f
  have k := exercise_5_5_1.2.1 (1/2) (by norm_num) (by norm_num)
  rw [show kernel (1/2) = (fun t : ℝ => 1/√t) from funext fun t => by rw [kernel,sqrt_eq_rpow]] at k
  norm_num [-one_div] at k
  have i (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      Has f x 1 (area (fun t => 1/√t) x 1) :=
    p188_l43 (k.2.1 _ hx) fun _ j => by simp [f,abs_of_nonneg (hx.1.le.trans j.1)]
  have j (x : ℝ) (hx : x ∈ Ico (-1:ℝ) 0) :
      Has f (-1) x (area (fun t => 1/√t) (-x) 1) := by
    have z : -x ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have u := lemma_5_2_7 hx.1 (f := f) (continuousOn_const.div continuousOn_id.abs.sqrt fun t ht =>
      (sqrt_pos.mpr (abs_pos.mpr (ht.2.trans_lt hx.2).ne)).ne')
    have v := p188_l43 u (g := fun t => 1/√(-t))
      fun _ ht => by simp [f,abs_of_neg (ht.2.trans_lt hx.2)]
    have r := reflection (f := fun t => 1/√t) (by simpa using k.2.1 _ z) v.1
    rw [neg_neg] at r
    exact ⟨u,v.2.symm.trans r⟩
  refine ⟨⟨by norm_num,fun x hx => (j x hx).1,?_⟩,
    ⟨zero_lt_one,fun x hx => (i x hx).1,k.2.2.congr' ?_⟩,by norm_num⟩
  · have t : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Iio 0))).neg,
        (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp h))⟩
    exact (k.2.2.comp t).congr' ((eventually_mem_set.mpr (Ico_mem_nhdsLT (by norm_num : (-1:ℝ) < 0))).mono
      fun x hx => (j x hx).2.symm)
  exact (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).mono fun x hx => (i x hx).2.symm
abbrev SplitSquareRootSingularity := exercise_5_5_5

end Lebl.BasicAnalysis1.Chapter05
