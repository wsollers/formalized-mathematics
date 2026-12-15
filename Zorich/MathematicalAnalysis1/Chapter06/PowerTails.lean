import Zorich.MathematicalAnalysis1.Chapter06.Improper

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b I p : ℝ}

def reciprocalPower (p x : ℝ) := 1/x^p
lemma powerLocal (p : ℝ) (h : 0 < a) (l : a < b) : Proper (reciprocalPower p) a b := by
  apply corollary_6_1_1 l
  intro t ht
  have ht' := h.trans_le ht.1
  exact continuousWithinAt_const.div (continuousWithinAt_id.rpow_const (Or.inl ht'.ne'))
    (rpow_pos_of_pos ht' _).ne'

-- 414:12-27 claim PowerCut | Positive endpoints. Keep the exceptional logarithmic primitive.
theorem p414_l12 (p : ℝ) (h : 0 < a) (u : 0 < b) :
    p380_l77 (reciprocalPower p) a b =
      if p = 1 then log (b/a) else (b^(1-p)-a^(1-p))/(1-p) := by
  have n (x) (hx : x ∈ uIcc a b) : 0 < x := (lt_min h u).trans_le hx.1
  have z : (0:ℝ) ∉ uIcc a b := fun hx => lt_irrefl _ (n 0 hx)
  unfold p380_l77 reciprocalPower
  split
  · next e => simp [e,integral_inv z,one_div]
  · next e =>
    rw [integral_congr (show EqOn (fun x : ℝ => 1/x^p) (fun x => x^(-p)) (uIcc a b)
      from fun x hx => by dsimp only; rw [rpow_neg (n _ hx).le,one_div]),
      integral_rpow (Or.inr ⟨fun eq => e (by linarith),z⟩),show -p+1 = 1-p by ring]

-- 414:4-44 example PowerAtInfinity | (6.69) Classification and exact value. A finite limit would also force the scaled endpoint power to have a finite limit.
theorem example_6_5_1 : HasTail (reciprocalPower p) 1 .infinity I ↔
    1 < p ∧ I = 1/(p-1) := by
  rw [p415_l56]
  have L (h : 1 < p) : Tendsto (p380_l77 (reciprocalPower p) 1) atTop (𝓝 (1/(p-1))) := by
    have T := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).sub_const 1).div_const (1-p)
    rw [show ((0:ℝ)-1)/(1-p) = 1/(p-1) by field_simp [h.ne,h.ne',sub_ne_zero.mpr h.ne,sub_ne_zero.mpr h.ne'] <;> ring] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    rw [p414_l12 p one_pos hb,if_neg h.ne',one_rpow,show -(p-1) = 1-p by ring]
  constructor
  · rintro ⟨_,D⟩
    rcases lt_trichotomy 1 p with h|rfl|h
    · exact ⟨h,tendsto_nhds_unique D (L h)⟩
    · exfalso; apply not_tendsto_nhds_of_tendsto_atTop tendsto_log_atTop I
      apply D.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
      simp [p414_l12 1 one_pos hb]
    exfalso
    apply not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (sub_pos.mpr h)) (I*(1-p)+1)
    apply ((D.mul_const (1-p)).add_const 1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    rw [p414_l12 p one_pos hb,if_neg h.ne,one_rpow,div_mul_cancel₀ _ (sub_pos.mpr h).ne',
      sub_add_cancel]
  rintro ⟨h,rfl⟩; exact ⟨fun _ l => powerLocal p one_pos l,L h⟩

-- 415:4-34 example PowerAtZero | (6.70) The threshold reverses at the lower end.
theorem example_6_5_2 : p414_l58 (reciprocalPower p) 0 1 I ↔ p < 1 ∧ I = 1/(1-p) := by
  have L (h : p < 1) :
      Tendsto (fun a => ∫ t in a..(1:ℝ), reciprocalPower p t) (𝓝[>] 0) (𝓝 (1/(1-p))) := by
    have T : Tendsto (fun t : ℝ => t^(1-p)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow (sub_pos.mpr h).ne'] using ((continuous_id.rpow_const
        (fun t : ℝ => Or.inr (sub_pos.mpr h).le)).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    apply (show Tendsto (fun t : ℝ => (1-t^(1-p))/(1-p)) (𝓝[>] 0) _ from
      by simpa using (T.const_sub 1).div_const (1-p)).congr'
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact (by simpa [h.ne,p380_l77] using (p414_l12 p ha one_pos).symm)
  constructor
  · rintro ⟨_,_,D⟩
    rcases lt_trichotomy p 1 with h|rfl|h
    · exact ⟨h,tendsto_nhds_unique D (L h)⟩
    · exfalso; apply not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero (-I)
      apply D.neg.congr'; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      change -p380_l77 _ a 1 = _
      simp [p414_l12 1 ha one_pos,one_div,log_inv]
    exfalso
    apply not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)) (1-I*(1-p))
    apply ((D.mul_const (1-p)).const_sub 1).congr'
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    change 1-p380_l77 _ a 1*(1-p) = _
    rw [p414_l12 p ha one_pos,if_neg h.ne',one_rpow,div_mul_cancel₀ _ (sub_neg.mpr h).ne,
      sub_sub_cancel]
  rintro ⟨h,rfl⟩
  exact ⟨one_pos,fun _ ha => powerLocal p ha.1 ha.2,L h⟩

-- 415:35-55 example ExponentialLeft | Exponential tail from negative infinity.
theorem example_6_5_3 : p414_l68 exp 0 1 := by
  refine ⟨fun a h => corollary_6_1_1 h continuous_exp.continuousOn,?_⟩
  simpa [integral_exp] using tendsto_exp_atBot.const_sub 1

-- 417:81-85 claim TranslatedPower | Move the singularity to c by translating both integration bounds.
theorem p417_l81 (c : ℝ) :
    p414_l58 (fun t => reciprocalPower p (t-c)) c (c+1) I ↔ p < 1 ∧ I = 1/(1-p) := by
  rw [← example_6_5_2]
  have E (x : ℝ) : (∫ t in x..(c+1), reciprocalPower p (t-c)) =
      ∫ t in (x-c)..1, reciprocalPower p t := by
    rw [integral_comp_sub_right,add_sub_cancel_left]
  constructor
  · rintro ⟨_,_,D⟩
    have T : Tendsto (fun t : ℝ => c+t) (𝓝[>] 0) (𝓝[>] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).const_add c,
        (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ ht => lt_add_of_pos_right _ ht⟩
    refine ⟨one_pos,fun _ ha => powerLocal p ha.1 ha.2,?_⟩
    simpa [Function.comp_def,E] using D.comp T
  rintro ⟨_,_,D⟩
  have T : Tendsto (fun t : ℝ => t-c) (𝓝[>] c) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi c) (show Tendsto id (𝓝 c) (𝓝 c) from tendsto_id)).sub_const c,
      (show ∀ᶠ t in 𝓝[>] c, c < t from self_mem_nhdsWithin).mono fun _ ht => sub_pos.mpr ht⟩
  refine ⟨by linarith,fun a ha => corollary_6_1_1 ha.2 ?_,?_⟩
  · intro t ht
    have k := sub_pos.mpr (ha.1.trans_le ht.1)
    exact continuousWithinAt_const.div ((continuousWithinAt_id.sub_const c).rpow_const
      (Or.inl k.ne')) (rpow_pos_of_pos k _).ne'
  simpa [Function.comp_def,E] using D.comp T
abbrev PowerCut := @p414_l12
abbrev PowerAtInfinity := @example_6_5_1
abbrev PowerAtZero := @example_6_5_2
abbrev ExponentialLeft := @example_6_5_3
abbrev TranslatedPower := @p417_l81
end
end Zorich.MathematicalAnalysis1.Chapter06
