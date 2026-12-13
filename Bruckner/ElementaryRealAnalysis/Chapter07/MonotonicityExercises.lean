import Bruckner.ElementaryRealAnalysis.Chapter07.Monotonicity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-! §7.7. Exercises 1–3 and 5–6, with Notes 196–199. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {f g : ℝ → ℝ} {a b c x y : ℝ}

theorem note_196 :
    let F : ℝ → ℝ := fun t => (1 - t) * Real.exp t
    StrictMonoOn F (Iic 0) ∧ StrictAntiOn F (Ici 0) := by
  intro F
  have hd (t : ℝ) : HasDerivAt F (-t * Real.exp t) t := by
    exact (((hasDerivAt_id' t).const_sub 1).fun_mul
      (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn ?_
    rw [interior_Iic]
    intro t ht
    rw [(hd t).deriv]
    exact mul_pos (neg_pos.mpr (mem_Iio.mp ht)) (Real.exp_pos t)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn ?_
    rw [interior_Ici]
    intro t ht
    rw [(hd t).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mem_Ioi.mp ht)) (Real.exp_pos t)

abbrev WeightedExponentialTurnsAtZero := note_196

theorem exercise_7_7_1 (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  obtain ⟨hl, hr⟩ := note_196
  apply (le_div_iff₀ (sub_pos.mpr hx)).mpr
  rw [mul_comm]
  rcases le_total x 0 with h | h
  · simpa using hl.monotoneOn (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
  · simpa using hr.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

abbrev ExponentialBelowReciprocalTangent := @exercise_7_7_1

theorem exercise_7_7_2 (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (-f t) t) :
    ∃ k : ℝ, ∀ t, f t ^ 2 + g t ^ 2 = k := by
  let F (t : ℝ) := f t ^ 2 + g t ^ 2
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    refine (((hf t).fun_pow 2).fun_add ((hg t).fun_pow 2)).congr_deriv ?_
    norm_num <;> ring
  have hF : Differentiable ℝ F := fun t => (hd t).differentiableAt
  obtain ⟨k, hk⟩ := theorem_7_24_v ordConnected_univ hF.differentiableOn
    (fun t _ => by rw [derivWithin_univ, (hd t).deriv])
  exact ⟨k, fun t => hk t (mem_univ t)⟩

abbrev ConservedSumOfSquares := @exercise_7_7_2

theorem exercise_7_7_3 (hab : a < b) (hbc : b < c) (hc : ContinuousOn f (Ioo a c))
    (hl : DifferentiableOn ℝ f (Ioo a b)) (hr : DifferentiableOn ℝ f (Ioo b c))
    (hn : ∀ t ∈ Ioo a b, deriv f t < 0) (hp : ∀ t ∈ Ioo b c, 0 < deriv f t) :
    IsMinOn f (Ioo a c) b ∧ ∀ t ∈ Ioo a c, t ≠ b → f b < f t := by
  have left : StrictAntiOn f (Ioc a b) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := deriv f) (convex_Ioc a b)
      (hc.mono fun t ht => ⟨ht.1, ht.2.trans_lt hbc⟩) ?_ ?_
    · rw [interior_Ioc]
      exact fun t ht => ((hl t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)).hasDerivAt.hasDerivWithinAt
    · rwa [interior_Ioc]
  have right : StrictMonoOn f (Ico b c) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv f) (convex_Ico b c)
      (hc.mono fun t ht => ⟨hab.trans_le ht.1, ht.2⟩) ?_ ?_
    · rw [interior_Ico]
      exact fun t ht => ((hr t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)).hasDerivAt.hasDerivWithinAt
    · rwa [interior_Ico]
  have h (t : ℝ) (ht : t ∈ Ioo a c) (hne : t ≠ b) : f b < f t := by
    rcases lt_or_gt_of_ne hne with htb | hbt
    · exact left ⟨ht.1, htb.le⟩ ⟨hab, le_rfl⟩ htb
    · exact right ⟨le_rfl, hbc⟩ ⟨hbt.le, ht.2⟩ hbt
  refine ⟨isMinOn_iff.mpr ?_, h⟩
  intro t ht
  rcases eq_or_ne t b with rfl | hne
  · exact le_rfl
  · exact (h t ht hne).le

abbrev MinimumAtDerivativeSignChange := @exercise_7_7_3

theorem note_197 (ha : a < 0) (hc : 0 < c) :
    ContinuousOn (abs : ℝ → ℝ) (Ioo a c) ∧
      (∀ t ∈ Ioo a 0, HasDerivAt abs (-1) t) ∧
      (∀ t ∈ Ioo 0 c, HasDerivAt abs 1 t) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ IsMinOn abs (Ioo a c) 0 := by
  have hl : ∀ t ∈ Ioo a 0, HasDerivAt abs (-1) t := fun _ ht => hasDerivAt_abs_neg ht.2
  have hr : ∀ t ∈ Ioo 0 c, HasDerivAt abs 1 t := fun _ ht => hasDerivAt_abs_pos ht.1
  refine ⟨continuous_abs.continuousOn, hl, hr, example_7_4.2.2, ?_⟩
  exact (exercise_7_7_3 ha hc continuous_abs.continuousOn
    (fun t ht => (hl t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hr t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hl t ht).deriv]; norm_num)
    (fun t ht => by rw [(hr t ht).deriv]; norm_num)).1

abbrev AbsoluteValueMinimumAtACorner := @note_197

theorem note_198 (hf : DifferentiableOn ℝ f (Ici 0)) (hz : f 0 = 0)
    (hi : StrictMonoOn (derivWithin f (Ici 0)) (Ici 0)) (hx : 0 < x) :
    (∃ t ∈ Ioo 0 x, deriv f t = f x / x) ∧ f x / x < deriv f x ∧
      0 < deriv (fun t => f t / t) x := by
  have hsub : Icc (0 : ℝ) x ⊆ Ici 0 := fun _ ht => ht.1
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hx (hf.continuousOn.mono hsub)
    (hf.mono (Ioo_subset_Icc_self.trans hsub))
  rw [hz, sub_zero, sub_zero] at he
  have hlt := hi (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hx.le) ht.2
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1),
    derivWithin_of_mem_nhds (Ici_mem_nhds hx), he] at hlt
  refine ⟨⟨t, ht, he⟩, hlt, ?_⟩
  have hd := (hf x hx.le).differentiableAt (Ici_mem_nhds hx)
  rw [(hd.hasDerivAt.fun_div (hasDerivAt_id' x) hx.ne').deriv, mul_one]
  exact div_pos (sub_pos.mpr ((div_lt_iff₀ hx).mp hlt)) (sq_pos_of_pos hx)

abbrev SecantSlopeBelowFinalTangent := @note_198

theorem exercise_7_7_5 (hf : DifferentiableOn ℝ f (Ici 0)) (hz : f 0 = 0)
    (hi : StrictMonoOn (derivWithin f (Ici 0)) (Ici 0)) (hx : 0 < x) (hxy : x < y) :
    f x / x < f y / y := by
  have hm : StrictMonoOn (fun t => f t / t) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
    · exact (hf.continuousOn.mono Ioi_subset_Ici_self).div continuousOn_id
        (fun t ht => (mem_Ioi.mp ht).ne')
    · exact fun t ht => (note_198 hf hz hi (mem_Ioi.mp (interior_subset ht))).2.2
  exact hm hx (hx.trans hxy) hxy

abbrev StrictlyIncreasingSlopesFromTheOrigin := @exercise_7_7_5

theorem note_199_reduction (hf : Differentiable ℝ f) (hab : a < b) (ha : f a = 0) (hb : f b = 0)
    (ha' : deriv f a ≠ 0) (hg : ∀ t ∈ Ioo a b, g t ≠ 0) :
    ∃ c ∈ Ioc a b, f c = 0 ∧ ∀ t ∈ Ioo a c, f t ≠ 0 ∧ g t ≠ 0 := by
  have hn : ∀ᶠ t in 𝓝[≠] a, f t ≠ f a := (hf a).hasDerivAt.eventually_ne ha'
  rw [ha] at hn
  have hright : {t | f t ≠ 0} ∈ 𝓝[>] a := hn.filter_mono (nhdsGT_le_nhdsNE a)
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hright
  have hub : u < b := lt_of_not_ge fun h => hs (show b ∈ Ioc a u from ⟨hab, h⟩) hb
  have hk : IsCompact (Icc u b ∩ {t | f t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf.continuous continuous_const)
  obtain ⟨c, hc⟩ := hk.exists_isLeast ⟨b, right_mem_Icc.mpr hub.le, hb⟩
  have hcb : c ≤ b := hc.1.1.2
  refine ⟨c, ⟨(mem_Ioi.mp hu).trans_le hc.1.1.1, hcb⟩, hc.1.2, ?_⟩
  intro t ht
  have htb := ht.2.trans_le hcb
  refine ⟨?_, hg t ⟨ht.1, htb⟩⟩
  rcases le_total t u with h | h
  · exact hs ⟨ht.1, h⟩
  · exact fun hz => ht.2.not_ge (hc.2 ⟨⟨h, htb.le⟩, hz⟩)

abbrev NextZeroAfterASimpleRoot := @note_199_reduction

theorem note_199 (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (hw : ∀ t, f t * deriv g t - g t * deriv f t ≠ 0)
    (hn : ∀ t ∈ Icc a b, g t ≠ 0) :
    StrictMonoOn (fun t => f t / g t) (Icc a b) ∨
      StrictAntiOn (fun t => f t / g t) (Icc a b) := by
  let W (t : ℝ) := f t * deriv g t - g t * deriv f t
  have hc : Continuous W := (hf.continuous.mul hg').sub (hg.continuous.mul hf')
  have hsign : (∀ t, W t < 0) ∨ (∀ t, 0 < W t) := by
    by_cases h : ∀ t, W t < 0
    · exact Or.inl h
    obtain ⟨v, hv⟩ := not_forall.mp h
    refine Or.inr fun t => ?_
    by_contra ht
    obtain ⟨z, hz⟩ := intermediate_value_univ t v hc
      (show (0 : ℝ) ∈ Icc (W t) (W v) from ⟨le_of_not_gt ht, le_of_not_gt hv⟩)
    exact hw z hz
  have hq : ContinuousOn (fun t => f t / g t) (Icc a b) :=
    hf.continuous.continuousOn.div hg.continuous.continuousOn hn
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      deriv (fun s => f s / g s) t = -W t / g t ^ 2 := by
    rw [deriv_fun_div (hf t) (hg t) (hn t ht)]
    dsimp only [W]
    ring
  rcases hsign with h | h
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hq ?_)
    intro t ht
    rw [hd t (interior_subset ht)]
    exact div_pos (neg_pos.mpr (h t)) (sq_pos_of_ne_zero (hn t (interior_subset ht)))
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hq ?_)
    intro t ht
    rw [hd t (interior_subset ht)]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (h t))
      (sq_pos_of_ne_zero (hn t (interior_subset ht)))

abbrev NonvanishingDeterminantOrdersTheQuotient := @note_199

theorem exercise_7_7_6 (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (hw : ∀ t, f t * deriv g t - g t * deriv f t ≠ 0)
    (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ t ∈ Ioo a b, g t = 0 := by
  by_contra h
  have hgn : ∀ t ∈ Ioo a b, g t ≠ 0 := fun t ht hz => h ⟨t, ht, hz⟩
  have ha' : deriv f a ≠ 0 := fun hz => hw a (by simp [ha, hz])
  obtain ⟨c, hc, hfc, hfg⟩ := note_199_reduction hf hab ha hb ha' hgn
  have hn : ∀ t ∈ Icc a c, g t ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hat
    · subst t
      exact fun hz => hw a (by simp [ha, hz])
    rcases ht.2.eq_or_lt with he | htc
    · subst t
      exact fun hz => hw c (by simp [hfc, hz])
    · exact (hfg t ⟨hat, htc⟩).2
  have he : f a / g a = f c / g c := by rw [ha, hfc, zero_div, zero_div]
  have haI := left_mem_Icc.mpr hc.1.le
  have hcI := right_mem_Icc.mpr hc.1.le
  rcases note_199 hf hg hf' hg' hw hn with hi | hd
  · exact (hi haI hcI hc.1).ne he
  · exact (hd haI hcI hc.1).ne he.symm

abbrev NonvanishingDeterminantSeparatesZeros := @exercise_7_7_6

end Bruckner.ElementaryRealAnalysis.Chapter07
