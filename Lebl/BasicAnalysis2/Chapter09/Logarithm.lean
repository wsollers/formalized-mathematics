import Lebl.BasicAnalysis2.Chapter09.Leibniz
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Real intervalIntegral Lebl.BasicAnalysis1.Chapter05
open scoped Topology

def logarithmic (x y : ℝ) := if x = 1 then y else (x^y-1)/log x

theorem exercise_9_1_1_b :
    ContinuousOn (Function.uncurry logarithmic) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, logarithmic x y = (x^y-1)/log x := by
  refine ⟨?_,fun x hx y => if_neg hx.2.ne⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rcases hx.1.eq_or_lt with h|h
  · change 0 = x at h; subst x
    rw [Metric.continuousWithinAt_iff]
    intro ε he
    refine ⟨exp (-1/ε),exp_pos _,?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv⟩ m
    change dist (logarithmic u v) (logarithmic 0 y) < ε
    rw [Real.dist_eq,show logarithmic 0 y = 0 by simp [logarithmic],sub_zero]
    rcases hu.1.eq_or_lt with l|l
    · change 0 = u at l; subst u; simpa [logarithmic]
    have r : u < exp (-1/ε) := by
      simpa [Real.dist_eq,abs_of_pos l] using (le_max_left (dist u 0) (dist v y)).trans_lt m
    have k := (log_lt_iff_lt_exp l).mpr r
    have n : log u < 0 := k.trans (div_neg_of_neg_of_pos (by norm_num) he)
    rw [logarithmic,if_neg ((log_neg_iff l).mp n).ne,abs_div,abs_of_neg n,
      div_lt_iff₀ (neg_pos.mpr n),abs_of_nonpos (sub_nonpos.mpr (rpow_le_one l.le hu.2 hv.1))]
    nlinarith [(lt_div_iff₀ he).mp k,rpow_nonneg l.le v]
  have C : Continuous (dslope exp 0) :=
    continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨continuous_exp.continuousOn,(hasDerivAt_exp _).differentiableAt⟩)
  have e (u v : ℝ) (l : 0 < u) (r : u ≤ 1) :
      logarithmic u v = v * dslope exp 0 (log u*v) := by
    rcases r.eq_or_lt with t|t
    · simp [t,logarithmic]
    by_cases q : v = 0
    · simp [q,logarithmic,t.ne]
    have n := (log_neg l t).ne
    rw [logarithmic,if_neg t.ne,rpow_def_of_pos l,dslope_of_ne _ (mul_ne_zero n q),
      slope_def_field,exp_zero,sub_zero]
    field_simp
  have J : ContinuousAt (fun z : ℝ × ℝ => z.2*dslope exp 0 (log z.1*z.2)) (x,y) :=
    continuousAt_snd.mul (C.continuousAt.comp
      ((continuousAt_fst.log h.ne').mul continuousAt_snd))
  exact J.continuousWithinAt.congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (continuousAt_fst.tendsto (lt_mem_nhds h))] with z hz k; exact e _ _ k hz.1.2)
    (e _ _ h hx.2)
abbrev ContinuousPowerQuotient := exercise_9_1_1_b -- 68:11-12 Fill the right edge by the exponent and control the entire left edge by the reciprocal logarithm.

theorem exercise_9_1_1_a :
    ContinuousOn (fun x => logarithmic x 1) (Icc 0 1) ∧
    EqOn (fun x => logarithmic x 1) (fun x => (x-1)/log x) (Ioo 0 1) :=
  ⟨exercise_9_1_1_b.1.comp (f := fun x => (x,1)) (by fun_prop)
    (fun _ h => ⟨h,by simp⟩),fun x hx => by simpa using exercise_9_1_1_b.2 x hx 1⟩
abbrev ContinuousLogQuotient := exercise_9_1_1_a -- 68:5-10 The unit exponent section removes both endpoint singularities.

theorem p067_l40 : ContinuousOn (SliceIntegral 0 1 logarithmic) (Icc 0 1) ∧
    SliceIntegral 0 1 logarithmic 0 = 0 :=
  ⟨p065_l13 zero_le_one exercise_9_1_1_b.1,by
    simpa [SliceIntegral,p065_l07,logarithmic] using (example_5_1_11 (a := 0) zero_le_one 0).2⟩
abbrev PowerParameterInitialValue := p067_l40 -- 67:40-41 The extended integral is continuous down to parameter zero, where it vanishes.

theorem p067_l41 {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (fun z : ℝ × ℝ => z.1^z.2) (Icc 0 1 ×ˢ Icc ε 1) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc ε 1, HasDerivAt (logarithmic x) (x^y) y := by
  refine ⟨fun z hz => (Real.continuousAt_rpow_of_pos z (he.trans_le hz.2.1)).continuousWithinAt,?_⟩
  intro x hx y hy
  unfold logarithmic
  rcases hx.2.eq_or_lt with h|h
  · subst x; simpa [logarithmic] using hasDerivAt_id' y
  rcases hx.1.eq_or_lt with l|l
  · subst x; simpa [logarithmic,zero_rpow (he.trans_le hy.1).ne'] using hasDerivAt_const y (0:ℝ)
  simp only [logarithmic,if_neg h.ne]
  convert! (((hasDerivAt_id' y).const_rpow l).sub_const 1).div_const (log x) using 1
  field_simp [(log_neg l h).ne]
abbrev PowerPartialOnStrip := @p067_l41 -- 67:41-53 The exponent derivative is jointly continuous on every strip separated from zero.

theorem p067_l43 {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (SliceIntegral 0 1 logarithmic) (1/(y+1)) y := by
  have p := p067_l41 (half_pos hy.1)
  have s := Icc_subset_Icc (half_pos hy.1).le (le_refl (1:ℝ))
  have t := p066_l16 (f := logarithmic) (g := fun x y => x^y) zero_le_one
    (Icc_mem_nhds (half_lt_self hy.1) hy.2)
    (exercise_9_1_1_b.1.mono fun z hz => ⟨hz.1,s hz.2⟩) p.2 p.1
  have h : SliceIntegral 0 1 (fun x y : ℝ => x^y) y = 1/(y+1) := by
    rw [SliceIntegral,p065_l07,continuousBridge zero_le_one (continuous_rpow_const hy.1.le).continuousOn,
      integral_rpow (Or.inl (by linarith [hy.1] : -1 < y))]
    simp [zero_rpow (show y+1 ≠ 0 by linarith [hy.1])]
  rwa [h] at t
abbrev ReciprocalParameterDerivative := @p067_l43 -- 67:43-55 Integrating the exponent derivative gives the reciprocal of the shifted interior parameter.

theorem p067_l56 : EqOn (SliceIntegral 0 1 logarithmic) (fun y => log (y+1)) (Icc 0 1) ∧
    COne (SliceIntegral 0 1 logarithmic) (fun y => 1/(y+1)) 0 1 := by
  have C : ContinuousOn (fun y : ℝ => 1/(y+1)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun _ h => by linarith [h.1]
  have D (y) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt (fun z => log (z+1)) (1/(y+1)) y := by
    simpa using ((hasDerivAt_id' y).add_const 1).log (by linarith [hy.1])
  have E : EqOn (SliceIntegral 0 1 logarithmic) (fun y => log (y+1)) (Icc 0 1) := by
    intro y hy
    have s := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
    have J := theorem_5_3_1 (p067_l40.1.mono s)
      (fun _ h => p067_l43 ⟨h.1,h.2.trans_le hy.2⟩) (lemma_5_2_7 hy.1 (C.mono s))
    rw [p067_l40.2,sub_zero,primitive hy.1 (C.mono s) (fun t ht => D t (s ht))] at J
    simpa using J.symm
  exact ⟨E,⟨fun y hy => (D y hy).hasDerivWithinAt.congr_of_mem (fun _ ht => E ht) hy,C⟩⟩
abbrev LogPrimitiveOnClosedInterval := p067_l56 -- 67:56-61 Comparing primitives up to a variable endpoint also identifies the relative derivatives at zero and one.

theorem example_9_1_3 : Has (fun x => logarithmic x 1) 0 1 (log 2) := by
  refine ⟨lemma_5_2_7 zero_le_one exercise_9_1_1_a.1,?_⟩
  simpa [SliceIntegral,p065_l07,one_add_one_eq_two] using p067_l56.1 (right_mem_Icc.mpr zero_le_one)
abbrev LogTwoIntegral := example_9_1_3 -- 67:15-66 Recover the logarithm of two by comparing primitives with the same interior derivative.

end Lebl.BasicAnalysis2.Chapter09
